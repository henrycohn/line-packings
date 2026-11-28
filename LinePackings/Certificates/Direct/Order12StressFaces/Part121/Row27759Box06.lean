module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27759_6_start : Option (Grid 12) := box27759_6_startRows.map Grid.ofRows
private theorem box27759_6_start_eq : (some (angleStart row27759Pattern row27759Cuts (206004498580110, 206373934487043))) = box27759_6_start := by decide +kernel

private def box27759_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_start.bind (run row27759Orientation.signs 4 0xba82a78182714390))).map Grid.toRows)
private def box27759_6_gram0_run0 : Option (Grid 12) := box27759_6_gram0_run0Rows.map Grid.ofRows
private theorem box27759_6_gram0_run0_eq : (box27759_6_start.bind (run row27759Orientation.signs 4 0xba82a78182714390)) = box27759_6_gram0_run0 := by decide +kernel

private theorem box27759_6_gram0_run : box27759_6_start.bind (run row27759Orientation.signs 4 0xba82a78182714390) = box27759_6_gram0_run0 :=
  box27759_6_gram0_run0_eq

private def box27759_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram0_run0 0 0 8 9 (115447380884958) false).map Grid.toRows)
private def box27759_6_gram0_left : Option (Grid 12) := box27759_6_gram0_leftRows.map Grid.ofRows
private theorem box27759_6_gram0_left_eq : splitChild? row27759Orientation.signs box27759_6_gram0_run0 0 0 8 9 (115447380884958) false = box27759_6_gram0_left := by decide +kernel

private def box27759_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram0_run0 0 0 8 9 (115447380884958) true).map Grid.toRows)
private def box27759_6_gram0_right : Option (Grid 12) := box27759_6_gram0_rightRows.map Grid.ofRows
private theorem box27759_6_gram0_right_eq : splitChild? row27759Orientation.signs box27759_6_gram0_run0 0 0 8 9 (115447380884958) true = box27759_6_gram0_right := by decide +kernel

private def box27759_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram0_left.bind (run row27759Orientation.signs 2 0xa9839183))).map Grid.toRows)
private def box27759_6_gram1_run0 : Option (Grid 12) := box27759_6_gram1_run0Rows.map Grid.ofRows
private theorem box27759_6_gram1_run0_eq : (box27759_6_gram0_left.bind (run row27759Orientation.signs 2 0xa9839183)) = box27759_6_gram1_run0 := by decide +kernel

private theorem box27759_6_gram1_run : box27759_6_gram0_left.bind (run row27759Orientation.signs 2 0xa9839183) = box27759_6_gram1_run0 :=
  box27759_6_gram1_run0_eq

private def box27759_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram1_run0 0 0 1 9 (141044229993370) false).map Grid.toRows)
private def box27759_6_gram1_left : Option (Grid 12) := box27759_6_gram1_leftRows.map Grid.ofRows
private theorem box27759_6_gram1_left_eq : splitChild? row27759Orientation.signs box27759_6_gram1_run0 0 0 1 9 (141044229993370) false = box27759_6_gram1_left := by decide +kernel

private def box27759_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram1_run0 0 0 1 9 (141044229993370) true).map Grid.toRows)
private def box27759_6_gram1_right : Option (Grid 12) := box27759_6_gram1_rightRows.map Grid.ofRows
private theorem box27759_6_gram1_right_eq : splitChild? row27759Orientation.signs box27759_6_gram1_run0 0 0 1 9 (141044229993370) true = box27759_6_gram1_right := by decide +kernel

private def box27759_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram1_left.bind (run row27759Orientation.signs 14 0x4031b0839053b5815341803143b9b398b19381938591439180915091))).map Grid.toRows)
private def box27759_6_gram2_run0 : Option (Grid 12) := box27759_6_gram2_run0Rows.map Grid.ofRows
private theorem box27759_6_gram2_run0_eq : (box27759_6_gram1_left.bind (run row27759Orientation.signs 14 0x4031b0839053b5815341803143b9b398b19381938591439180915091)) = box27759_6_gram2_run0 := by decide +kernel

private theorem box27759_6_gram2_run : box27759_6_gram1_left.bind (run row27759Orientation.signs 14 0x4031b0839053b5815341803143b9b398b19381938591439180915091) = box27759_6_gram2_run0 :=
  box27759_6_gram2_run0_eq

private def box27759_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram2_run0 0 0 8 9 (72436073277849) false).map Grid.toRows)
private def box27759_6_gram2_left : Option (Grid 12) := box27759_6_gram2_leftRows.map Grid.ofRows
private theorem box27759_6_gram2_left_eq : splitChild? row27759Orientation.signs box27759_6_gram2_run0 0 0 8 9 (72436073277849) false = box27759_6_gram2_left := by decide +kernel

private def box27759_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram2_run0 0 0 8 9 (72436073277849) true).map Grid.toRows)
private def box27759_6_gram2_right : Option (Grid 12) := box27759_6_gram2_rightRows.map Grid.ofRows
private theorem box27759_6_gram2_right_eq : splitChild? row27759Orientation.signs box27759_6_gram2_run0 0 0 8 9 (72436073277849) true = box27759_6_gram2_right := by decide +kernel

private def box27759_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183))).map Grid.toRows)
private def box27759_6_gram3_run0 : Option (Grid 12) := box27759_6_gram3_run0Rows.map Grid.ofRows
private theorem box27759_6_gram3_run0_eq : (box27759_6_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183)) = box27759_6_gram3_run0 := by decide +kernel

private theorem box27759_6_gram3_run : box27759_6_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183) = box27759_6_gram3_run0 :=
  box27759_6_gram3_run0_eq

def box27759_6_gram3 : Tree 12 := .close 6 0x41a5a495a9539541a9839183
private theorem box27759_6_gram3_checked : box27759_6_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram3_run (by decide +kernel)

private def box27759_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram2_right.bind (run row27759Orientation.signs 7 0xba828271719497b443b9b398b490))).map Grid.toRows)
private def box27759_6_gram4_run0 : Option (Grid 12) := box27759_6_gram4_run0Rows.map Grid.ofRows
private theorem box27759_6_gram4_run0_eq : (box27759_6_gram2_right.bind (run row27759Orientation.signs 7 0xba828271719497b443b9b398b490)) = box27759_6_gram4_run0 := by decide +kernel

private theorem box27759_6_gram4_run : box27759_6_gram2_right.bind (run row27759Orientation.signs 7 0xba828271719497b443b9b398b490) = box27759_6_gram4_run0 :=
  box27759_6_gram4_run0_eq

private def box27759_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram4_run0 0 0 1 9 (108379377746534) false).map Grid.toRows)
private def box27759_6_gram4_left : Option (Grid 12) := box27759_6_gram4_leftRows.map Grid.ofRows
private theorem box27759_6_gram4_left_eq : splitChild? row27759Orientation.signs box27759_6_gram4_run0 0 0 1 9 (108379377746534) false = box27759_6_gram4_left := by decide +kernel

private def box27759_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram4_run0 0 0 1 9 (108379377746534) true).map Grid.toRows)
private def box27759_6_gram4_right : Option (Grid 12) := box27759_6_gram4_rightRows.map Grid.ofRows
private theorem box27759_6_gram4_right_eq : splitChild? row27759Orientation.signs box27759_6_gram4_run0 0 0 1 9 (108379377746534) true = box27759_6_gram4_right := by decide +kernel

private def box27759_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541))).map Grid.toRows)
private def box27759_6_gram5_run0 : Option (Grid 12) := box27759_6_gram5_run0Rows.map Grid.ofRows
private theorem box27759_6_gram5_run0_eq : (box27759_6_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541)) = box27759_6_gram5_run0 := by decide +kernel

private theorem box27759_6_gram5_run : box27759_6_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541) = box27759_6_gram5_run0 :=
  box27759_6_gram5_run0_eq

def box27759_6_gram5 : Tree 12 := .close 12 0x50b9b5a88593b083ba739053859173918091509197419541
private theorem box27759_6_gram5_checked : box27759_6_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram5_run (by decide +kernel)

private def box27759_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram4_right.bind (run row27759Orientation.signs 19 0xa195a194a954a154a453534143b9b395b490b5a8a485b593859384b153414031b19343919541))).map Grid.toRows)
private def box27759_6_gram6_run0 : Option (Grid 12) := box27759_6_gram6_run0Rows.map Grid.ofRows
private theorem box27759_6_gram6_run0_eq : (box27759_6_gram4_right.bind (run row27759Orientation.signs 19 0xa195a194a954a154a453534143b9b395b490b5a8a485b593859384b153414031b19343919541)) = box27759_6_gram6_run0 := by decide +kernel

private theorem box27759_6_gram6_run : box27759_6_gram4_right.bind (run row27759Orientation.signs 19 0xa195a194a954a154a453534143b9b395b490b5a8a485b593859384b153414031b19343919541) = box27759_6_gram6_run0 :=
  box27759_6_gram6_run0_eq

def box27759_6_gram6 : Tree 12 := .close 19 0xa195a194a954a154a453534143b9b395b490b5a8a485b593859384b153414031b19343919541
private theorem box27759_6_gram6_checked : box27759_6_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram6_run (by decide +kernel)

def box27759_6_gram4 : Tree 12 := .split 7 0xba828271719497b443b9b398b490 1 9 (108379377746534) box27759_6_gram5 box27759_6_gram6
private theorem box27759_6_gram4_checked : box27759_6_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram4_run box27759_6_gram4_left_eq box27759_6_gram4_right_eq box27759_6_gram5_checked box27759_6_gram6_checked

def box27759_6_gram2 : Tree 12 := .split 14 0x4031b0839053b5815341803143b9b398b19381938591439180915091 8 9 (72436073277849) box27759_6_gram3 box27759_6_gram4
private theorem box27759_6_gram2_checked : box27759_6_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_6_gram2_run box27759_6_gram2_left_eq box27759_6_gram2_right_eq box27759_6_gram3_checked box27759_6_gram4_checked

private theorem box27759_6_gram7_run : box27759_6_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_6_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_6_gram1_right

private def box27759_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram1_right 0 0 8 9 (69984104083915) false).map Grid.toRows)
private def box27759_6_gram7_left : Option (Grid 12) := box27759_6_gram7_leftRows.map Grid.ofRows
private theorem box27759_6_gram7_left_eq : splitChild? row27759Orientation.signs box27759_6_gram1_right 0 0 8 9 (69984104083915) false = box27759_6_gram7_left := by decide +kernel

private def box27759_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram1_right 0 0 8 9 (69984104083915) true).map Grid.toRows)
private def box27759_6_gram7_right : Option (Grid 12) := box27759_6_gram7_rightRows.map Grid.ofRows
private theorem box27759_6_gram7_right_eq : splitChild? row27759Orientation.signs box27759_6_gram1_right 0 0 8 9 (69984104083915) true = box27759_6_gram7_right := by decide +kernel

private def box27759_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram7_left.bind (run row27759Orientation.signs 22 0xa974a453a451439043b9a1b8a798b39897b4ba71a15440b1b490a49598b3b193b083a953b3988093a9839781))).map Grid.toRows)
private def box27759_6_gram8_run0 : Option (Grid 12) := box27759_6_gram8_run0Rows.map Grid.ofRows
private theorem box27759_6_gram8_run0_eq : (box27759_6_gram7_left.bind (run row27759Orientation.signs 22 0xa974a453a451439043b9a1b8a798b39897b4ba71a15440b1b490a49598b3b193b083a953b3988093a9839781)) = box27759_6_gram8_run0 := by decide +kernel

private theorem box27759_6_gram8_run : box27759_6_gram7_left.bind (run row27759Orientation.signs 22 0xa974a453a451439043b9a1b8a798b39897b4ba71a15440b1b490a49598b3b193b083a953b3988093a9839781) = box27759_6_gram8_run0 :=
  box27759_6_gram8_run0_eq

def box27759_6_gram8 : Tree 12 := .close 22 0xa974a453a451439043b9a1b8a798b39897b4ba71a15440b1b490a49598b3b193b083a953b3988093a9839781
private theorem box27759_6_gram8_checked : box27759_6_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram8_run (by decide +kernel)

private def box27759_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram7_right.bind (run row27759Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27759_6_gram9_run0 : Option (Grid 12) := box27759_6_gram9_run0Rows.map Grid.ofRows
private theorem box27759_6_gram9_run0_eq : (box27759_6_gram7_right.bind (run row27759Orientation.signs 1 0xb398)) = box27759_6_gram9_run0 := by decide +kernel

private theorem box27759_6_gram9_run : box27759_6_gram7_right.bind (run row27759Orientation.signs 1 0xb398) = box27759_6_gram9_run0 :=
  box27759_6_gram9_run0_eq

private def box27759_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram9_run0 0 0 1 9 (173709082240206) false).map Grid.toRows)
private def box27759_6_gram9_left : Option (Grid 12) := box27759_6_gram9_leftRows.map Grid.ofRows
private theorem box27759_6_gram9_left_eq : splitChild? row27759Orientation.signs box27759_6_gram9_run0 0 0 1 9 (173709082240206) false = box27759_6_gram9_left := by decide +kernel

private def box27759_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram9_run0 0 0 1 9 (173709082240206) true).map Grid.toRows)
private def box27759_6_gram9_right : Option (Grid 12) := box27759_6_gram9_rightRows.map Grid.ofRows
private theorem box27759_6_gram9_right_eq : splitChild? row27759Orientation.signs box27759_6_gram9_run0 0 0 1 9 (173709082240206) true = box27759_6_gram9_right := by decide +kernel

private def box27759_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram9_left.bind (run row27759Orientation.signs 7 0x53414031b1938093439195419031))).map Grid.toRows)
private def box27759_6_gram10_run0 : Option (Grid 12) := box27759_6_gram10_run0Rows.map Grid.ofRows
private theorem box27759_6_gram10_run0_eq : (box27759_6_gram9_left.bind (run row27759Orientation.signs 7 0x53414031b1938093439195419031)) = box27759_6_gram10_run0 := by decide +kernel

private theorem box27759_6_gram10_run : box27759_6_gram9_left.bind (run row27759Orientation.signs 7 0x53414031b1938093439195419031) = box27759_6_gram10_run0 :=
  box27759_6_gram10_run0_eq

private def box27759_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram10_run0 0 0 8 9 (92715742484436) false).map Grid.toRows)
private def box27759_6_gram10_left : Option (Grid 12) := box27759_6_gram10_leftRows.map Grid.ofRows
private theorem box27759_6_gram10_left_eq : splitChild? row27759Orientation.signs box27759_6_gram10_run0 0 0 8 9 (92715742484436) false = box27759_6_gram10_left := by decide +kernel

private def box27759_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram10_run0 0 0 8 9 (92715742484436) true).map Grid.toRows)
private def box27759_6_gram10_right : Option (Grid 12) := box27759_6_gram10_rightRows.map Grid.ofRows
private theorem box27759_6_gram10_right_eq : splitChild? row27759Orientation.signs box27759_6_gram10_run0 0 0 8 9 (92715742484436) true = box27759_6_gram10_right := by decide +kernel

private def box27759_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram10_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983))).map Grid.toRows)
private def box27759_6_gram11_run0 : Option (Grid 12) := box27759_6_gram11_run0Rows.map Grid.ofRows
private theorem box27759_6_gram11_run0_eq : (box27759_6_gram10_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983)) = box27759_6_gram11_run0 := by decide +kernel

private theorem box27759_6_gram11_run : box27759_6_gram10_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983) = box27759_6_gram11_run0 :=
  box27759_6_gram11_run0_eq

def box27759_6_gram11 : Tree 12 := .close 5 0x41a5a495a195a953a983
private theorem box27759_6_gram11_checked : box27759_6_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram11_run (by decide +kernel)

private def box27759_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram10_right.bind (run row27759Orientation.signs 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193))).map Grid.toRows)
private def box27759_6_gram12_run0 : Option (Grid 12) := box27759_6_gram12_run0Rows.map Grid.ofRows
private theorem box27759_6_gram12_run0_eq : (box27759_6_gram10_right.bind (run row27759Orientation.signs 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193)) = box27759_6_gram12_run0 := by decide +kernel

private theorem box27759_6_gram12_run : box27759_6_gram10_right.bind (run row27759Orientation.signs 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193) = box27759_6_gram12_run0 :=
  box27759_6_gram12_run0_eq

def box27759_6_gram12 : Tree 12 := .close 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193
private theorem box27759_6_gram12_checked : box27759_6_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram12_run (by decide +kernel)

def box27759_6_gram10 : Tree 12 := .split 7 0x53414031b1938093439195419031 8 9 (92715742484436) box27759_6_gram11 box27759_6_gram12
private theorem box27759_6_gram10_checked : box27759_6_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27759_6_gram10_run box27759_6_gram10_left_eq box27759_6_gram10_right_eq box27759_6_gram11_checked box27759_6_gram12_checked

private def box27759_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram9_right.bind (run row27759Orientation.signs 6 0xb49350434395439195419031))).map Grid.toRows)
private def box27759_6_gram13_run0 : Option (Grid 12) := box27759_6_gram13_run0Rows.map Grid.ofRows
private theorem box27759_6_gram13_run0_eq : (box27759_6_gram9_right.bind (run row27759Orientation.signs 6 0xb49350434395439195419031)) = box27759_6_gram13_run0 := by decide +kernel

private theorem box27759_6_gram13_run : box27759_6_gram9_right.bind (run row27759Orientation.signs 6 0xb49350434395439195419031) = box27759_6_gram13_run0 :=
  box27759_6_gram13_run0_eq

private def box27759_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram13_run0 0 0 8 9 (92715742484436) false).map Grid.toRows)
private def box27759_6_gram13_left : Option (Grid 12) := box27759_6_gram13_leftRows.map Grid.ofRows
private theorem box27759_6_gram13_left_eq : splitChild? row27759Orientation.signs box27759_6_gram13_run0 0 0 8 9 (92715742484436) false = box27759_6_gram13_left := by decide +kernel

private def box27759_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram13_run0 0 0 8 9 (92715742484436) true).map Grid.toRows)
private def box27759_6_gram13_right : Option (Grid 12) := box27759_6_gram13_rightRows.map Grid.ofRows
private theorem box27759_6_gram13_right_eq : splitChild? row27759Orientation.signs box27759_6_gram13_run0 0 0 8 9 (92715742484436) true = box27759_6_gram13_right := by decide +kernel

private def box27759_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram13_left.bind (run row27759Orientation.signs 5 0xb490b083b3988093a983))).map Grid.toRows)
private def box27759_6_gram14_run0 : Option (Grid 12) := box27759_6_gram14_run0Rows.map Grid.ofRows
private theorem box27759_6_gram14_run0_eq : (box27759_6_gram13_left.bind (run row27759Orientation.signs 5 0xb490b083b3988093a983)) = box27759_6_gram14_run0 := by decide +kernel

private theorem box27759_6_gram14_run : box27759_6_gram13_left.bind (run row27759Orientation.signs 5 0xb490b083b3988093a983) = box27759_6_gram14_run0 :=
  box27759_6_gram14_run0_eq

private def box27759_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram14_run0 0 0 1 9 (190041508363624) false).map Grid.toRows)
private def box27759_6_gram14_left : Option (Grid 12) := box27759_6_gram14_leftRows.map Grid.ofRows
private theorem box27759_6_gram14_left_eq : splitChild? row27759Orientation.signs box27759_6_gram14_run0 0 0 1 9 (190041508363624) false = box27759_6_gram14_left := by decide +kernel

private def box27759_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram14_run0 0 0 1 9 (190041508363624) true).map Grid.toRows)
private def box27759_6_gram14_right : Option (Grid 12) := box27759_6_gram14_rightRows.map Grid.ofRows
private theorem box27759_6_gram14_right_eq : splitChild? row27759Orientation.signs box27759_6_gram14_run0 0 0 1 9 (190041508363624) true = box27759_6_gram14_right := by decide +kernel

private def box27759_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram14_left.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541))).map Grid.toRows)
private def box27759_6_gram15_run0 : Option (Grid 12) := box27759_6_gram15_run0Rows.map Grid.ofRows
private theorem box27759_6_gram15_run0_eq : (box27759_6_gram14_left.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541)) = box27759_6_gram15_run0 := by decide +kernel

private theorem box27759_6_gram15_run : box27759_6_gram14_left.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541) = box27759_6_gram15_run0 :=
  box27759_6_gram15_run0_eq

def box27759_6_gram15 : Tree 12 := .close 6 0x41a5a495a195a95353919541
private theorem box27759_6_gram15_checked : box27759_6_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram15_run (by decide +kernel)

private def box27759_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram14_right.bind (run row27759Orientation.signs 14 0x40a3a093a953a453a451a0515341a1b84395b1938193ba4343919541))).map Grid.toRows)
private def box27759_6_gram16_run0 : Option (Grid 12) := box27759_6_gram16_run0Rows.map Grid.ofRows
private theorem box27759_6_gram16_run0_eq : (box27759_6_gram14_right.bind (run row27759Orientation.signs 14 0x40a3a093a953a453a451a0515341a1b84395b1938193ba4343919541)) = box27759_6_gram16_run0 := by decide +kernel

private theorem box27759_6_gram16_run : box27759_6_gram14_right.bind (run row27759Orientation.signs 14 0x40a3a093a953a453a451a0515341a1b84395b1938193ba4343919541) = box27759_6_gram16_run0 :=
  box27759_6_gram16_run0_eq

def box27759_6_gram16 : Tree 12 := .close 14 0x40a3a093a953a453a451a0515341a1b84395b1938193ba4343919541
private theorem box27759_6_gram16_checked : box27759_6_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram16_run (by decide +kernel)

def box27759_6_gram14 : Tree 12 := .split 5 0xb490b083b3988093a983 1 9 (190041508363624) box27759_6_gram15 box27759_6_gram16
private theorem box27759_6_gram14_checked : box27759_6_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27759_6_gram14_run box27759_6_gram14_left_eq box27759_6_gram14_right_eq box27759_6_gram15_checked box27759_6_gram16_checked

private def box27759_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram13_right.bind (run row27759Orientation.signs 12 0xa051b490a485a183b0838490a9b8b5a8b398859381938093))).map Grid.toRows)
private def box27759_6_gram17_run0 : Option (Grid 12) := box27759_6_gram17_run0Rows.map Grid.ofRows
private theorem box27759_6_gram17_run0_eq : (box27759_6_gram13_right.bind (run row27759Orientation.signs 12 0xa051b490a485a183b0838490a9b8b5a8b398859381938093)) = box27759_6_gram17_run0 := by decide +kernel

private theorem box27759_6_gram17_run : box27759_6_gram13_right.bind (run row27759Orientation.signs 12 0xa051b490a485a183b0838490a9b8b5a8b398859381938093) = box27759_6_gram17_run0 :=
  box27759_6_gram17_run0_eq

private def box27759_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram17_run0 0 0 1 9 (190041508363624) false).map Grid.toRows)
private def box27759_6_gram17_left : Option (Grid 12) := box27759_6_gram17_leftRows.map Grid.ofRows
private theorem box27759_6_gram17_left_eq : splitChild? row27759Orientation.signs box27759_6_gram17_run0 0 0 1 9 (190041508363624) false = box27759_6_gram17_left := by decide +kernel

private def box27759_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram17_run0 0 0 1 9 (190041508363624) true).map Grid.toRows)
private def box27759_6_gram17_right : Option (Grid 12) := box27759_6_gram17_rightRows.map Grid.ofRows
private theorem box27759_6_gram17_right_eq : splitChild? row27759Orientation.signs box27759_6_gram17_run0 0 0 1 9 (190041508363624) true = box27759_6_gram17_right := by decide +kernel

private def box27759_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram17_left.bind (run row27759Orientation.signs 11 0x10a8a095a094a9548093a45350434391509195419031))).map Grid.toRows)
private def box27759_6_gram18_run0 : Option (Grid 12) := box27759_6_gram18_run0Rows.map Grid.ofRows
private theorem box27759_6_gram18_run0_eq : (box27759_6_gram17_left.bind (run row27759Orientation.signs 11 0x10a8a095a094a9548093a45350434391509195419031)) = box27759_6_gram18_run0 := by decide +kernel

private theorem box27759_6_gram18_run : box27759_6_gram17_left.bind (run row27759Orientation.signs 11 0x10a8a095a094a9548093a45350434391509195419031) = box27759_6_gram18_run0 :=
  box27759_6_gram18_run0_eq

def box27759_6_gram18 : Tree 12 := .close 11 0x10a8a095a094a9548093a45350434391509195419031
private theorem box27759_6_gram18_checked : box27759_6_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram18_run (by decide +kernel)

private def box27759_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram17_right.bind (run row27759Orientation.signs 14 0x5431439053b953a9a9b8b5a8a954b5938593a453ba43439195419031))).map Grid.toRows)
private def box27759_6_gram19_run0 : Option (Grid 12) := box27759_6_gram19_run0Rows.map Grid.ofRows
private theorem box27759_6_gram19_run0_eq : (box27759_6_gram17_right.bind (run row27759Orientation.signs 14 0x5431439053b953a9a9b8b5a8a954b5938593a453ba43439195419031)) = box27759_6_gram19_run0 := by decide +kernel

private theorem box27759_6_gram19_run : box27759_6_gram17_right.bind (run row27759Orientation.signs 14 0x5431439053b953a9a9b8b5a8a954b5938593a453ba43439195419031) = box27759_6_gram19_run0 :=
  box27759_6_gram19_run0_eq

def box27759_6_gram19 : Tree 12 := .close 14 0x5431439053b953a9a9b8b5a8a954b5938593a453ba43439195419031
private theorem box27759_6_gram19_checked : box27759_6_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram19_run (by decide +kernel)

def box27759_6_gram17 : Tree 12 := .split 12 0xa051b490a485a183b0838490a9b8b5a8b398859381938093 1 9 (190041508363624) box27759_6_gram18 box27759_6_gram19
private theorem box27759_6_gram17_checked : box27759_6_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram17_run box27759_6_gram17_left_eq box27759_6_gram17_right_eq box27759_6_gram18_checked box27759_6_gram19_checked

def box27759_6_gram13 : Tree 12 := .split 6 0xb49350434395439195419031 8 9 (92715742484436) box27759_6_gram14 box27759_6_gram17
private theorem box27759_6_gram13_checked : box27759_6_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram13_run box27759_6_gram13_left_eq box27759_6_gram13_right_eq box27759_6_gram14_checked box27759_6_gram17_checked

def box27759_6_gram9 : Tree 12 := .split 1 0xb398 1 9 (173709082240206) box27759_6_gram10 box27759_6_gram13
private theorem box27759_6_gram9_checked : box27759_6_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram9_run box27759_6_gram9_left_eq box27759_6_gram9_right_eq box27759_6_gram10_checked box27759_6_gram13_checked

def box27759_6_gram7 : Tree 12 := .split 0 0x0 8 9 (69984104083915) box27759_6_gram8 box27759_6_gram9
private theorem box27759_6_gram7_checked : box27759_6_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram7_run box27759_6_gram7_left_eq box27759_6_gram7_right_eq box27759_6_gram8_checked box27759_6_gram9_checked

def box27759_6_gram1 : Tree 12 := .split 2 0xa9839183 1 9 (141044229993370) box27759_6_gram2 box27759_6_gram7
private theorem box27759_6_gram1_checked : box27759_6_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_6_gram1_run box27759_6_gram1_left_eq box27759_6_gram1_right_eq box27759_6_gram2_checked box27759_6_gram7_checked

private theorem box27759_6_gram20_run : box27759_6_gram0_right.bind (run row27759Orientation.signs 0 0x0) = box27759_6_gram0_right :=
  run_from_zero row27759Orientation.signs 0 box27759_6_gram0_right

private def box27759_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram0_right 0 0 1 9 (131583329399213) false).map Grid.toRows)
private def box27759_6_gram20_left : Option (Grid 12) := box27759_6_gram20_leftRows.map Grid.ofRows
private theorem box27759_6_gram20_left_eq : splitChild? row27759Orientation.signs box27759_6_gram0_right 0 0 1 9 (131583329399213) false = box27759_6_gram20_left := by decide +kernel

private def box27759_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram0_right 0 0 1 9 (131583329399213) true).map Grid.toRows)
private def box27759_6_gram20_right : Option (Grid 12) := box27759_6_gram20_rightRows.map Grid.ofRows
private theorem box27759_6_gram20_right_eq : splitChild? row27759Orientation.signs box27759_6_gram0_right 0 0 1 9 (131583329399213) true = box27759_6_gram20_right := by decide +kernel

private def box27759_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram20_left.bind (run row27759Orientation.signs 10 0xb1934391b581b384918485938493b19343919841))).map Grid.toRows)
private def box27759_6_gram21_run0 : Option (Grid 12) := box27759_6_gram21_run0Rows.map Grid.ofRows
private theorem box27759_6_gram21_run0_eq : (box27759_6_gram20_left.bind (run row27759Orientation.signs 10 0xb1934391b581b384918485938493b19343919841)) = box27759_6_gram21_run0 := by decide +kernel

private theorem box27759_6_gram21_run : box27759_6_gram20_left.bind (run row27759Orientation.signs 10 0xb1934391b581b384918485938493b19343919841) = box27759_6_gram21_run0 :=
  box27759_6_gram21_run0_eq

private def box27759_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram21_run0 0 0 8 9 (152372590130508) false).map Grid.toRows)
private def box27759_6_gram21_left : Option (Grid 12) := box27759_6_gram21_leftRows.map Grid.ofRows
private theorem box27759_6_gram21_left_eq : splitChild? row27759Orientation.signs box27759_6_gram21_run0 0 0 8 9 (152372590130508) false = box27759_6_gram21_left := by decide +kernel

private def box27759_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram21_run0 0 0 8 9 (152372590130508) true).map Grid.toRows)
private def box27759_6_gram21_right : Option (Grid 12) := box27759_6_gram21_rightRows.map Grid.ofRows
private theorem box27759_6_gram21_right_eq : splitChild? row27759Orientation.signs box27759_6_gram21_run0 0 0 8 9 (152372590130508) true = box27759_6_gram21_right := by decide +kernel

private def box27759_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram21_left.bind (run row27759Orientation.signs 8 0x719497b4b48173b8b398b198a4858593))).map Grid.toRows)
private def box27759_6_gram22_run0 : Option (Grid 12) := box27759_6_gram22_run0Rows.map Grid.ofRows
private theorem box27759_6_gram22_run0_eq : (box27759_6_gram21_left.bind (run row27759Orientation.signs 8 0x719497b4b48173b8b398b198a4858593)) = box27759_6_gram22_run0 := by decide +kernel

private theorem box27759_6_gram22_run : box27759_6_gram21_left.bind (run row27759Orientation.signs 8 0x719497b4b48173b8b398b198a4858593) = box27759_6_gram22_run0 :=
  box27759_6_gram22_run0_eq

private def box27759_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram22_run0 0 0 1 9 (97492283675571) false).map Grid.toRows)
private def box27759_6_gram22_left : Option (Grid 12) := box27759_6_gram22_leftRows.map Grid.ofRows
private theorem box27759_6_gram22_left_eq : splitChild? row27759Orientation.signs box27759_6_gram22_run0 0 0 1 9 (97492283675571) false = box27759_6_gram22_left := by decide +kernel

private def box27759_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram22_run0 0 0 1 9 (97492283675571) true).map Grid.toRows)
private def box27759_6_gram22_right : Option (Grid 12) := box27759_6_gram22_rightRows.map Grid.ofRows
private theorem box27759_6_gram22_right_eq : splitChild? row27759Orientation.signs box27759_6_gram22_run0 0 0 1 9 (97492283675571) true = box27759_6_gram22_right := by decide +kernel

private def box27759_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram22_left.bind (run row27759Orientation.signs 6 0x41a5a1848493a48343914371))).map Grid.toRows)
private def box27759_6_gram23_run0 : Option (Grid 12) := box27759_6_gram23_run0Rows.map Grid.ofRows
private theorem box27759_6_gram23_run0_eq : (box27759_6_gram22_left.bind (run row27759Orientation.signs 6 0x41a5a1848493a48343914371)) = box27759_6_gram23_run0 := by decide +kernel

private theorem box27759_6_gram23_run : box27759_6_gram22_left.bind (run row27759Orientation.signs 6 0x41a5a1848493a48343914371) = box27759_6_gram23_run0 :=
  box27759_6_gram23_run0_eq

def box27759_6_gram23 : Tree 12 := .close 6 0x41a5a1848493a48343914371
private theorem box27759_6_gram23_checked : box27759_6_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram23_run (by decide +kernel)

private def box27759_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram22_right.bind (run row27759Orientation.signs 8 0x53b9b5a8b5938593ba73739197419541))).map Grid.toRows)
private def box27759_6_gram24_run0 : Option (Grid 12) := box27759_6_gram24_run0Rows.map Grid.ofRows
private theorem box27759_6_gram24_run0_eq : (box27759_6_gram22_right.bind (run row27759Orientation.signs 8 0x53b9b5a8b5938593ba73739197419541)) = box27759_6_gram24_run0 := by decide +kernel

private theorem box27759_6_gram24_run : box27759_6_gram22_right.bind (run row27759Orientation.signs 8 0x53b9b5a8b5938593ba73739197419541) = box27759_6_gram24_run0 :=
  box27759_6_gram24_run0_eq

def box27759_6_gram24 : Tree 12 := .close 8 0x53b9b5a8b5938593ba73739197419541
private theorem box27759_6_gram24_checked : box27759_6_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram24_run (by decide +kernel)

def box27759_6_gram22 : Tree 12 := .split 8 0x719497b4b48173b8b398b198a4858593 1 9 (97492283675571) box27759_6_gram23 box27759_6_gram24
private theorem box27759_6_gram22_checked : box27759_6_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27759_6_gram22_run box27759_6_gram22_left_eq box27759_6_gram22_right_eq box27759_6_gram23_checked box27759_6_gram24_checked

private def box27759_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram21_right.bind (run row27759Orientation.signs 31 0x71a5a795a195a785a975a17571949784a184a954a154a7b3859384938193a453739143919741954175415341a9b843b8b398a48571949784758491848493))).map Grid.toRows)
private def box27759_6_gram25_run0 : Option (Grid 12) := box27759_6_gram25_run0Rows.map Grid.ofRows
private theorem box27759_6_gram25_run0_eq : (box27759_6_gram21_right.bind (run row27759Orientation.signs 31 0x71a5a795a195a785a975a17571949784a184a954a154a7b3859384938193a453739143919741954175415341a9b843b8b398a48571949784758491848493)) = box27759_6_gram25_run0 := by decide +kernel

private theorem box27759_6_gram25_run : box27759_6_gram21_right.bind (run row27759Orientation.signs 31 0x71a5a795a195a785a975a17571949784a184a954a154a7b3859384938193a453739143919741954175415341a9b843b8b398a48571949784758491848493) = box27759_6_gram25_run0 :=
  box27759_6_gram25_run0_eq

def box27759_6_gram25 : Tree 12 := .close 31 0x71a5a795a195a785a975a17571949784a184a954a154a7b3859384938193a453739143919741954175415341a9b843b8b398a48571949784758491848493
private theorem box27759_6_gram25_checked : box27759_6_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram25_run (by decide +kernel)

def box27759_6_gram21 : Tree 12 := .split 10 0xb1934391b581b384918485938493b19343919841 8 9 (152372590130508) box27759_6_gram22 box27759_6_gram25
private theorem box27759_6_gram21_checked : box27759_6_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27759_6_gram21_run box27759_6_gram21_left_eq box27759_6_gram21_right_eq box27759_6_gram22_checked box27759_6_gram25_checked

private theorem box27759_6_gram26_run : box27759_6_gram20_right.bind (run row27759Orientation.signs 0 0x0) = box27759_6_gram20_right :=
  run_from_zero row27759Orientation.signs 0 box27759_6_gram20_right

private def box27759_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram20_right 0 0 8 9 (160910657686000) false).map Grid.toRows)
private def box27759_6_gram26_left : Option (Grid 12) := box27759_6_gram26_leftRows.map Grid.ofRows
private theorem box27759_6_gram26_left_eq : splitChild? row27759Orientation.signs box27759_6_gram20_right 0 0 8 9 (160910657686000) false = box27759_6_gram26_left := by decide +kernel

private def box27759_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram20_right 0 0 8 9 (160910657686000) true).map Grid.toRows)
private def box27759_6_gram26_right : Option (Grid 12) := box27759_6_gram26_rightRows.map Grid.ofRows
private theorem box27759_6_gram26_right_eq : splitChild? row27759Orientation.signs box27759_6_gram20_right 0 0 8 9 (160910657686000) true = box27759_6_gram26_right := by decide +kernel

private def box27759_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram26_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593))).map Grid.toRows)
private def box27759_6_gram27_run0 : Option (Grid 12) := box27759_6_gram27_run0Rows.map Grid.ofRows
private theorem box27759_6_gram27_run0_eq : (box27759_6_gram26_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593)) = box27759_6_gram27_run0 := by decide +kernel

private theorem box27759_6_gram27_run : box27759_6_gram26_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593) = box27759_6_gram27_run0 :=
  box27759_6_gram27_run0_eq

private def box27759_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram27_run0 0 0 1 9 (168978631943128) false).map Grid.toRows)
private def box27759_6_gram27_left : Option (Grid 12) := box27759_6_gram27_leftRows.map Grid.ofRows
private theorem box27759_6_gram27_left_eq : splitChild? row27759Orientation.signs box27759_6_gram27_run0 0 0 1 9 (168978631943128) false = box27759_6_gram27_left := by decide +kernel

private def box27759_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram27_run0 0 0 1 9 (168978631943128) true).map Grid.toRows)
private def box27759_6_gram27_right : Option (Grid 12) := box27759_6_gram27_rightRows.map Grid.ofRows
private theorem box27759_6_gram27_right_eq : splitChild? row27759Orientation.signs box27759_6_gram27_run0 0 0 1 9 (168978631943128) true = box27759_6_gram27_right := by decide +kernel

private def box27759_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram27_left.bind (run row27759Orientation.signs 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541))).map Grid.toRows)
private def box27759_6_gram28_run0 : Option (Grid 12) := box27759_6_gram28_run0Rows.map Grid.ofRows
private theorem box27759_6_gram28_run0_eq : (box27759_6_gram27_left.bind (run row27759Orientation.signs 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541)) = box27759_6_gram28_run0 := by decide +kernel

private theorem box27759_6_gram28_run : box27759_6_gram27_left.bind (run row27759Orientation.signs 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541) = box27759_6_gram28_run0 :=
  box27759_6_gram28_run0_eq

def box27759_6_gram28 : Tree 12 := .close 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541
private theorem box27759_6_gram28_checked : box27759_6_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram28_run (by decide +kernel)

private def box27759_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram27_right.bind (run row27759Orientation.signs 14 0xa395a953a941a9b8a193ba71b198a954a154b1938193a45343919541))).map Grid.toRows)
private def box27759_6_gram29_run0 : Option (Grid 12) := box27759_6_gram29_run0Rows.map Grid.ofRows
private theorem box27759_6_gram29_run0_eq : (box27759_6_gram27_right.bind (run row27759Orientation.signs 14 0xa395a953a941a9b8a193ba71b198a954a154b1938193a45343919541)) = box27759_6_gram29_run0 := by decide +kernel

private theorem box27759_6_gram29_run : box27759_6_gram27_right.bind (run row27759Orientation.signs 14 0xa395a953a941a9b8a193ba71b198a954a154b1938193a45343919541) = box27759_6_gram29_run0 :=
  box27759_6_gram29_run0_eq

def box27759_6_gram29 : Tree 12 := .close 14 0xa395a953a941a9b8a193ba71b198a954a154b1938193a45343919541
private theorem box27759_6_gram29_checked : box27759_6_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram29_run (by decide +kernel)

def box27759_6_gram27 : Tree 12 := .split 5 0xa4858490a9b8b3988593 1 9 (168978631943128) box27759_6_gram28 box27759_6_gram29
private theorem box27759_6_gram27_checked : box27759_6_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27759_6_gram27_run box27759_6_gram27_left_eq box27759_6_gram27_right_eq box27759_6_gram28_checked box27759_6_gram29_checked

private def box27759_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram26_right.bind (run row27759Orientation.signs 10 0xb397a987a7b397b873b8b3987398a48585938490))).map Grid.toRows)
private def box27759_6_gram30_run0 : Option (Grid 12) := box27759_6_gram30_run0Rows.map Grid.ofRows
private theorem box27759_6_gram30_run0_eq : (box27759_6_gram26_right.bind (run row27759Orientation.signs 10 0xb397a987a7b397b873b8b3987398a48585938490)) = box27759_6_gram30_run0 := by decide +kernel

private theorem box27759_6_gram30_run : box27759_6_gram26_right.bind (run row27759Orientation.signs 10 0xb397a987a7b397b873b8b3987398a48585938490) = box27759_6_gram30_run0 :=
  box27759_6_gram30_run0_eq

private def box27759_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram30_run0 0 0 1 9 (168978631943128) false).map Grid.toRows)
private def box27759_6_gram30_left : Option (Grid 12) := box27759_6_gram30_leftRows.map Grid.ofRows
private theorem box27759_6_gram30_left_eq : splitChild? row27759Orientation.signs box27759_6_gram30_run0 0 0 1 9 (168978631943128) false = box27759_6_gram30_left := by decide +kernel

private def box27759_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_6_gram30_run0 0 0 1 9 (168978631943128) true).map Grid.toRows)
private def box27759_6_gram30_right : Option (Grid 12) := box27759_6_gram30_rightRows.map Grid.ofRows
private theorem box27759_6_gram30_right_eq : splitChild? row27759Orientation.signs box27759_6_gram30_run0 0 0 1 9 (168978631943128) true = box27759_6_gram30_right := by decide +kernel

private def box27759_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram30_left.bind (run row27759Orientation.signs 26 0xb795b5a3ba53ba71b3a9a9b8b5a8b198b597a154b5938593a953a453b581984185415341a485a97575948593b193819343919541))).map Grid.toRows)
private def box27759_6_gram31_run0 : Option (Grid 12) := box27759_6_gram31_run0Rows.map Grid.ofRows
private theorem box27759_6_gram31_run0_eq : (box27759_6_gram30_left.bind (run row27759Orientation.signs 26 0xb795b5a3ba53ba71b3a9a9b8b5a8b198b597a154b5938593a953a453b581984185415341a485a97575948593b193819343919541)) = box27759_6_gram31_run0 := by decide +kernel

private theorem box27759_6_gram31_run : box27759_6_gram30_left.bind (run row27759Orientation.signs 26 0xb795b5a3ba53ba71b3a9a9b8b5a8b198b597a154b5938593a953a453b581984185415341a485a97575948593b193819343919541) = box27759_6_gram31_run0 :=
  box27759_6_gram31_run0_eq

def box27759_6_gram31 : Tree 12 := .close 26 0xb795b5a3ba53ba71b3a9a9b8b5a8b198b597a154b5938593a953a453b581984185415341a485a97575948593b193819343919541
private theorem box27759_6_gram31_checked : box27759_6_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27759_6_gram31_run (by decide +kernel)

private def box27759_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_6_gram30_right.bind (run row27759Orientation.signs 19 0x908797b5b5a3ba93b593b3a953a9a9b8b5a8a953b581ba71b197a984a154b193a45343919541))).map Grid.toRows)
private def box27759_6_gram32_run0 : Option (Grid 12) := box27759_6_gram32_run0Rows.map Grid.ofRows
private theorem box27759_6_gram32_run0_eq : (box27759_6_gram30_right.bind (run row27759Orientation.signs 19 0x908797b5b5a3ba93b593b3a953a9a9b8b5a8a953b581ba71b197a984a154b193a45343919541)) = box27759_6_gram32_run0 := by decide +kernel

private theorem box27759_6_gram32_run : box27759_6_gram30_right.bind (run row27759Orientation.signs 19 0x908797b5b5a3ba93b593b3a953a9a9b8b5a8a953b581ba71b197a984a154b193a45343919541) = box27759_6_gram32_run0 :=
  box27759_6_gram32_run0_eq

def box27759_6_gram32 : Tree 12 := .close 19 0x908797b5b5a3ba93b593b3a953a9a9b8b5a8a953b581ba71b197a984a154b193a45343919541
private theorem box27759_6_gram32_checked : box27759_6_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box27759_6_gram32_run (by decide +kernel)

def box27759_6_gram30 : Tree 12 := .split 10 0xb397a987a7b397b873b8b3987398a48585938490 1 9 (168978631943128) box27759_6_gram31 box27759_6_gram32
private theorem box27759_6_gram30_checked : box27759_6_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram30_run box27759_6_gram30_left_eq box27759_6_gram30_right_eq box27759_6_gram31_checked box27759_6_gram32_checked

def box27759_6_gram26 : Tree 12 := .split 0 0x0 8 9 (160910657686000) box27759_6_gram27 box27759_6_gram30
private theorem box27759_6_gram26_checked : box27759_6_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram26_run box27759_6_gram26_left_eq box27759_6_gram26_right_eq box27759_6_gram27_checked box27759_6_gram30_checked

def box27759_6_gram20 : Tree 12 := .split 0 0x0 1 9 (131583329399213) box27759_6_gram21 box27759_6_gram26
private theorem box27759_6_gram20_checked : box27759_6_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_6_gram20_run box27759_6_gram20_left_eq box27759_6_gram20_right_eq box27759_6_gram21_checked box27759_6_gram26_checked

def box27759_6_gram0 : Tree 12 := .split 4 0xba82a78182714390 8 9 (115447380884958) box27759_6_gram1 box27759_6_gram20
private theorem box27759_6_gram0_checked : box27759_6_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_6_start = true :=
  Tree.checkToFrom_split_eq box27759_6_gram0_run box27759_6_gram0_left_eq box27759_6_gram0_right_eq box27759_6_gram1_checked box27759_6_gram20_checked

def box27759_6 : CoherenceTree 12 := .box box27759_6_gram0

theorem box27759_6_checked : box27759_6.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27759_6_gram0)
    box27759_6_start_eq box27759_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
