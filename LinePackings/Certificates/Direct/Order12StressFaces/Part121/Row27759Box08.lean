module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27759_8_start : Option (Grid 12) := box27759_8_startRows.map Grid.ofRows
private theorem box27759_8_start_eq : (some (angleStart row27759Pattern row27759Cuts (206743370393976, 207112806300908))) = box27759_8_start := by decide +kernel

private def box27759_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_start.bind (run row27759Orientation.signs 5 0xb384ba82a78182714390))).map Grid.toRows)
private def box27759_8_gram0_run0 : Option (Grid 12) := box27759_8_gram0_run0Rows.map Grid.ofRows
private theorem box27759_8_gram0_run0_eq : (box27759_8_start.bind (run row27759Orientation.signs 5 0xb384ba82a78182714390)) = box27759_8_gram0_run0 := by decide +kernel

private theorem box27759_8_gram0_run : box27759_8_start.bind (run row27759Orientation.signs 5 0xb384ba82a78182714390) = box27759_8_gram0_run0 :=
  box27759_8_gram0_run0_eq

private def box27759_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram0_run0 0 0 8 9 (116833522949415) false).map Grid.toRows)
private def box27759_8_gram0_left : Option (Grid 12) := box27759_8_gram0_leftRows.map Grid.ofRows
private theorem box27759_8_gram0_left_eq : splitChild? row27759Orientation.signs box27759_8_gram0_run0 0 0 8 9 (116833522949415) false = box27759_8_gram0_left := by decide +kernel

private def box27759_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram0_run0 0 0 8 9 (116833522949415) true).map Grid.toRows)
private def box27759_8_gram0_right : Option (Grid 12) := box27759_8_gram0_rightRows.map Grid.ofRows
private theorem box27759_8_gram0_right_eq : splitChild? row27759Orientation.signs box27759_8_gram0_run0 0 0 8 9 (116833522949415) true = box27759_8_gram0_right := by decide +kernel

private def box27759_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_8_gram1_run0 : Option (Grid 12) := box27759_8_gram1_run0Rows.map Grid.ofRows
private theorem box27759_8_gram1_run0_eq : (box27759_8_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_8_gram1_run0 := by decide +kernel

private theorem box27759_8_gram1_run : box27759_8_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_8_gram1_run0 :=
  box27759_8_gram1_run0_eq

private def box27759_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram1_run0 0 0 1 9 (142153186318984) false).map Grid.toRows)
private def box27759_8_gram1_left : Option (Grid 12) := box27759_8_gram1_leftRows.map Grid.ofRows
private theorem box27759_8_gram1_left_eq : splitChild? row27759Orientation.signs box27759_8_gram1_run0 0 0 1 9 (142153186318984) false = box27759_8_gram1_left := by decide +kernel

private def box27759_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram1_run0 0 0 1 9 (142153186318984) true).map Grid.toRows)
private def box27759_8_gram1_right : Option (Grid 12) := box27759_8_gram1_rightRows.map Grid.ofRows
private theorem box27759_8_gram1_right_eq : splitChild? row27759Orientation.signs box27759_8_gram1_run0 0 0 1 9 (142153186318984) true = box27759_8_gram1_right := by decide +kernel

private def box27759_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091))).map Grid.toRows)
private def box27759_8_gram2_run0 : Option (Grid 12) := box27759_8_gram2_run0Rows.map Grid.ofRows
private theorem box27759_8_gram2_run0_eq : (box27759_8_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091)) = box27759_8_gram2_run0 := by decide +kernel

private theorem box27759_8_gram2_run : box27759_8_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091) = box27759_8_gram2_run0 :=
  box27759_8_gram2_run0_eq

private def box27759_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram2_run0 0 0 8 9 (73719702167347) false).map Grid.toRows)
private def box27759_8_gram2_left : Option (Grid 12) := box27759_8_gram2_leftRows.map Grid.ofRows
private theorem box27759_8_gram2_left_eq : splitChild? row27759Orientation.signs box27759_8_gram2_run0 0 0 8 9 (73719702167347) false = box27759_8_gram2_left := by decide +kernel

private def box27759_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram2_run0 0 0 8 9 (73719702167347) true).map Grid.toRows)
private def box27759_8_gram2_right : Option (Grid 12) := box27759_8_gram2_rightRows.map Grid.ofRows
private theorem box27759_8_gram2_right_eq : splitChild? row27759Orientation.signs box27759_8_gram2_run0 0 0 8 9 (73719702167347) true = box27759_8_gram2_right := by decide +kernel

private def box27759_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183))).map Grid.toRows)
private def box27759_8_gram3_run0 : Option (Grid 12) := box27759_8_gram3_run0Rows.map Grid.ofRows
private theorem box27759_8_gram3_run0_eq : (box27759_8_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183)) = box27759_8_gram3_run0 := by decide +kernel

private theorem box27759_8_gram3_run : box27759_8_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183) = box27759_8_gram3_run0 :=
  box27759_8_gram3_run0_eq

def box27759_8_gram3 : Tree 12 := .close 7 0x41a5a495a195a9539541a9839183
private theorem box27759_8_gram3_checked : box27759_8_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram3_run (by decide +kernel)

private def box27759_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram2_right.bind (run row27759Orientation.signs 15 0xba828271b490a9b8719497b490539540b490b08390535341403143b9b398))).map Grid.toRows)
private def box27759_8_gram4_run0 : Option (Grid 12) := box27759_8_gram4_run0Rows.map Grid.ofRows
private theorem box27759_8_gram4_run0_eq : (box27759_8_gram2_right.bind (run row27759Orientation.signs 15 0xba828271b490a9b8719497b490539540b490b08390535341403143b9b398)) = box27759_8_gram4_run0 := by decide +kernel

private theorem box27759_8_gram4_run : box27759_8_gram2_right.bind (run row27759Orientation.signs 15 0xba828271b490a9b8719497b490539540b490b08390535341403143b9b398) = box27759_8_gram4_run0 :=
  box27759_8_gram4_run0_eq

private def box27759_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram4_run0 0 0 1 9 (109673376328022) false).map Grid.toRows)
private def box27759_8_gram4_left : Option (Grid 12) := box27759_8_gram4_leftRows.map Grid.ofRows
private theorem box27759_8_gram4_left_eq : splitChild? row27759Orientation.signs box27759_8_gram4_run0 0 0 1 9 (109673376328022) false = box27759_8_gram4_left := by decide +kernel

private def box27759_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram4_run0 0 0 1 9 (109673376328022) true).map Grid.toRows)
private def box27759_8_gram4_right : Option (Grid 12) := box27759_8_gram4_rightRows.map Grid.ofRows
private theorem box27759_8_gram4_right_eq : splitChild? row27759Orientation.signs box27759_8_gram4_run0 0 0 1 9 (109673376328022) true = box27759_8_gram4_right := by decide +kernel

private def box27759_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram4_left.bind (run row27759Orientation.signs 10 0x53b9b5a8b3948593ba7385917391439197419541))).map Grid.toRows)
private def box27759_8_gram5_run0 : Option (Grid 12) := box27759_8_gram5_run0Rows.map Grid.ofRows
private theorem box27759_8_gram5_run0_eq : (box27759_8_gram4_left.bind (run row27759Orientation.signs 10 0x53b9b5a8b3948593ba7385917391439197419541)) = box27759_8_gram5_run0 := by decide +kernel

private theorem box27759_8_gram5_run : box27759_8_gram4_left.bind (run row27759Orientation.signs 10 0x53b9b5a8b3948593ba7385917391439197419541) = box27759_8_gram5_run0 :=
  box27759_8_gram5_run0_eq

def box27759_8_gram5 : Tree 12 := .close 10 0x53b9b5a8b3948593ba7385917391439197419541
private theorem box27759_8_gram5_checked : box27759_8_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram5_run (by decide +kernel)

private def box27759_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram4_right.bind (run row27759Orientation.signs 23 0x80a4a094a084a954a05484a3a453905353415041403143b9b395b5a8a485b593859384b15341b193439150919541))).map Grid.toRows)
private def box27759_8_gram6_run0 : Option (Grid 12) := box27759_8_gram6_run0Rows.map Grid.ofRows
private theorem box27759_8_gram6_run0_eq : (box27759_8_gram4_right.bind (run row27759Orientation.signs 23 0x80a4a094a084a954a05484a3a453905353415041403143b9b395b5a8a485b593859384b15341b193439150919541)) = box27759_8_gram6_run0 := by decide +kernel

private theorem box27759_8_gram6_run : box27759_8_gram4_right.bind (run row27759Orientation.signs 23 0x80a4a094a084a954a05484a3a453905353415041403143b9b395b5a8a485b593859384b15341b193439150919541) = box27759_8_gram6_run0 :=
  box27759_8_gram6_run0_eq

def box27759_8_gram6 : Tree 12 := .close 23 0x80a4a094a084a954a05484a3a453905353415041403143b9b395b5a8a485b593859384b15341b193439150919541
private theorem box27759_8_gram6_checked : box27759_8_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram6_run (by decide +kernel)

def box27759_8_gram4 : Tree 12 := .split 15 0xba828271b490a9b8719497b490539540b490b08390535341403143b9b398 1 9 (109673376328022) box27759_8_gram5 box27759_8_gram6
private theorem box27759_8_gram4_checked : box27759_8_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram4_run box27759_8_gram4_left_eq box27759_8_gram4_right_eq box27759_8_gram5_checked box27759_8_gram6_checked

def box27759_8_gram2 : Tree 12 := .split 8 0xb5318031b493b1938193439180915091 8 9 (73719702167347) box27759_8_gram3 box27759_8_gram4
private theorem box27759_8_gram2_checked : box27759_8_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_8_gram2_run box27759_8_gram2_left_eq box27759_8_gram2_right_eq box27759_8_gram3_checked box27759_8_gram4_checked

private theorem box27759_8_gram7_run : box27759_8_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_8_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_8_gram1_right

private def box27759_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram1_right 0 0 8 9 (71693881273668) false).map Grid.toRows)
private def box27759_8_gram7_left : Option (Grid 12) := box27759_8_gram7_leftRows.map Grid.ofRows
private theorem box27759_8_gram7_left_eq : splitChild? row27759Orientation.signs box27759_8_gram1_right 0 0 8 9 (71693881273668) false = box27759_8_gram7_left := by decide +kernel

private def box27759_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram1_right 0 0 8 9 (71693881273668) true).map Grid.toRows)
private def box27759_8_gram7_right : Option (Grid 12) := box27759_8_gram7_rightRows.map Grid.ofRows
private theorem box27759_8_gram7_right_eq : splitChild? row27759Orientation.signs box27759_8_gram1_right 0 0 8 9 (71693881273668) true = box27759_8_gram7_right := by decide +kernel

private def box27759_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram7_left.bind (run row27759Orientation.signs 22 0xa094a954a453a451a05143b9a1b8ba71a154b193a451b490a798b398a15498b3b083a495a953b3988093a983))).map Grid.toRows)
private def box27759_8_gram8_run0 : Option (Grid 12) := box27759_8_gram8_run0Rows.map Grid.ofRows
private theorem box27759_8_gram8_run0_eq : (box27759_8_gram7_left.bind (run row27759Orientation.signs 22 0xa094a954a453a451a05143b9a1b8ba71a154b193a451b490a798b398a15498b3b083a495a953b3988093a983)) = box27759_8_gram8_run0 := by decide +kernel

private theorem box27759_8_gram8_run : box27759_8_gram7_left.bind (run row27759Orientation.signs 22 0xa094a954a453a451a05143b9a1b8ba71a154b193a451b490a798b398a15498b3b083a495a953b3988093a983) = box27759_8_gram8_run0 :=
  box27759_8_gram8_run0_eq

def box27759_8_gram8 : Tree 12 := .close 22 0xa094a954a453a451a05143b9a1b8ba71a154b193a451b490a798b398a15498b3b083a495a953b3988093a983
private theorem box27759_8_gram8_checked : box27759_8_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram8_run (by decide +kernel)

private def box27759_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram7_right.bind (run row27759Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27759_8_gram9_run0 : Option (Grid 12) := box27759_8_gram9_run0Rows.map Grid.ofRows
private theorem box27759_8_gram9_run0_eq : (box27759_8_gram7_right.bind (run row27759Orientation.signs 1 0xb398)) = box27759_8_gram9_run0 := by decide +kernel

private theorem box27759_8_gram9_run : box27759_8_gram7_right.bind (run row27759Orientation.signs 1 0xb398) = box27759_8_gram9_run0 :=
  box27759_8_gram9_run0_eq

private def box27759_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram9_run0 0 0 1 9 (174632996309946) false).map Grid.toRows)
private def box27759_8_gram9_left : Option (Grid 12) := box27759_8_gram9_leftRows.map Grid.ofRows
private theorem box27759_8_gram9_left_eq : splitChild? row27759Orientation.signs box27759_8_gram9_run0 0 0 1 9 (174632996309946) false = box27759_8_gram9_left := by decide +kernel

private def box27759_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram9_run0 0 0 1 9 (174632996309946) true).map Grid.toRows)
private def box27759_8_gram9_right : Option (Grid 12) := box27759_8_gram9_rightRows.map Grid.ofRows
private theorem box27759_8_gram9_right_eq : splitChild? row27759Orientation.signs box27759_8_gram9_run0 0 0 1 9 (174632996309946) true = box27759_8_gram9_right := by decide +kernel

private def box27759_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram9_left.bind (run row27759Orientation.signs 7 0x53414031b1938093439195419031))).map Grid.toRows)
private def box27759_8_gram10_run0 : Option (Grid 12) := box27759_8_gram10_run0Rows.map Grid.ofRows
private theorem box27759_8_gram10_run0_eq : (box27759_8_gram9_left.bind (run row27759Orientation.signs 7 0x53414031b1938093439195419031)) = box27759_8_gram10_run0 := by decide +kernel

private theorem box27759_8_gram10_run : box27759_8_gram9_left.bind (run row27759Orientation.signs 7 0x53414031b1938093439195419031) = box27759_8_gram10_run0 :=
  box27759_8_gram10_run0_eq

private def box27759_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram10_run0 0 0 8 9 (94263702111541) false).map Grid.toRows)
private def box27759_8_gram10_left : Option (Grid 12) := box27759_8_gram10_leftRows.map Grid.ofRows
private theorem box27759_8_gram10_left_eq : splitChild? row27759Orientation.signs box27759_8_gram10_run0 0 0 8 9 (94263702111541) false = box27759_8_gram10_left := by decide +kernel

private def box27759_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram10_run0 0 0 8 9 (94263702111541) true).map Grid.toRows)
private def box27759_8_gram10_right : Option (Grid 12) := box27759_8_gram10_rightRows.map Grid.ofRows
private theorem box27759_8_gram10_right_eq : splitChild? row27759Orientation.signs box27759_8_gram10_run0 0 0 8 9 (94263702111541) true = box27759_8_gram10_right := by decide +kernel

private def box27759_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram10_left.bind (run row27759Orientation.signs 8 0x41a5a195a953534143a5a495a953a983))).map Grid.toRows)
private def box27759_8_gram11_run0 : Option (Grid 12) := box27759_8_gram11_run0Rows.map Grid.ofRows
private theorem box27759_8_gram11_run0_eq : (box27759_8_gram10_left.bind (run row27759Orientation.signs 8 0x41a5a195a953534143a5a495a953a983)) = box27759_8_gram11_run0 := by decide +kernel

private theorem box27759_8_gram11_run : box27759_8_gram10_left.bind (run row27759Orientation.signs 8 0x41a5a195a953534143a5a495a953a983) = box27759_8_gram11_run0 :=
  box27759_8_gram11_run0_eq

def box27759_8_gram11 : Tree 12 := .close 8 0x41a5a195a953534143a5a495a953a983
private theorem box27759_8_gram11_checked : box27759_8_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram11_run (by decide +kernel)

private def box27759_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram10_right.bind (run row27759Orientation.signs 14 0x9043435153b9b5a8ba43b490a485b08384b18031b398b19885938193))).map Grid.toRows)
private def box27759_8_gram12_run0 : Option (Grid 12) := box27759_8_gram12_run0Rows.map Grid.ofRows
private theorem box27759_8_gram12_run0_eq : (box27759_8_gram10_right.bind (run row27759Orientation.signs 14 0x9043435153b9b5a8ba43b490a485b08384b18031b398b19885938193)) = box27759_8_gram12_run0 := by decide +kernel

private theorem box27759_8_gram12_run : box27759_8_gram10_right.bind (run row27759Orientation.signs 14 0x9043435153b9b5a8ba43b490a485b08384b18031b398b19885938193) = box27759_8_gram12_run0 :=
  box27759_8_gram12_run0_eq

def box27759_8_gram12 : Tree 12 := .close 14 0x9043435153b9b5a8ba43b490a485b08384b18031b398b19885938193
private theorem box27759_8_gram12_checked : box27759_8_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram12_run (by decide +kernel)

def box27759_8_gram10 : Tree 12 := .split 7 0x53414031b1938093439195419031 8 9 (94263702111541) box27759_8_gram11 box27759_8_gram12
private theorem box27759_8_gram10_checked : box27759_8_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27759_8_gram10_run box27759_8_gram10_left_eq box27759_8_gram10_right_eq box27759_8_gram11_checked box27759_8_gram12_checked

private def box27759_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram9_right.bind (run row27759Orientation.signs 4 0x5043439195419031))).map Grid.toRows)
private def box27759_8_gram13_run0 : Option (Grid 12) := box27759_8_gram13_run0Rows.map Grid.ofRows
private theorem box27759_8_gram13_run0_eq : (box27759_8_gram9_right.bind (run row27759Orientation.signs 4 0x5043439195419031)) = box27759_8_gram13_run0 := by decide +kernel

private theorem box27759_8_gram13_run : box27759_8_gram9_right.bind (run row27759Orientation.signs 4 0x5043439195419031) = box27759_8_gram13_run0 :=
  box27759_8_gram13_run0_eq

private def box27759_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram13_run0 0 0 8 9 (94263702111541) false).map Grid.toRows)
private def box27759_8_gram13_left : Option (Grid 12) := box27759_8_gram13_leftRows.map Grid.ofRows
private theorem box27759_8_gram13_left_eq : splitChild? row27759Orientation.signs box27759_8_gram13_run0 0 0 8 9 (94263702111541) false = box27759_8_gram13_left := by decide +kernel

private def box27759_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram13_run0 0 0 8 9 (94263702111541) true).map Grid.toRows)
private def box27759_8_gram13_right : Option (Grid 12) := box27759_8_gram13_rightRows.map Grid.ofRows
private theorem box27759_8_gram13_right_eq : splitChild? row27759Orientation.signs box27759_8_gram13_run0 0 0 8 9 (94263702111541) true = box27759_8_gram13_right := by decide +kernel

private def box27759_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram13_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_8_gram14_run0 : Option (Grid 12) := box27759_8_gram14_run0Rows.map Grid.ofRows
private theorem box27759_8_gram14_run0_eq : (box27759_8_gram13_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_8_gram14_run0 := by decide +kernel

private theorem box27759_8_gram14_run : box27759_8_gram13_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_8_gram14_run0 :=
  box27759_8_gram14_run0_eq

private def box27759_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram14_run0 0 0 1 9 (190872901305427) false).map Grid.toRows)
private def box27759_8_gram14_left : Option (Grid 12) := box27759_8_gram14_leftRows.map Grid.ofRows
private theorem box27759_8_gram14_left_eq : splitChild? row27759Orientation.signs box27759_8_gram14_run0 0 0 1 9 (190872901305427) false = box27759_8_gram14_left := by decide +kernel

private def box27759_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram14_run0 0 0 1 9 (190872901305427) true).map Grid.toRows)
private def box27759_8_gram14_right : Option (Grid 12) := box27759_8_gram14_rightRows.map Grid.ofRows
private theorem box27759_8_gram14_right_eq : splitChild? row27759Orientation.signs box27759_8_gram14_run0 0 0 1 9 (190872901305427) true = box27759_8_gram14_right := by decide +kernel

private def box27759_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram14_left.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541))).map Grid.toRows)
private def box27759_8_gram15_run0 : Option (Grid 12) := box27759_8_gram15_run0Rows.map Grid.ofRows
private theorem box27759_8_gram15_run0_eq : (box27759_8_gram14_left.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541)) = box27759_8_gram15_run0 := by decide +kernel

private theorem box27759_8_gram15_run : box27759_8_gram14_left.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541) = box27759_8_gram15_run0 :=
  box27759_8_gram15_run0_eq

def box27759_8_gram15 : Tree 12 := .close 6 0x41a5a495a195a95353919541
private theorem box27759_8_gram15_checked : box27759_8_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram15_run (by decide +kernel)

private def box27759_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram14_right.bind (run row27759Orientation.signs 15 0x80a4a094a954a453a05153414395a4858593534184908093439195419031))).map Grid.toRows)
private def box27759_8_gram16_run0 : Option (Grid 12) := box27759_8_gram16_run0Rows.map Grid.ofRows
private theorem box27759_8_gram16_run0_eq : (box27759_8_gram14_right.bind (run row27759Orientation.signs 15 0x80a4a094a954a453a05153414395a4858593534184908093439195419031)) = box27759_8_gram16_run0 := by decide +kernel

private theorem box27759_8_gram16_run : box27759_8_gram14_right.bind (run row27759Orientation.signs 15 0x80a4a094a954a453a05153414395a4858593534184908093439195419031) = box27759_8_gram16_run0 :=
  box27759_8_gram16_run0_eq

def box27759_8_gram16 : Tree 12 := .close 15 0x80a4a094a954a453a05153414395a4858593534184908093439195419031
private theorem box27759_8_gram16_checked : box27759_8_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram16_run (by decide +kernel)

def box27759_8_gram14 : Tree 12 := .split 1 0xa983 1 9 (190872901305427) box27759_8_gram15 box27759_8_gram16
private theorem box27759_8_gram14_checked : box27759_8_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27759_8_gram14_run box27759_8_gram14_left_eq box27759_8_gram14_right_eq box27759_8_gram15_checked box27759_8_gram16_checked

private def box27759_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram13_right.bind (run row27759Orientation.signs 8 0xa051a485a1838490a9b8859381938093))).map Grid.toRows)
private def box27759_8_gram17_run0 : Option (Grid 12) := box27759_8_gram17_run0Rows.map Grid.ofRows
private theorem box27759_8_gram17_run0_eq : (box27759_8_gram13_right.bind (run row27759Orientation.signs 8 0xa051a485a1838490a9b8859381938093)) = box27759_8_gram17_run0 := by decide +kernel

private theorem box27759_8_gram17_run : box27759_8_gram13_right.bind (run row27759Orientation.signs 8 0xa051a485a1838490a9b8859381938093) = box27759_8_gram17_run0 :=
  box27759_8_gram17_run0_eq

private def box27759_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram17_run0 0 0 1 9 (190872901305427) false).map Grid.toRows)
private def box27759_8_gram17_left : Option (Grid 12) := box27759_8_gram17_leftRows.map Grid.ofRows
private theorem box27759_8_gram17_left_eq : splitChild? row27759Orientation.signs box27759_8_gram17_run0 0 0 1 9 (190872901305427) false = box27759_8_gram17_left := by decide +kernel

private def box27759_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram17_run0 0 0 1 9 (190872901305427) true).map Grid.toRows)
private def box27759_8_gram17_right : Option (Grid 12) := box27759_8_gram17_rightRows.map Grid.ofRows
private theorem box27759_8_gram17_right_eq : splitChild? row27759Orientation.signs box27759_8_gram17_run0 0 0 1 9 (190872901305427) true = box27759_8_gram17_right := by decide +kernel

private def box27759_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram17_left.bind (run row27759Orientation.signs 15 0x10a8a095a094a0848093a953a45350438491539143915091409195419031))).map Grid.toRows)
private def box27759_8_gram18_run0 : Option (Grid 12) := box27759_8_gram18_run0Rows.map Grid.ofRows
private theorem box27759_8_gram18_run0_eq : (box27759_8_gram17_left.bind (run row27759Orientation.signs 15 0x10a8a095a094a0848093a953a45350438491539143915091409195419031)) = box27759_8_gram18_run0 := by decide +kernel

private theorem box27759_8_gram18_run : box27759_8_gram17_left.bind (run row27759Orientation.signs 15 0x10a8a095a094a0848093a953a45350438491539143915091409195419031) = box27759_8_gram18_run0 :=
  box27759_8_gram18_run0_eq

def box27759_8_gram18 : Tree 12 := .close 15 0x10a8a095a094a0848093a953a45350438491539143915091409195419031
private theorem box27759_8_gram18_checked : box27759_8_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram18_run (by decide +kernel)

private def box27759_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram17_right.bind (run row27759Orientation.signs 8 0xa395a9535341a940a084a954a4534391))).map Grid.toRows)
private def box27759_8_gram19_run0 : Option (Grid 12) := box27759_8_gram19_run0Rows.map Grid.ofRows
private theorem box27759_8_gram19_run0_eq : (box27759_8_gram17_right.bind (run row27759Orientation.signs 8 0xa395a9535341a940a084a954a4534391)) = box27759_8_gram19_run0 := by decide +kernel

private theorem box27759_8_gram19_run : box27759_8_gram17_right.bind (run row27759Orientation.signs 8 0xa395a9535341a940a084a954a4534391) = box27759_8_gram19_run0 :=
  box27759_8_gram19_run0_eq

def box27759_8_gram19 : Tree 12 := .close 8 0xa395a9535341a940a084a954a4534391
private theorem box27759_8_gram19_checked : box27759_8_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram19_run (by decide +kernel)

def box27759_8_gram17 : Tree 12 := .split 8 0xa051a485a1838490a9b8859381938093 1 9 (190872901305427) box27759_8_gram18 box27759_8_gram19
private theorem box27759_8_gram17_checked : box27759_8_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram17_run box27759_8_gram17_left_eq box27759_8_gram17_right_eq box27759_8_gram18_checked box27759_8_gram19_checked

def box27759_8_gram13 : Tree 12 := .split 4 0x5043439195419031 8 9 (94263702111541) box27759_8_gram14 box27759_8_gram17
private theorem box27759_8_gram13_checked : box27759_8_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram13_run box27759_8_gram13_left_eq box27759_8_gram13_right_eq box27759_8_gram14_checked box27759_8_gram17_checked

def box27759_8_gram9 : Tree 12 := .split 1 0xb398 1 9 (174632996309946) box27759_8_gram10 box27759_8_gram13
private theorem box27759_8_gram9_checked : box27759_8_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram9_run box27759_8_gram9_left_eq box27759_8_gram9_right_eq box27759_8_gram10_checked box27759_8_gram13_checked

def box27759_8_gram7 : Tree 12 := .split 0 0x0 8 9 (71693881273668) box27759_8_gram8 box27759_8_gram9
private theorem box27759_8_gram7_checked : box27759_8_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram7_run box27759_8_gram7_left_eq box27759_8_gram7_right_eq box27759_8_gram8_checked box27759_8_gram9_checked

def box27759_8_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (142153186318984) box27759_8_gram2 box27759_8_gram7
private theorem box27759_8_gram1_checked : box27759_8_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_8_gram1_run box27759_8_gram1_left_eq box27759_8_gram1_right_eq box27759_8_gram2_checked box27759_8_gram7_checked

private def box27759_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram0_right.bind (run row27759Orientation.signs 2 0x91848490))).map Grid.toRows)
private def box27759_8_gram20_run0 : Option (Grid 12) := box27759_8_gram20_run0Rows.map Grid.ofRows
private theorem box27759_8_gram20_run0_eq : (box27759_8_gram0_right.bind (run row27759Orientation.signs 2 0x91848490)) = box27759_8_gram20_run0 := by decide +kernel

private theorem box27759_8_gram20_run : box27759_8_gram0_right.bind (run row27759Orientation.signs 2 0x91848490) = box27759_8_gram20_run0 :=
  box27759_8_gram20_run0_eq

private def box27759_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram20_run0 0 0 1 9 (134124623755353) false).map Grid.toRows)
private def box27759_8_gram20_left : Option (Grid 12) := box27759_8_gram20_leftRows.map Grid.ofRows
private theorem box27759_8_gram20_left_eq : splitChild? row27759Orientation.signs box27759_8_gram20_run0 0 0 1 9 (134124623755353) false = box27759_8_gram20_left := by decide +kernel

private def box27759_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram20_run0 0 0 1 9 (134124623755353) true).map Grid.toRows)
private def box27759_8_gram20_right : Option (Grid 12) := box27759_8_gram20_rightRows.map Grid.ofRows
private theorem box27759_8_gram20_right_eq : splitChild? row27759Orientation.signs box27759_8_gram20_run0 0 0 1 9 (134124623755353) true = box27759_8_gram20_right := by decide +kernel

private def box27759_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram20_left.bind (run row27759Orientation.signs 11 0xb593b5819540b3848593b19390534391509198419741))).map Grid.toRows)
private def box27759_8_gram21_run0 : Option (Grid 12) := box27759_8_gram21_run0Rows.map Grid.ofRows
private theorem box27759_8_gram21_run0_eq : (box27759_8_gram20_left.bind (run row27759Orientation.signs 11 0xb593b5819540b3848593b19390534391509198419741)) = box27759_8_gram21_run0 := by decide +kernel

private theorem box27759_8_gram21_run : box27759_8_gram20_left.bind (run row27759Orientation.signs 11 0xb593b5819540b3848593b19390534391509198419741) = box27759_8_gram21_run0 :=
  box27759_8_gram21_run0_eq

private def box27759_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram21_run0 0 0 8 9 (151632481625346) false).map Grid.toRows)
private def box27759_8_gram21_left : Option (Grid 12) := box27759_8_gram21_leftRows.map Grid.ofRows
private theorem box27759_8_gram21_left_eq : splitChild? row27759Orientation.signs box27759_8_gram21_run0 0 0 8 9 (151632481625346) false = box27759_8_gram21_left := by decide +kernel

private def box27759_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram21_run0 0 0 8 9 (151632481625346) true).map Grid.toRows)
private def box27759_8_gram21_right : Option (Grid 12) := box27759_8_gram21_rightRows.map Grid.ofRows
private theorem box27759_8_gram21_right_eq : splitChild? row27759Orientation.signs box27759_8_gram21_run0 0 0 8 9 (151632481625346) true = box27759_8_gram21_right := by decide +kernel

private def box27759_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram21_left.bind (run row27759Orientation.signs 22 0xb5a8ba824371827171949184859384935341954097b4905343915091b481437173b8b398b198918484938193))).map Grid.toRows)
private def box27759_8_gram22_run0 : Option (Grid 12) := box27759_8_gram22_run0Rows.map Grid.ofRows
private theorem box27759_8_gram22_run0_eq : (box27759_8_gram21_left.bind (run row27759Orientation.signs 22 0xb5a8ba824371827171949184859384935341954097b4905343915091b481437173b8b398b198918484938193)) = box27759_8_gram22_run0 := by decide +kernel

private theorem box27759_8_gram22_run : box27759_8_gram21_left.bind (run row27759Orientation.signs 22 0xb5a8ba824371827171949184859384935341954097b4905343915091b481437173b8b398b198918484938193) = box27759_8_gram22_run0 :=
  box27759_8_gram22_run0_eq

private def box27759_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram22_run0 0 0 1 9 (103028120456118) false).map Grid.toRows)
private def box27759_8_gram22_left : Option (Grid 12) := box27759_8_gram22_leftRows.map Grid.ofRows
private theorem box27759_8_gram22_left_eq : splitChild? row27759Orientation.signs box27759_8_gram22_run0 0 0 1 9 (103028120456118) false = box27759_8_gram22_left := by decide +kernel

private def box27759_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram22_run0 0 0 1 9 (103028120456118) true).map Grid.toRows)
private def box27759_8_gram22_right : Option (Grid 12) := box27759_8_gram22_rightRows.map Grid.ofRows
private theorem box27759_8_gram22_right_eq : splitChild? row27759Orientation.signs box27759_8_gram22_run0 0 0 1 9 (103028120456118) true = box27759_8_gram22_right := by decide +kernel

private def box27759_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram22_left.bind (run row27759Orientation.signs 6 0xb395b384b593439195415341))).map Grid.toRows)
private def box27759_8_gram23_run0 : Option (Grid 12) := box27759_8_gram23_run0Rows.map Grid.ofRows
private theorem box27759_8_gram23_run0_eq : (box27759_8_gram22_left.bind (run row27759Orientation.signs 6 0xb395b384b593439195415341)) = box27759_8_gram23_run0 := by decide +kernel

private theorem box27759_8_gram23_run : box27759_8_gram22_left.bind (run row27759Orientation.signs 6 0xb395b384b593439195415341) = box27759_8_gram23_run0 :=
  box27759_8_gram23_run0_eq

def box27759_8_gram23 : Tree 12 := .close 6 0xb395b384b593439195415341
private theorem box27759_8_gram23_checked : box27759_8_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram23_run (by decide +kernel)

private def box27759_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram22_right.bind (run row27759Orientation.signs 4 0x93b8b395b5939541))).map Grid.toRows)
private def box27759_8_gram24_run0 : Option (Grid 12) := box27759_8_gram24_run0Rows.map Grid.ofRows
private theorem box27759_8_gram24_run0_eq : (box27759_8_gram22_right.bind (run row27759Orientation.signs 4 0x93b8b395b5939541)) = box27759_8_gram24_run0 := by decide +kernel

private theorem box27759_8_gram24_run : box27759_8_gram22_right.bind (run row27759Orientation.signs 4 0x93b8b395b5939541) = box27759_8_gram24_run0 :=
  box27759_8_gram24_run0_eq

def box27759_8_gram24 : Tree 12 := .close 4 0x93b8b395b5939541
private theorem box27759_8_gram24_checked : box27759_8_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram24_run (by decide +kernel)

def box27759_8_gram22 : Tree 12 := .split 22 0xb5a8ba824371827171949184859384935341954097b4905343915091b481437173b8b398b198918484938193 1 9 (103028120456118) box27759_8_gram23 box27759_8_gram24
private theorem box27759_8_gram22_checked : box27759_8_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27759_8_gram22_run box27759_8_gram22_left_eq box27759_8_gram22_right_eq box27759_8_gram23_checked box27759_8_gram24_checked

private def box27759_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram21_right.bind (run row27759Orientation.signs 23 0xb175b5a3ba53ba434391b781b571b4717541534143b8b5a8b398b597b197b187a485719497847584918485938493))).map Grid.toRows)
private def box27759_8_gram25_run0 : Option (Grid 12) := box27759_8_gram25_run0Rows.map Grid.ofRows
private theorem box27759_8_gram25_run0_eq : (box27759_8_gram21_right.bind (run row27759Orientation.signs 23 0xb175b5a3ba53ba434391b781b571b4717541534143b8b5a8b398b597b197b187a485719497847584918485938493)) = box27759_8_gram25_run0 := by decide +kernel

private theorem box27759_8_gram25_run : box27759_8_gram21_right.bind (run row27759Orientation.signs 23 0xb175b5a3ba53ba434391b781b571b4717541534143b8b5a8b398b597b197b187a485719497847584918485938493) = box27759_8_gram25_run0 :=
  box27759_8_gram25_run0_eq

def box27759_8_gram25 : Tree 12 := .close 23 0xb175b5a3ba53ba434391b781b571b4717541534143b8b5a8b398b597b197b187a485719497847584918485938493
private theorem box27759_8_gram25_checked : box27759_8_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram25_run (by decide +kernel)

def box27759_8_gram21 : Tree 12 := .split 11 0xb593b5819540b3848593b19390534391509198419741 8 9 (151632481625346) box27759_8_gram22 box27759_8_gram25
private theorem box27759_8_gram21_checked : box27759_8_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27759_8_gram21_run box27759_8_gram21_left_eq box27759_8_gram21_right_eq box27759_8_gram22_checked box27759_8_gram25_checked

private theorem box27759_8_gram26_run : box27759_8_gram20_right.bind (run row27759Orientation.signs 0 0x0) = box27759_8_gram20_right :=
  run_from_zero row27759Orientation.signs 0 box27759_8_gram20_right

private def box27759_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram20_right 0 0 8 9 (161973164625161) false).map Grid.toRows)
private def box27759_8_gram26_left : Option (Grid 12) := box27759_8_gram26_leftRows.map Grid.ofRows
private theorem box27759_8_gram26_left_eq : splitChild? row27759Orientation.signs box27759_8_gram20_right 0 0 8 9 (161973164625161) false = box27759_8_gram26_left := by decide +kernel

private def box27759_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram20_right 0 0 8 9 (161973164625161) true).map Grid.toRows)
private def box27759_8_gram26_right : Option (Grid 12) := box27759_8_gram26_rightRows.map Grid.ofRows
private theorem box27759_8_gram26_right_eq : splitChild? row27759Orientation.signs box27759_8_gram20_right 0 0 8 9 (161973164625161) true = box27759_8_gram26_right := by decide +kernel

private def box27759_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram26_left.bind (run row27759Orientation.signs 5 0xb583a9b8b398a4858593))).map Grid.toRows)
private def box27759_8_gram27_run0 : Option (Grid 12) := box27759_8_gram27_run0Rows.map Grid.ofRows
private theorem box27759_8_gram27_run0_eq : (box27759_8_gram26_left.bind (run row27759Orientation.signs 5 0xb583a9b8b398a4858593)) = box27759_8_gram27_run0 := by decide +kernel

private theorem box27759_8_gram27_run : box27759_8_gram26_left.bind (run row27759Orientation.signs 5 0xb583a9b8b398a4858593) = box27759_8_gram27_run0 :=
  box27759_8_gram27_run0_eq

private def box27759_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram27_run0 0 0 1 9 (170618715028130) false).map Grid.toRows)
private def box27759_8_gram27_left : Option (Grid 12) := box27759_8_gram27_leftRows.map Grid.ofRows
private theorem box27759_8_gram27_left_eq : splitChild? row27759Orientation.signs box27759_8_gram27_run0 0 0 1 9 (170618715028130) false = box27759_8_gram27_left := by decide +kernel

private def box27759_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram27_run0 0 0 1 9 (170618715028130) true).map Grid.toRows)
private def box27759_8_gram27_right : Option (Grid 12) := box27759_8_gram27_rightRows.map Grid.ofRows
private theorem box27759_8_gram27_right_eq : splitChild? row27759Orientation.signs box27759_8_gram27_run0 0 0 1 9 (170618715028130) true = box27759_8_gram27_right := by decide +kernel

private def box27759_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram27_left.bind (run row27759Orientation.signs 20 0x53b953a9a9b8b5a8ba71a941a954a154b593a183a4535341b198a48585938493b193819343919541))).map Grid.toRows)
private def box27759_8_gram28_run0 : Option (Grid 12) := box27759_8_gram28_run0Rows.map Grid.ofRows
private theorem box27759_8_gram28_run0_eq : (box27759_8_gram27_left.bind (run row27759Orientation.signs 20 0x53b953a9a9b8b5a8ba71a941a954a154b593a183a4535341b198a48585938493b193819343919541)) = box27759_8_gram28_run0 := by decide +kernel

private theorem box27759_8_gram28_run : box27759_8_gram27_left.bind (run row27759Orientation.signs 20 0x53b953a9a9b8b5a8ba71a941a954a154b593a183a4535341b198a48585938493b193819343919541) = box27759_8_gram28_run0 :=
  box27759_8_gram28_run0_eq

def box27759_8_gram28 : Tree 12 := .close 20 0x53b953a9a9b8b5a8ba71a941a954a154b593a183a4535341b198a48585938493b193819343919541
private theorem box27759_8_gram28_checked : box27759_8_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram28_run (by decide +kernel)

private def box27759_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram27_right.bind (run row27759Orientation.signs 14 0xa9b8ba93a953a940a043a051a193a941a954a154a453504343919541))).map Grid.toRows)
private def box27759_8_gram29_run0 : Option (Grid 12) := box27759_8_gram29_run0Rows.map Grid.ofRows
private theorem box27759_8_gram29_run0_eq : (box27759_8_gram27_right.bind (run row27759Orientation.signs 14 0xa9b8ba93a953a940a043a051a193a941a954a154a453504343919541)) = box27759_8_gram29_run0 := by decide +kernel

private theorem box27759_8_gram29_run : box27759_8_gram27_right.bind (run row27759Orientation.signs 14 0xa9b8ba93a953a940a043a051a193a941a954a154a453504343919541) = box27759_8_gram29_run0 :=
  box27759_8_gram29_run0_eq

def box27759_8_gram29 : Tree 12 := .close 14 0xa9b8ba93a953a940a043a051a193a941a954a154a453504343919541
private theorem box27759_8_gram29_checked : box27759_8_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram29_run (by decide +kernel)

def box27759_8_gram27 : Tree 12 := .split 5 0xb583a9b8b398a4858593 1 9 (170618715028130) box27759_8_gram28 box27759_8_gram29
private theorem box27759_8_gram27_checked : box27759_8_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box27759_8_gram27_run box27759_8_gram27_left_eq box27759_8_gram27_right_eq box27759_8_gram28_checked box27759_8_gram29_checked

private def box27759_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram26_right.bind (run row27759Orientation.signs 10 0xa798a193a9b8b397a987ba7397b873b8b3987398))).map Grid.toRows)
private def box27759_8_gram30_run0 : Option (Grid 12) := box27759_8_gram30_run0Rows.map Grid.ofRows
private theorem box27759_8_gram30_run0_eq : (box27759_8_gram26_right.bind (run row27759Orientation.signs 10 0xa798a193a9b8b397a987ba7397b873b8b3987398)) = box27759_8_gram30_run0 := by decide +kernel

private theorem box27759_8_gram30_run : box27759_8_gram26_right.bind (run row27759Orientation.signs 10 0xa798a193a9b8b397a987ba7397b873b8b3987398) = box27759_8_gram30_run0 :=
  box27759_8_gram30_run0_eq

private def box27759_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram30_run0 0 0 1 9 (170618715028130) false).map Grid.toRows)
private def box27759_8_gram30_left : Option (Grid 12) := box27759_8_gram30_leftRows.map Grid.ofRows
private theorem box27759_8_gram30_left_eq : splitChild? row27759Orientation.signs box27759_8_gram30_run0 0 0 1 9 (170618715028130) false = box27759_8_gram30_left := by decide +kernel

private def box27759_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_8_gram30_run0 0 0 1 9 (170618715028130) true).map Grid.toRows)
private def box27759_8_gram30_right : Option (Grid 12) := box27759_8_gram30_rightRows.map Grid.ofRows
private theorem box27759_8_gram30_right_eq : splitChild? row27759Orientation.signs box27759_8_gram30_run0 0 0 1 9 (170618715028130) true = box27759_8_gram30_right := by decide +kernel

private def box27759_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram30_left.bind (run row27759Orientation.signs 9 0x41a5a195a193a953a9b8a975759498419541))).map Grid.toRows)
private def box27759_8_gram31_run0 : Option (Grid 12) := box27759_8_gram31_run0Rows.map Grid.ofRows
private theorem box27759_8_gram31_run0_eq : (box27759_8_gram30_left.bind (run row27759Orientation.signs 9 0x41a5a195a193a953a9b8a975759498419541)) = box27759_8_gram31_run0 := by decide +kernel

private theorem box27759_8_gram31_run : box27759_8_gram30_left.bind (run row27759Orientation.signs 9 0x41a5a195a193a953a9b8a975759498419541) = box27759_8_gram31_run0 :=
  box27759_8_gram31_run0_eq

def box27759_8_gram31 : Tree 12 := .close 9 0x41a5a195a193a953a9b8a975759498419541
private theorem box27759_8_gram31_checked : box27759_8_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box27759_8_gram31_run (by decide +kernel)

private def box27759_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_8_gram30_right.bind (run row27759Orientation.signs 14 0x53a9a9b8ba93b3a9a9b8a953ba71b197a984a154b193a4534391a451))).map Grid.toRows)
private def box27759_8_gram32_run0 : Option (Grid 12) := box27759_8_gram32_run0Rows.map Grid.ofRows
private theorem box27759_8_gram32_run0_eq : (box27759_8_gram30_right.bind (run row27759Orientation.signs 14 0x53a9a9b8ba93b3a9a9b8a953ba71b197a984a154b193a4534391a451)) = box27759_8_gram32_run0 := by decide +kernel

private theorem box27759_8_gram32_run : box27759_8_gram30_right.bind (run row27759Orientation.signs 14 0x53a9a9b8ba93b3a9a9b8a953ba71b197a984a154b193a4534391a451) = box27759_8_gram32_run0 :=
  box27759_8_gram32_run0_eq

def box27759_8_gram32 : Tree 12 := .close 14 0x53a9a9b8ba93b3a9a9b8a953ba71b197a984a154b193a4534391a451
private theorem box27759_8_gram32_checked : box27759_8_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box27759_8_gram32_run (by decide +kernel)

def box27759_8_gram30 : Tree 12 := .split 10 0xa798a193a9b8b397a987ba7397b873b8b3987398 1 9 (170618715028130) box27759_8_gram31 box27759_8_gram32
private theorem box27759_8_gram30_checked : box27759_8_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram30_run box27759_8_gram30_left_eq box27759_8_gram30_right_eq box27759_8_gram31_checked box27759_8_gram32_checked

def box27759_8_gram26 : Tree 12 := .split 0 0x0 8 9 (161973164625161) box27759_8_gram27 box27759_8_gram30
private theorem box27759_8_gram26_checked : box27759_8_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram26_run box27759_8_gram26_left_eq box27759_8_gram26_right_eq box27759_8_gram27_checked box27759_8_gram30_checked

def box27759_8_gram20 : Tree 12 := .split 2 0x91848490 1 9 (134124623755353) box27759_8_gram21 box27759_8_gram26
private theorem box27759_8_gram20_checked : box27759_8_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_8_gram20_run box27759_8_gram20_left_eq box27759_8_gram20_right_eq box27759_8_gram21_checked box27759_8_gram26_checked

def box27759_8_gram0 : Tree 12 := .split 5 0xb384ba82a78182714390 8 9 (116833522949415) box27759_8_gram1 box27759_8_gram20
private theorem box27759_8_gram0_checked : box27759_8_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_8_start = true :=
  Tree.checkToFrom_split_eq box27759_8_gram0_run box27759_8_gram0_left_eq box27759_8_gram0_right_eq box27759_8_gram1_checked box27759_8_gram20_checked

def box27759_8 : CoherenceTree 12 := .box box27759_8_gram0

theorem box27759_8_checked : box27759_8.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27759_8_gram0)
    box27759_8_start_eq box27759_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
