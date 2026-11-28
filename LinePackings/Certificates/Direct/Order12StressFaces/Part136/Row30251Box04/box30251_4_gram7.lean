module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.Bounds

/-! # Gram checks for row 30251 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30251_4_gram7_run : box30251_4_gram1_right.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram1_right :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram1_right

private def box30251_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram1_right 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box30251_4_gram7_left : Option (Grid 12) := box30251_4_gram7_leftRows.map Grid.ofRows
private theorem box30251_4_gram7_left_eq : splitChild? row30251Orientation.signs box30251_4_gram1_right 0 0 3 10 (-111770001300544) false = box30251_4_gram7_left := by decide +kernel

private def box30251_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram1_right 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box30251_4_gram7_right : Option (Grid 12) := box30251_4_gram7_rightRows.map Grid.ofRows
private theorem box30251_4_gram7_right_eq : splitChild? row30251Orientation.signs box30251_4_gram1_right 0 0 3 10 (-111770001300544) true = box30251_4_gram7_right := by decide +kernel

private theorem box30251_4_gram8_run : box30251_4_gram7_left.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram7_left :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram7_left

private def box30251_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram7_left 0 0 3 5 (-64837470614227) false).map Grid.toRows)
private def box30251_4_gram8_left : Option (Grid 12) := box30251_4_gram8_leftRows.map Grid.ofRows
private theorem box30251_4_gram8_left_eq : splitChild? row30251Orientation.signs box30251_4_gram7_left 0 0 3 5 (-64837470614227) false = box30251_4_gram8_left := by decide +kernel

private def box30251_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram7_left 0 0 3 5 (-64837470614227) true).map Grid.toRows)
private def box30251_4_gram8_right : Option (Grid 12) := box30251_4_gram8_rightRows.map Grid.ofRows
private theorem box30251_4_gram8_right_eq : splitChild? row30251Orientation.signs box30251_4_gram7_left 0 0 3 5 (-64837470614227) true = box30251_4_gram8_right := by decide +kernel

private theorem box30251_4_gram9_run : box30251_4_gram8_left.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram8_left :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram8_left

private def box30251_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram8_left 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box30251_4_gram9_left : Option (Grid 12) := box30251_4_gram9_leftRows.map Grid.ofRows
private theorem box30251_4_gram9_left_eq : splitChild? row30251Orientation.signs box30251_4_gram8_left 0 0 0 5 (64837470614226) false = box30251_4_gram9_left := by decide +kernel

private def box30251_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram8_left 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box30251_4_gram9_right : Option (Grid 12) := box30251_4_gram9_rightRows.map Grid.ofRows
private theorem box30251_4_gram9_right_eq : splitChild? row30251Orientation.signs box30251_4_gram8_left 0 0 0 5 (64837470614226) true = box30251_4_gram9_right := by decide +kernel

private def box30251_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram9_left.bind (run row30251Orientation.signs 12 0x502121505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_4_gram10_run0 : Option (Grid 12) := box30251_4_gram10_run0Rows.map Grid.ofRows
private theorem box30251_4_gram10_run0_eq : (box30251_4_gram9_left.bind (run row30251Orientation.signs 12 0x502121505021215050212150502121505021215050212150)) = box30251_4_gram10_run0 := by decide +kernel

private theorem box30251_4_gram10_run : box30251_4_gram9_left.bind (run row30251Orientation.signs 12 0x502121505021215050212150502121505021215050212150) = box30251_4_gram10_run0 :=
  box30251_4_gram10_run0_eq

private def box30251_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram10_run0 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box30251_4_gram10_left : Option (Grid 12) := box30251_4_gram10_leftRows.map Grid.ofRows
private theorem box30251_4_gram10_left_eq : splitChild? row30251Orientation.signs box30251_4_gram10_run0 0 0 3 10 (-158702531986861) false = box30251_4_gram10_left := by decide +kernel

private def box30251_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram10_run0 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box30251_4_gram10_right : Option (Grid 12) := box30251_4_gram10_rightRows.map Grid.ofRows
private theorem box30251_4_gram10_right_eq : splitChild? row30251Orientation.signs box30251_4_gram10_run0 0 0 3 10 (-158702531986861) true = box30251_4_gram10_right := by decide +kernel

private def box30251_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram10_left.bind (run row30251Orientation.signs 12 0x7130a67380733180765087a375a3a853a052603280213250))).map Grid.toRows)
private def box30251_4_gram11_run0 : Option (Grid 12) := box30251_4_gram11_run0Rows.map Grid.ofRows
private theorem box30251_4_gram11_run0_eq : (box30251_4_gram10_left.bind (run row30251Orientation.signs 12 0x7130a67380733180765087a375a3a853a052603280213250)) = box30251_4_gram11_run0 := by decide +kernel

private theorem box30251_4_gram11_run : box30251_4_gram10_left.bind (run row30251Orientation.signs 12 0x7130a67380733180765087a375a3a853a052603280213250) = box30251_4_gram11_run0 :=
  box30251_4_gram11_run0_eq

private def box30251_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram11_run0 0 0 3 5 (-88303735957386) false).map Grid.toRows)
private def box30251_4_gram11_left : Option (Grid 12) := box30251_4_gram11_leftRows.map Grid.ofRows
private theorem box30251_4_gram11_left_eq : splitChild? row30251Orientation.signs box30251_4_gram11_run0 0 0 3 5 (-88303735957386) false = box30251_4_gram11_left := by decide +kernel

private def box30251_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram11_run0 0 0 3 5 (-88303735957386) true).map Grid.toRows)
private def box30251_4_gram11_right : Option (Grid 12) := box30251_4_gram11_rightRows.map Grid.ofRows
private theorem box30251_4_gram11_right_eq : splitChild? row30251Orientation.signs box30251_4_gram11_run0 0 0 3 5 (-88303735957386) true = box30251_4_gram11_right := by decide +kernel

private def box30251_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram11_left.bind (run row30251Orientation.signs 12 0x75a0753053a7a37575a3a083a8538053a062603232507530))).map Grid.toRows)
private def box30251_4_gram12_run0 : Option (Grid 12) := box30251_4_gram12_run0Rows.map Grid.ofRows
private theorem box30251_4_gram12_run0_eq : (box30251_4_gram11_left.bind (run row30251Orientation.signs 12 0x75a0753053a7a37575a3a083a8538053a062603232507530)) = box30251_4_gram12_run0 := by decide +kernel

private theorem box30251_4_gram12_run : box30251_4_gram11_left.bind (run row30251Orientation.signs 12 0x75a0753053a7a37575a3a083a8538053a062603232507530) = box30251_4_gram12_run0 :=
  box30251_4_gram12_run0_eq

def box30251_4_gram12 : Tree 12 := .close 12 0x75a0753053a7a37575a3a083a8538053a062603232507530
private theorem box30251_4_gram12_checked : box30251_4_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram12_run (by decide +kernel)

private def box30251_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram11_right.bind (run row30251Orientation.signs 16 0x206360a23210a673a053768131808130612071a575a3a083a853875380536053))).map Grid.toRows)
private def box30251_4_gram13_run0 : Option (Grid 12) := box30251_4_gram13_run0Rows.map Grid.ofRows
private theorem box30251_4_gram13_run0_eq : (box30251_4_gram11_right.bind (run row30251Orientation.signs 16 0x206360a23210a673a053768131808130612071a575a3a083a853875380536053)) = box30251_4_gram13_run0 := by decide +kernel

private theorem box30251_4_gram13_run : box30251_4_gram11_right.bind (run row30251Orientation.signs 16 0x206360a23210a673a053768131808130612071a575a3a083a853875380536053) = box30251_4_gram13_run0 :=
  box30251_4_gram13_run0_eq

def box30251_4_gram13 : Tree 12 := .close 16 0x206360a23210a673a053768131808130612071a575a3a083a853875380536053
private theorem box30251_4_gram13_checked : box30251_4_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram13_run (by decide +kernel)

def box30251_4_gram11 : Tree 12 := .split 12 0x7130a67380733180765087a375a3a853a052603280213250 3 5 (-88303735957386) box30251_4_gram12 box30251_4_gram13
private theorem box30251_4_gram11_checked : box30251_4_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram11_run box30251_4_gram11_left_eq box30251_4_gram11_right_eq box30251_4_gram12_checked box30251_4_gram13_checked

private def box30251_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram10_right.bind (run row30251Orientation.signs 32 0xa073a0537053a062603275a053a0a3503210a083a67380738753a0626032502175a03180a870765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a062502175a076502150a083a6738073875360327650325075a3a853a0526032502132502150))).map Grid.toRows)
private def box30251_4_gram14_run0 : Option (Grid 12) := box30251_4_gram14_run0Rows.map Grid.ofRows
private theorem box30251_4_gram14_run0_eq : (box30251_4_gram10_right.bind (run row30251Orientation.signs 32 0xa073a0537053a062603275a053a0a3503210a083a67380738753a0626032502175a03180a870765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a062502175a076502150a083a6738073875360327650325075a3a853a0526032502132502150)) = box30251_4_gram14_run0 := by decide +kernel

private def box30251_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram14_run0.bind (run row30251Orientation.signs 25 0xa073a0537053a062603275a053a0a3503210a083a67380738753a0626032502175a03180a870765032502150a083a6738073))).map Grid.toRows)
private def box30251_4_gram14_run32 : Option (Grid 12) := box30251_4_gram14_run32Rows.map Grid.ofRows
private theorem box30251_4_gram14_run32_eq : (box30251_4_gram14_run0.bind (run row30251Orientation.signs 25 0xa073a0537053a062603275a053a0a3503210a083a67380738753a0626032502175a03180a870765032502150a083a6738073)) = box30251_4_gram14_run32 := by decide +kernel

private theorem box30251_4_gram14_run : box30251_4_gram10_right.bind (run row30251Orientation.signs 57 0xa073a0537053a062603275a053a0a3503210a083a67380738753a0626032502175a03180a870765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a062502175a076502150a083a6738073875360327650325075a3a853a0526032502132502150) = box30251_4_gram14_run32 :=
  run_from_eq row30251Orientation.signs 32 25 0xa073a0537053a062603275a053a0a3503210a083a67380738753a0626032502175a03180a870765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a062502175a076502150a083a6738073875360327650325075a3a853a0526032502132502150 box30251_4_gram14_run0_eq (box30251_4_gram14_run32_eq)

def box30251_4_gram14 : Tree 12 := .close 57 0xa073a0537053a062603275a053a0a3503210a083a67380738753a0626032502175a03180a870765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a062502175a076502150a083a6738073875360327650325075a3a853a0526032502132502150
private theorem box30251_4_gram14_checked : box30251_4_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram14_run (by decide +kernel)

def box30251_4_gram10 : Tree 12 := .split 12 0x502121505021215050212150502121505021215050212150 3 10 (-158702531986861) box30251_4_gram11 box30251_4_gram14
private theorem box30251_4_gram10_checked : box30251_4_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram10_run box30251_4_gram10_left_eq box30251_4_gram10_right_eq box30251_4_gram11_checked box30251_4_gram14_checked

private def box30251_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram9_right.bind (run row30251Orientation.signs 2 0x80536053))).map Grid.toRows)
private def box30251_4_gram15_run0 : Option (Grid 12) := box30251_4_gram15_run0Rows.map Grid.ofRows
private theorem box30251_4_gram15_run0_eq : (box30251_4_gram9_right.bind (run row30251Orientation.signs 2 0x80536053)) = box30251_4_gram15_run0 := by decide +kernel

private theorem box30251_4_gram15_run : box30251_4_gram9_right.bind (run row30251Orientation.signs 2 0x80536053) = box30251_4_gram15_run0 :=
  box30251_4_gram15_run0_eq

private def box30251_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram15_run0 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box30251_4_gram15_left : Option (Grid 12) := box30251_4_gram15_leftRows.map Grid.ofRows
private theorem box30251_4_gram15_left_eq : splitChild? row30251Orientation.signs box30251_4_gram15_run0 0 0 3 10 (-158702531986861) false = box30251_4_gram15_left := by decide +kernel

private def box30251_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram15_run0 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box30251_4_gram15_right : Option (Grid 12) := box30251_4_gram15_rightRows.map Grid.ofRows
private theorem box30251_4_gram15_right_eq : splitChild? row30251Orientation.signs box30251_4_gram15_run0 0 0 3 10 (-158702531986861) true = box30251_4_gram15_right := by decide +kernel

private def box30251_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram15_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853))).map Grid.toRows)
private def box30251_4_gram16_run0 : Option (Grid 12) := box30251_4_gram16_run0Rows.map Grid.ofRows
private theorem box30251_4_gram16_run0_eq : (box30251_4_gram15_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853)) = box30251_4_gram16_run0 := by decide +kernel

private theorem box30251_4_gram16_run : box30251_4_gram15_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853) = box30251_4_gram16_run0 :=
  box30251_4_gram16_run0_eq

private def box30251_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram16_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box30251_4_gram16_left : Option (Grid 12) := box30251_4_gram16_leftRows.map Grid.ofRows
private theorem box30251_4_gram16_left_eq : splitChild? row30251Orientation.signs box30251_4_gram16_run0 0 0 0 5 (88303735957384) false = box30251_4_gram16_left := by decide +kernel

private def box30251_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram16_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box30251_4_gram16_right : Option (Grid 12) := box30251_4_gram16_rightRows.map Grid.ofRows
private theorem box30251_4_gram16_right_eq : splitChild? row30251Orientation.signs box30251_4_gram16_run0 0 0 0 5 (88303735957384) true = box30251_4_gram16_right := by decide +kernel

private theorem box30251_4_gram17_run : box30251_4_gram16_left.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram16_left :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram16_left

private def box30251_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram16_left 0 0 3 5 (-88303735957386) false).map Grid.toRows)
private def box30251_4_gram17_left : Option (Grid 12) := box30251_4_gram17_leftRows.map Grid.ofRows
private theorem box30251_4_gram17_left_eq : splitChild? row30251Orientation.signs box30251_4_gram16_left 0 0 3 5 (-88303735957386) false = box30251_4_gram17_left := by decide +kernel

private def box30251_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram16_left 0 0 3 5 (-88303735957386) true).map Grid.toRows)
private def box30251_4_gram17_right : Option (Grid 12) := box30251_4_gram17_rightRows.map Grid.ofRows
private theorem box30251_4_gram17_right_eq : splitChild? row30251Orientation.signs box30251_4_gram16_left 0 0 3 5 (-88303735957386) true = box30251_4_gram17_right := by decide +kernel

private def box30251_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram17_left.bind (run row30251Orientation.signs 6 0xa753753053a7a37575a37530))).map Grid.toRows)
private def box30251_4_gram18_run0 : Option (Grid 12) := box30251_4_gram18_run0Rows.map Grid.ofRows
private theorem box30251_4_gram18_run0_eq : (box30251_4_gram17_left.bind (run row30251Orientation.signs 6 0xa753753053a7a37575a37530)) = box30251_4_gram18_run0 := by decide +kernel

private theorem box30251_4_gram18_run : box30251_4_gram17_left.bind (run row30251Orientation.signs 6 0xa753753053a7a37575a37530) = box30251_4_gram18_run0 :=
  box30251_4_gram18_run0_eq

def box30251_4_gram18 : Tree 12 := .close 6 0xa753753053a7a37575a37530
private theorem box30251_4_gram18_checked : box30251_4_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram18_run (by decide +kernel)

private def box30251_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram17_right.bind (run row30251Orientation.signs 32 0x6053605265a0a086a6736053a06260527681a620a083a673657380536053a062615260527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053))).map Grid.toRows)
private def box30251_4_gram19_run0 : Option (Grid 12) := box30251_4_gram19_run0Rows.map Grid.ofRows
private theorem box30251_4_gram19_run0_eq : (box30251_4_gram17_right.bind (run row30251Orientation.signs 32 0x6053605265a0a086a6736053a06260527681a620a083a673657380536053a062615260527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053)) = box30251_4_gram19_run0 := by decide +kernel

private def box30251_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram19_run0.bind (run row30251Orientation.signs 4 0x6053605265a0a086))).map Grid.toRows)
private def box30251_4_gram19_run32 : Option (Grid 12) := box30251_4_gram19_run32Rows.map Grid.ofRows
private theorem box30251_4_gram19_run32_eq : (box30251_4_gram19_run0.bind (run row30251Orientation.signs 4 0x6053605265a0a086)) = box30251_4_gram19_run32 := by decide +kernel

private theorem box30251_4_gram19_run : box30251_4_gram17_right.bind (run row30251Orientation.signs 36 0x6053605265a0a086a6736053a06260527681a620a083a673657380536053a062615260527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053) = box30251_4_gram19_run32 :=
  run_from_eq row30251Orientation.signs 32 4 0x6053605265a0a086a6736053a06260527681a620a083a673657380536053a062615260527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053 box30251_4_gram19_run0_eq (box30251_4_gram19_run32_eq)

def box30251_4_gram19 : Tree 12 := .close 36 0x6053605265a0a086a6736053a06260527681a620a083a673657380536053a062615260527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053
private theorem box30251_4_gram19_checked : box30251_4_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram19_run (by decide +kernel)

def box30251_4_gram17 : Tree 12 := .split 0 0x0 3 5 (-88303735957386) box30251_4_gram18 box30251_4_gram19
private theorem box30251_4_gram17_checked : box30251_4_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram17_run box30251_4_gram17_left_eq box30251_4_gram17_right_eq box30251_4_gram18_checked box30251_4_gram19_checked

private def box30251_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram16_right.bind (run row30251Orientation.signs 6 0x753053a775a3753053a77530))).map Grid.toRows)
private def box30251_4_gram20_run0 : Option (Grid 12) := box30251_4_gram20_run0Rows.map Grid.ofRows
private theorem box30251_4_gram20_run0_eq : (box30251_4_gram16_right.bind (run row30251Orientation.signs 6 0x753053a775a3753053a77530)) = box30251_4_gram20_run0 := by decide +kernel

private theorem box30251_4_gram20_run : box30251_4_gram16_right.bind (run row30251Orientation.signs 6 0x753053a775a3753053a77530) = box30251_4_gram20_run0 :=
  box30251_4_gram20_run0_eq

def box30251_4_gram20 : Tree 12 := .close 6 0x753053a775a3753053a77530
private theorem box30251_4_gram20_checked : box30251_4_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram20_run (by decide +kernel)

def box30251_4_gram16 : Tree 12 := .split 6 0x71303180807387a375a3a853 0 5 (88303735957384) box30251_4_gram17 box30251_4_gram20
private theorem box30251_4_gram16_checked : box30251_4_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram16_run box30251_4_gram16_left_eq box30251_4_gram16_right_eq box30251_4_gram17_checked box30251_4_gram20_checked

private def box30251_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram15_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853))).map Grid.toRows)
private def box30251_4_gram21_run0 : Option (Grid 12) := box30251_4_gram21_run0Rows.map Grid.ofRows
private theorem box30251_4_gram21_run0_eq : (box30251_4_gram15_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853)) = box30251_4_gram21_run0 := by decide +kernel

private theorem box30251_4_gram21_run : box30251_4_gram15_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853) = box30251_4_gram21_run0 :=
  box30251_4_gram21_run0_eq

private def box30251_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram21_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box30251_4_gram21_left : Option (Grid 12) := box30251_4_gram21_leftRows.map Grid.ofRows
private theorem box30251_4_gram21_left_eq : splitChild? row30251Orientation.signs box30251_4_gram21_run0 0 0 0 5 (88303735957384) false = box30251_4_gram21_left := by decide +kernel

private def box30251_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram21_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box30251_4_gram21_right : Option (Grid 12) := box30251_4_gram21_rightRows.map Grid.ofRows
private theorem box30251_4_gram21_right_eq : splitChild? row30251Orientation.signs box30251_4_gram21_run0 0 0 0 5 (88303735957384) true = box30251_4_gram21_right := by decide +kernel

private def box30251_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram21_left.bind (run row30251Orientation.signs 4 0xa673a05276502150))).map Grid.toRows)
private def box30251_4_gram22_run0 : Option (Grid 12) := box30251_4_gram22_run0Rows.map Grid.ofRows
private theorem box30251_4_gram22_run0_eq : (box30251_4_gram21_left.bind (run row30251Orientation.signs 4 0xa673a05276502150)) = box30251_4_gram22_run0 := by decide +kernel

private theorem box30251_4_gram22_run : box30251_4_gram21_left.bind (run row30251Orientation.signs 4 0xa673a05276502150) = box30251_4_gram22_run0 :=
  box30251_4_gram22_run0_eq

private def box30251_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram22_run0 0 0 3 5 (-88303735957386) false).map Grid.toRows)
private def box30251_4_gram22_left : Option (Grid 12) := box30251_4_gram22_leftRows.map Grid.ofRows
private theorem box30251_4_gram22_left_eq : splitChild? row30251Orientation.signs box30251_4_gram22_run0 0 0 3 5 (-88303735957386) false = box30251_4_gram22_left := by decide +kernel

private def box30251_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram22_run0 0 0 3 5 (-88303735957386) true).map Grid.toRows)
private def box30251_4_gram22_right : Option (Grid 12) := box30251_4_gram22_rightRows.map Grid.ofRows
private theorem box30251_4_gram22_right_eq : splitChild? row30251Orientation.signs box30251_4_gram22_run0 0 0 3 5 (-88303735957386) true = box30251_4_gram22_right := by decide +kernel

private def box30251_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram22_left.bind (run row30251Orientation.signs 11 0xa08380738753a06275a0a683a0838073a85387536053))).map Grid.toRows)
private def box30251_4_gram23_run0 : Option (Grid 12) := box30251_4_gram23_run0Rows.map Grid.ofRows
private theorem box30251_4_gram23_run0_eq : (box30251_4_gram22_left.bind (run row30251Orientation.signs 11 0xa08380738753a06275a0a683a0838073a85387536053)) = box30251_4_gram23_run0 := by decide +kernel

private theorem box30251_4_gram23_run : box30251_4_gram22_left.bind (run row30251Orientation.signs 11 0xa08380738753a06275a0a683a0838073a85387536053) = box30251_4_gram23_run0 :=
  box30251_4_gram23_run0_eq

def box30251_4_gram23 : Tree 12 := .close 11 0xa08380738753a06275a0a683a0838073a85387536053
private theorem box30251_4_gram23_checked : box30251_4_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram23_run (by decide +kernel)

private def box30251_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram22_right.bind (run row30251Orientation.signs 21 0x3062605232a0321031a5a083657380738753a0627681a051a120612071a575a3a0838073a85387536053))).map Grid.toRows)
private def box30251_4_gram24_run0 : Option (Grid 12) := box30251_4_gram24_run0Rows.map Grid.ofRows
private theorem box30251_4_gram24_run0_eq : (box30251_4_gram22_right.bind (run row30251Orientation.signs 21 0x3062605232a0321031a5a083657380738753a0627681a051a120612071a575a3a0838073a85387536053)) = box30251_4_gram24_run0 := by decide +kernel

private theorem box30251_4_gram24_run : box30251_4_gram22_right.bind (run row30251Orientation.signs 21 0x3062605232a0321031a5a083657380738753a0627681a051a120612071a575a3a0838073a85387536053) = box30251_4_gram24_run0 :=
  box30251_4_gram24_run0_eq

def box30251_4_gram24 : Tree 12 := .close 21 0x3062605232a0321031a5a083657380738753a0627681a051a120612071a575a3a0838073a85387536053
private theorem box30251_4_gram24_checked : box30251_4_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram24_run (by decide +kernel)

def box30251_4_gram22 : Tree 12 := .split 4 0xa673a05276502150 3 5 (-88303735957386) box30251_4_gram23 box30251_4_gram24
private theorem box30251_4_gram22_checked : box30251_4_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram22_run box30251_4_gram22_left_eq box30251_4_gram22_right_eq box30251_4_gram23_checked box30251_4_gram24_checked

private def box30251_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram21_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530))).map Grid.toRows)
private def box30251_4_gram25_run0 : Option (Grid 12) := box30251_4_gram25_run0Rows.map Grid.ofRows
private theorem box30251_4_gram25_run0_eq : (box30251_4_gram21_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530)) = box30251_4_gram25_run0 := by decide +kernel

private theorem box30251_4_gram25_run : box30251_4_gram21_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530) = box30251_4_gram25_run0 :=
  box30251_4_gram25_run0_eq

def box30251_4_gram25 : Tree 12 := .close 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530
private theorem box30251_4_gram25_checked : box30251_4_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram25_run (by decide +kernel)

def box30251_4_gram21 : Tree 12 := .split 9 0xa673713031807683a0838073875375a3a853 0 5 (88303735957384) box30251_4_gram22 box30251_4_gram25
private theorem box30251_4_gram21_checked : box30251_4_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram21_run box30251_4_gram21_left_eq box30251_4_gram21_right_eq box30251_4_gram22_checked box30251_4_gram25_checked

def box30251_4_gram15 : Tree 12 := .split 2 0x80536053 3 10 (-158702531986861) box30251_4_gram16 box30251_4_gram21
private theorem box30251_4_gram15_checked : box30251_4_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram15_run box30251_4_gram15_left_eq box30251_4_gram15_right_eq box30251_4_gram16_checked box30251_4_gram21_checked

def box30251_4_gram9 : Tree 12 := .split 0 0x0 0 5 (64837470614226) box30251_4_gram10 box30251_4_gram15
private theorem box30251_4_gram9_checked : box30251_4_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram9_run box30251_4_gram9_left_eq box30251_4_gram9_right_eq box30251_4_gram10_checked box30251_4_gram15_checked

private theorem box30251_4_gram26_run : box30251_4_gram8_right.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram8_right :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram8_right

private def box30251_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram8_right 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box30251_4_gram26_left : Option (Grid 12) := box30251_4_gram26_leftRows.map Grid.ofRows
private theorem box30251_4_gram26_left_eq : splitChild? row30251Orientation.signs box30251_4_gram8_right 0 0 0 5 (64837470614226) false = box30251_4_gram26_left := by decide +kernel

private def box30251_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram8_right 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box30251_4_gram26_right : Option (Grid 12) := box30251_4_gram26_rightRows.map Grid.ofRows
private theorem box30251_4_gram26_right_eq : splitChild? row30251Orientation.signs box30251_4_gram8_right 0 0 0 5 (64837470614226) true = box30251_4_gram26_right := by decide +kernel

private def box30251_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram26_left.bind (run row30251Orientation.signs 18 0x502131802150802150212150502121505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_4_gram27_run0 : Option (Grid 12) := box30251_4_gram27_run0Rows.map Grid.ofRows
private theorem box30251_4_gram27_run0_eq : (box30251_4_gram26_left.bind (run row30251Orientation.signs 18 0x502131802150802150212150502121505021215050212150502121505021215050212150)) = box30251_4_gram27_run0 := by decide +kernel

private theorem box30251_4_gram27_run : box30251_4_gram26_left.bind (run row30251Orientation.signs 18 0x502131802150802150212150502121505021215050212150502121505021215050212150) = box30251_4_gram27_run0 :=
  box30251_4_gram27_run0_eq

private def box30251_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram27_run0 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box30251_4_gram27_left : Option (Grid 12) := box30251_4_gram27_leftRows.map Grid.ofRows
private theorem box30251_4_gram27_left_eq : splitChild? row30251Orientation.signs box30251_4_gram27_run0 0 0 3 10 (-158702531986861) false = box30251_4_gram27_left := by decide +kernel

private def box30251_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram27_run0 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box30251_4_gram27_right : Option (Grid 12) := box30251_4_gram27_rightRows.map Grid.ofRows
private theorem box30251_4_gram27_right_eq : splitChild? row30251Orientation.signs box30251_4_gram27_run0 0 0 3 10 (-158702531986861) true = box30251_4_gram27_right := by decide +kernel

private def box30251_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram27_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853))).map Grid.toRows)
private def box30251_4_gram28_run0 : Option (Grid 12) := box30251_4_gram28_run0Rows.map Grid.ofRows
private theorem box30251_4_gram28_run0_eq : (box30251_4_gram27_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853)) = box30251_4_gram28_run0 := by decide +kernel

private theorem box30251_4_gram28_run : box30251_4_gram27_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853) = box30251_4_gram28_run0 :=
  box30251_4_gram28_run0_eq

def box30251_4_gram28 : Tree 12 := .close 8 0x53203210325131503180807387a3a853
private theorem box30251_4_gram28_checked : box30251_4_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram28_run (by decide +kernel)

private def box30251_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram27_right.bind (run row30251Orientation.signs 29 0xa0838063a853a053a0626052603232518031315031203210a6736573318032607650605280215021826565737650215075a36032502121503210))).map Grid.toRows)
private def box30251_4_gram29_run0 : Option (Grid 12) := box30251_4_gram29_run0Rows.map Grid.ofRows
private theorem box30251_4_gram29_run0_eq : (box30251_4_gram27_right.bind (run row30251Orientation.signs 29 0xa0838063a853a053a0626052603232518031315031203210a6736573318032607650605280215021826565737650215075a36032502121503210)) = box30251_4_gram29_run0 := by decide +kernel

private theorem box30251_4_gram29_run : box30251_4_gram27_right.bind (run row30251Orientation.signs 29 0xa0838063a853a053a0626052603232518031315031203210a6736573318032607650605280215021826565737650215075a36032502121503210) = box30251_4_gram29_run0 :=
  box30251_4_gram29_run0_eq

def box30251_4_gram29 : Tree 12 := .close 29 0xa0838063a853a053a0626052603232518031315031203210a6736573318032607650605280215021826565737650215075a36032502121503210
private theorem box30251_4_gram29_checked : box30251_4_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram29_run (by decide +kernel)

def box30251_4_gram27 : Tree 12 := .split 18 0x502131802150802150212150502121505021215050212150502121505021215050212150 3 10 (-158702531986861) box30251_4_gram28 box30251_4_gram29
private theorem box30251_4_gram27_checked : box30251_4_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram27_run box30251_4_gram27_left_eq box30251_4_gram27_right_eq box30251_4_gram28_checked box30251_4_gram29_checked

private def box30251_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram26_right.bind (run row30251Orientation.signs 2 0x31808053))).map Grid.toRows)
private def box30251_4_gram30_run0 : Option (Grid 12) := box30251_4_gram30_run0Rows.map Grid.ofRows
private theorem box30251_4_gram30_run0_eq : (box30251_4_gram26_right.bind (run row30251Orientation.signs 2 0x31808053)) = box30251_4_gram30_run0 := by decide +kernel

private theorem box30251_4_gram30_run : box30251_4_gram26_right.bind (run row30251Orientation.signs 2 0x31808053) = box30251_4_gram30_run0 :=
  box30251_4_gram30_run0_eq

private def box30251_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram30_run0 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box30251_4_gram30_left : Option (Grid 12) := box30251_4_gram30_leftRows.map Grid.ofRows
private theorem box30251_4_gram30_left_eq : splitChild? row30251Orientation.signs box30251_4_gram30_run0 0 0 3 10 (-158702531986861) false = box30251_4_gram30_left := by decide +kernel

private def box30251_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram30_run0 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box30251_4_gram30_right : Option (Grid 12) := box30251_4_gram30_rightRows.map Grid.ofRows
private theorem box30251_4_gram30_right_eq : splitChild? row30251Orientation.signs box30251_4_gram30_run0 0 0 3 10 (-158702531986861) true = box30251_4_gram30_right := by decide +kernel

private def box30251_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram30_left.bind (run row30251Orientation.signs 11 0x713087538053318053a7768375837183807387a3a853))).map Grid.toRows)
private def box30251_4_gram31_run0 : Option (Grid 12) := box30251_4_gram31_run0Rows.map Grid.ofRows
private theorem box30251_4_gram31_run0_eq : (box30251_4_gram30_left.bind (run row30251Orientation.signs 11 0x713087538053318053a7768375837183807387a3a853)) = box30251_4_gram31_run0 := by decide +kernel

private theorem box30251_4_gram31_run : box30251_4_gram30_left.bind (run row30251Orientation.signs 11 0x713087538053318053a7768375837183807387a3a853) = box30251_4_gram31_run0 :=
  box30251_4_gram31_run0_eq

private def box30251_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram31_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box30251_4_gram31_left : Option (Grid 12) := box30251_4_gram31_leftRows.map Grid.ofRows
private theorem box30251_4_gram31_left_eq : splitChild? row30251Orientation.signs box30251_4_gram31_run0 0 0 0 5 (88303735957384) false = box30251_4_gram31_left := by decide +kernel

private def box30251_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram31_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box30251_4_gram31_right : Option (Grid 12) := box30251_4_gram31_rightRows.map Grid.ofRows
private theorem box30251_4_gram31_right_eq : splitChild? row30251Orientation.signs box30251_4_gram31_run0 0 0 0 5 (88303735957384) true = box30251_4_gram31_right := by decide +kernel

private def box30251_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram31_left.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_4_gram32_run0 : Option (Grid 12) := box30251_4_gram32_run0Rows.map Grid.ofRows
private theorem box30251_4_gram32_run0_eq : (box30251_4_gram31_left.bind (run row30251Orientation.signs 1 0x2150)) = box30251_4_gram32_run0 := by decide +kernel

private theorem box30251_4_gram32_run : box30251_4_gram31_left.bind (run row30251Orientation.signs 1 0x2150) = box30251_4_gram32_run0 :=
  box30251_4_gram32_run0_eq

private def box30251_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram32_run0 0 0 3 10 (-182168797330019) false).map Grid.toRows)
private def box30251_4_gram32_left : Option (Grid 12) := box30251_4_gram32_leftRows.map Grid.ofRows
private theorem box30251_4_gram32_left_eq : splitChild? row30251Orientation.signs box30251_4_gram32_run0 0 0 3 10 (-182168797330019) false = box30251_4_gram32_left := by decide +kernel

private def box30251_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram32_run0 0 0 3 10 (-182168797330019) true).map Grid.toRows)
private def box30251_4_gram32_right : Option (Grid 12) := box30251_4_gram32_rightRows.map Grid.ofRows
private theorem box30251_4_gram32_right_eq : splitChild? row30251Orientation.signs box30251_4_gram32_run0 0 0 3 10 (-182168797330019) true = box30251_4_gram32_right := by decide +kernel

private def box30251_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram32_left.bind (run row30251Orientation.signs 32 0x612060a8618780a67186618571a4a18487a3a6736573a8538753805360a2a06261527681a62074a853a76087a37575a37183a083a67365738073a853875380537681612084a975a853a76087a98587a3a073a853))).map Grid.toRows)
private def box30251_4_gram33_run0 : Option (Grid 12) := box30251_4_gram33_run0Rows.map Grid.ofRows
private theorem box30251_4_gram33_run0_eq : (box30251_4_gram32_left.bind (run row30251Orientation.signs 32 0x612060a8618780a67186618571a4a18487a3a6736573a8538753805360a2a06261527681a62074a853a76087a37575a37183a083a67365738073a853875380537681612084a975a853a76087a98587a3a073a853)) = box30251_4_gram33_run0 := by decide +kernel

private def box30251_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram33_run0.bind (run row30251Orientation.signs 10 0x612060a8618780a67186618571a4a18487a3a673))).map Grid.toRows)
private def box30251_4_gram33_run32 : Option (Grid 12) := box30251_4_gram33_run32Rows.map Grid.ofRows
private theorem box30251_4_gram33_run32_eq : (box30251_4_gram33_run0.bind (run row30251Orientation.signs 10 0x612060a8618780a67186618571a4a18487a3a673)) = box30251_4_gram33_run32 := by decide +kernel

private theorem box30251_4_gram33_run : box30251_4_gram32_left.bind (run row30251Orientation.signs 42 0x612060a8618780a67186618571a4a18487a3a6736573a8538753805360a2a06261527681a62074a853a76087a37575a37183a083a67365738073a853875380537681612084a975a853a76087a98587a3a073a853) = box30251_4_gram33_run32 :=
  run_from_eq row30251Orientation.signs 32 10 0x612060a8618780a67186618571a4a18487a3a6736573a8538753805360a2a06261527681a62074a853a76087a37575a37183a083a67365738073a853875380537681612084a975a853a76087a98587a3a073a853 box30251_4_gram33_run0_eq (box30251_4_gram33_run32_eq)

def box30251_4_gram33 : Tree 12 := .close 42 0x612060a8618780a67186618571a4a18487a3a6736573a8538753805360a2a06261527681a62074a853a76087a37575a37183a083a67365738073a853875380537681612084a975a853a76087a98587a3a073a853
private theorem box30251_4_gram33_checked : box30251_4_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram33_run (by decide +kernel)

private def box30251_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram32_right.bind (run row30251Orientation.signs 16 0x206360a260523210a083a6736573807380537681612053a7608771a587a375a3))).map Grid.toRows)
private def box30251_4_gram34_run0 : Option (Grid 12) := box30251_4_gram34_run0Rows.map Grid.ofRows
private theorem box30251_4_gram34_run0_eq : (box30251_4_gram32_right.bind (run row30251Orientation.signs 16 0x206360a260523210a083a6736573807380537681612053a7608771a587a375a3)) = box30251_4_gram34_run0 := by decide +kernel

private theorem box30251_4_gram34_run : box30251_4_gram32_right.bind (run row30251Orientation.signs 16 0x206360a260523210a083a6736573807380537681612053a7608771a587a375a3) = box30251_4_gram34_run0 :=
  box30251_4_gram34_run0_eq

def box30251_4_gram34 : Tree 12 := .close 16 0x206360a260523210a083a6736573807380537681612053a7608771a587a375a3
private theorem box30251_4_gram34_checked : box30251_4_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram34_run (by decide +kernel)

def box30251_4_gram32 : Tree 12 := .split 1 0x2150 3 10 (-182168797330019) box30251_4_gram33 box30251_4_gram34
private theorem box30251_4_gram32_checked : box30251_4_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram32_run box30251_4_gram32_left_eq box30251_4_gram32_right_eq box30251_4_gram33_checked box30251_4_gram34_checked

private def box30251_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram31_right.bind (run row30251Orientation.signs 7 0x7681713061206087318080532150))).map Grid.toRows)
private def box30251_4_gram35_run0 : Option (Grid 12) := box30251_4_gram35_run0Rows.map Grid.ofRows
private theorem box30251_4_gram35_run0_eq : (box30251_4_gram31_right.bind (run row30251Orientation.signs 7 0x7681713061206087318080532150)) = box30251_4_gram35_run0 := by decide +kernel

private theorem box30251_4_gram35_run : box30251_4_gram31_right.bind (run row30251Orientation.signs 7 0x7681713061206087318080532150) = box30251_4_gram35_run0 :=
  box30251_4_gram35_run0_eq

private def box30251_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram35_run0 0 0 3 10 (-182168797330019) false).map Grid.toRows)
private def box30251_4_gram35_left : Option (Grid 12) := box30251_4_gram35_leftRows.map Grid.ofRows
private theorem box30251_4_gram35_left_eq : splitChild? row30251Orientation.signs box30251_4_gram35_run0 0 0 3 10 (-182168797330019) false = box30251_4_gram35_left := by decide +kernel

private def box30251_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram35_run0 0 0 3 10 (-182168797330019) true).map Grid.toRows)
private def box30251_4_gram35_right : Option (Grid 12) := box30251_4_gram35_rightRows.map Grid.ofRows
private theorem box30251_4_gram35_right_eq : splitChild? row30251Orientation.signs box30251_4_gram35_run0 0 0 3 10 (-182168797330019) true = box30251_4_gram35_right := by decide +kernel

private def box30251_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram35_left.bind (run row30251Orientation.signs 20 0xa053a0625062605253a76087a37575a3a0837083a673657380537681612075a853a7608787a3a853))).map Grid.toRows)
private def box30251_4_gram36_run0 : Option (Grid 12) := box30251_4_gram36_run0Rows.map Grid.ofRows
private theorem box30251_4_gram36_run0_eq : (box30251_4_gram35_left.bind (run row30251Orientation.signs 20 0xa053a0625062605253a76087a37575a3a0837083a673657380537681612075a853a7608787a3a853)) = box30251_4_gram36_run0 := by decide +kernel

private theorem box30251_4_gram36_run : box30251_4_gram35_left.bind (run row30251Orientation.signs 20 0xa053a0625062605253a76087a37575a3a0837083a673657380537681612075a853a7608787a3a853) = box30251_4_gram36_run0 :=
  box30251_4_gram36_run0_eq

def box30251_4_gram36 : Tree 12 := .close 20 0xa053a0625062605253a76087a37575a3a0837083a673657380537681612075a853a7608787a3a853
private theorem box30251_4_gram36_checked : box30251_4_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram36_run (by decide +kernel)

private def box30251_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram35_right.bind (run row30251Orientation.signs 11 0x865282a6a67365737681612053a7608771a587a375a3))).map Grid.toRows)
private def box30251_4_gram37_run0 : Option (Grid 12) := box30251_4_gram37_run0Rows.map Grid.ofRows
private theorem box30251_4_gram37_run0_eq : (box30251_4_gram35_right.bind (run row30251Orientation.signs 11 0x865282a6a67365737681612053a7608771a587a375a3)) = box30251_4_gram37_run0 := by decide +kernel

private theorem box30251_4_gram37_run : box30251_4_gram35_right.bind (run row30251Orientation.signs 11 0x865282a6a67365737681612053a7608771a587a375a3) = box30251_4_gram37_run0 :=
  box30251_4_gram37_run0_eq

def box30251_4_gram37 : Tree 12 := .close 11 0x865282a6a67365737681612053a7608771a587a375a3
private theorem box30251_4_gram37_checked : box30251_4_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram37_run (by decide +kernel)

def box30251_4_gram35 : Tree 12 := .split 7 0x7681713061206087318080532150 3 10 (-182168797330019) box30251_4_gram36 box30251_4_gram37
private theorem box30251_4_gram35_checked : box30251_4_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram35_run box30251_4_gram35_left_eq box30251_4_gram35_right_eq box30251_4_gram36_checked box30251_4_gram37_checked

def box30251_4_gram31 : Tree 12 := .split 11 0x713087538053318053a7768375837183807387a3a853 0 5 (88303735957384) box30251_4_gram32 box30251_4_gram35
private theorem box30251_4_gram31_checked : box30251_4_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram31_run box30251_4_gram31_left_eq box30251_4_gram31_right_eq box30251_4_gram32_checked box30251_4_gram35_checked

private def box30251_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram30_right.bind (run row30251Orientation.signs 2 0x87a375a3))).map Grid.toRows)
private def box30251_4_gram38_run0 : Option (Grid 12) := box30251_4_gram38_run0Rows.map Grid.ofRows
private theorem box30251_4_gram38_run0_eq : (box30251_4_gram30_right.bind (run row30251Orientation.signs 2 0x87a375a3)) = box30251_4_gram38_run0 := by decide +kernel

private theorem box30251_4_gram38_run : box30251_4_gram30_right.bind (run row30251Orientation.signs 2 0x87a375a3) = box30251_4_gram38_run0 :=
  box30251_4_gram38_run0_eq

private def box30251_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram38_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box30251_4_gram38_left : Option (Grid 12) := box30251_4_gram38_leftRows.map Grid.ofRows
private theorem box30251_4_gram38_left_eq : splitChild? row30251Orientation.signs box30251_4_gram38_run0 0 0 0 5 (88303735957384) false = box30251_4_gram38_left := by decide +kernel

private def box30251_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram38_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box30251_4_gram38_right : Option (Grid 12) := box30251_4_gram38_rightRows.map Grid.ofRows
private theorem box30251_4_gram38_right_eq : splitChild? row30251Orientation.signs box30251_4_gram38_run0 0 0 0 5 (88303735957384) true = box30251_4_gram38_right := by decide +kernel

private def box30251_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram38_left.bind (run row30251Orientation.signs 24 0x826560526573765060526573765060526573658276508265605265736582765082656582826565737650603232102150))).map Grid.toRows)
private def box30251_4_gram39_run0 : Option (Grid 12) := box30251_4_gram39_run0Rows.map Grid.ofRows
private theorem box30251_4_gram39_run0_eq : (box30251_4_gram38_left.bind (run row30251Orientation.signs 24 0x826560526573765060526573765060526573658276508265605265736582765082656582826565737650603232102150)) = box30251_4_gram39_run0 := by decide +kernel

private theorem box30251_4_gram39_run : box30251_4_gram38_left.bind (run row30251Orientation.signs 24 0x826560526573765060526573765060526573658276508265605265736582765082656582826565737650603232102150) = box30251_4_gram39_run0 :=
  box30251_4_gram39_run0_eq

private def box30251_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram39_run0 0 0 3 5 (-41371205271069) false).map Grid.toRows)
private def box30251_4_gram39_left : Option (Grid 12) := box30251_4_gram39_leftRows.map Grid.ofRows
private theorem box30251_4_gram39_left_eq : splitChild? row30251Orientation.signs box30251_4_gram39_run0 0 0 3 5 (-41371205271069) false = box30251_4_gram39_left := by decide +kernel

private def box30251_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram39_run0 0 0 3 5 (-41371205271069) true).map Grid.toRows)
private def box30251_4_gram39_right : Option (Grid 12) := box30251_4_gram39_rightRows.map Grid.ofRows
private theorem box30251_4_gram39_right_eq : splitChild? row30251Orientation.signs box30251_4_gram39_run0 0 0 3 5 (-41371205271069) true = box30251_4_gram39_right := by decide +kernel

private def box30251_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram39_left.bind (run row30251Orientation.signs 32 0xa062a6326032a35132603150a12032103165a083a67365738063605360a2658261526052a0517650a120826575a3a083a67365738073a85387538053605365827650))).map Grid.toRows)
private def box30251_4_gram40_run0 : Option (Grid 12) := box30251_4_gram40_run0Rows.map Grid.ofRows
private theorem box30251_4_gram40_run0_eq : (box30251_4_gram39_left.bind (run row30251Orientation.signs 32 0xa062a6326032a35132603150a12032103165a083a67365738063605360a2658261526052a0517650a120826575a3a083a67365738073a85387538053605365827650)) = box30251_4_gram40_run0 := by decide +kernel

private def box30251_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram40_run0.bind (run row30251Orientation.signs 1 0xa062))).map Grid.toRows)
private def box30251_4_gram40_run32 : Option (Grid 12) := box30251_4_gram40_run32Rows.map Grid.ofRows
private theorem box30251_4_gram40_run32_eq : (box30251_4_gram40_run0.bind (run row30251Orientation.signs 1 0xa062)) = box30251_4_gram40_run32 := by decide +kernel

private theorem box30251_4_gram40_run : box30251_4_gram39_left.bind (run row30251Orientation.signs 33 0xa062a6326032a35132603150a12032103165a083a67365738063605360a2658261526052a0517650a120826575a3a083a67365738073a85387538053605365827650) = box30251_4_gram40_run32 :=
  run_from_eq row30251Orientation.signs 32 1 0xa062a6326032a35132603150a12032103165a083a67365738063605360a2658261526052a0517650a120826575a3a083a67365738073a85387538053605365827650 box30251_4_gram40_run0_eq (box30251_4_gram40_run32_eq)

def box30251_4_gram40 : Tree 12 := .close 33 0xa062a6326032a35132603150a12032103165a083a67365738063605360a2658261526052a0517650a120826575a3a083a67365738073a85387538053605365827650
private theorem box30251_4_gram40_checked : box30251_4_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram40_run (by decide +kernel)

private def box30251_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram39_right.bind (run row30251Orientation.signs 4 0x6032325032103185))).map Grid.toRows)
private def box30251_4_gram41_run0 : Option (Grid 12) := box30251_4_gram41_run0Rows.map Grid.ofRows
private theorem box30251_4_gram41_run0_eq : (box30251_4_gram39_right.bind (run row30251Orientation.signs 4 0x6032325032103185)) = box30251_4_gram41_run0 := by decide +kernel

private theorem box30251_4_gram41_run : box30251_4_gram39_right.bind (run row30251Orientation.signs 4 0x6032325032103185) = box30251_4_gram41_run0 :=
  box30251_4_gram41_run0_eq

def box30251_4_gram41 : Tree 12 := .close 4 0x6032325032103185
private theorem box30251_4_gram41_checked : box30251_4_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram41_run (by decide +kernel)

def box30251_4_gram39 : Tree 12 := .split 24 0x826560526573765060526573765060526573658276508265605265736582765082656582826565737650603232102150 3 5 (-41371205271069) box30251_4_gram40 box30251_4_gram41
private theorem box30251_4_gram39_checked : box30251_4_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram39_run box30251_4_gram39_left_eq box30251_4_gram39_right_eq box30251_4_gram40_checked box30251_4_gram41_checked

private def box30251_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram38_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_4_gram42_run0 : Option (Grid 12) := box30251_4_gram42_run0Rows.map Grid.ofRows
private theorem box30251_4_gram42_run0_eq : (box30251_4_gram38_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_4_gram42_run0 := by decide +kernel

private theorem box30251_4_gram42_run : box30251_4_gram38_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_4_gram42_run0 :=
  box30251_4_gram42_run0_eq

private def box30251_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram42_run0 0 0 3 5 (-41371205271069) false).map Grid.toRows)
private def box30251_4_gram42_left : Option (Grid 12) := box30251_4_gram42_leftRows.map Grid.ofRows
private theorem box30251_4_gram42_left_eq : splitChild? row30251Orientation.signs box30251_4_gram42_run0 0 0 3 5 (-41371205271069) false = box30251_4_gram42_left := by decide +kernel

private def box30251_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram42_run0 0 0 3 5 (-41371205271069) true).map Grid.toRows)
private def box30251_4_gram42_right : Option (Grid 12) := box30251_4_gram42_rightRows.map Grid.ofRows
private theorem box30251_4_gram42_right_eq : splitChild? row30251Orientation.signs box30251_4_gram42_run0 0 0 3 5 (-41371205271069) true = box30251_4_gram42_right := by decide +kernel

private def box30251_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram42_left.bind (run row30251Orientation.signs 19 0x6320321031a56052a120a083657380738753a0517650a12075a3a0838073a853875380536053))).map Grid.toRows)
private def box30251_4_gram43_run0 : Option (Grid 12) := box30251_4_gram43_run0Rows.map Grid.ofRows
private theorem box30251_4_gram43_run0_eq : (box30251_4_gram42_left.bind (run row30251Orientation.signs 19 0x6320321031a56052a120a083657380738753a0517650a12075a3a0838073a853875380536053)) = box30251_4_gram43_run0 := by decide +kernel

private theorem box30251_4_gram43_run : box30251_4_gram42_left.bind (run row30251Orientation.signs 19 0x6320321031a56052a120a083657380738753a0517650a12075a3a0838073a853875380536053) = box30251_4_gram43_run0 :=
  box30251_4_gram43_run0_eq

def box30251_4_gram43 : Tree 12 := .close 19 0x6320321031a56052a120a083657380738753a0517650a12075a3a0838073a853875380536053
private theorem box30251_4_gram43_checked : box30251_4_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram43_run (by decide +kernel)

private def box30251_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753))).map Grid.toRows)
private def box30251_4_gram44_run0 : Option (Grid 12) := box30251_4_gram44_run0Rows.map Grid.ofRows
private theorem box30251_4_gram44_run0_eq : (box30251_4_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753)) = box30251_4_gram44_run0 := by decide +kernel

private theorem box30251_4_gram44_run : box30251_4_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753) = box30251_4_gram44_run0 :=
  box30251_4_gram44_run0_eq

def box30251_4_gram44 : Tree 12 := .close 8 0x32707250325032107285318575a38753
private theorem box30251_4_gram44_checked : box30251_4_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram44_run (by decide +kernel)

def box30251_4_gram42 : Tree 12 := .split 1 0x2150 3 5 (-41371205271069) box30251_4_gram43 box30251_4_gram44
private theorem box30251_4_gram42_checked : box30251_4_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram42_run box30251_4_gram42_left_eq box30251_4_gram42_right_eq box30251_4_gram43_checked box30251_4_gram44_checked

def box30251_4_gram38 : Tree 12 := .split 2 0x87a375a3 0 5 (88303735957384) box30251_4_gram39 box30251_4_gram42
private theorem box30251_4_gram38_checked : box30251_4_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram38_run box30251_4_gram38_left_eq box30251_4_gram38_right_eq box30251_4_gram39_checked box30251_4_gram42_checked

def box30251_4_gram30 : Tree 12 := .split 2 0x31808053 3 10 (-158702531986861) box30251_4_gram31 box30251_4_gram38
private theorem box30251_4_gram30_checked : box30251_4_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram30_run box30251_4_gram30_left_eq box30251_4_gram30_right_eq box30251_4_gram31_checked box30251_4_gram38_checked

def box30251_4_gram26 : Tree 12 := .split 0 0x0 0 5 (64837470614226) box30251_4_gram27 box30251_4_gram30
private theorem box30251_4_gram26_checked : box30251_4_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram26_run box30251_4_gram26_left_eq box30251_4_gram26_right_eq box30251_4_gram27_checked box30251_4_gram30_checked

def box30251_4_gram8 : Tree 12 := .split 0 0x0 3 5 (-64837470614227) box30251_4_gram9 box30251_4_gram26
private theorem box30251_4_gram8_checked : box30251_4_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram8_run box30251_4_gram8_left_eq box30251_4_gram8_right_eq box30251_4_gram9_checked box30251_4_gram26_checked

private def box30251_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram7_right.bind (run row30251Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30251_4_gram45_run0 : Option (Grid 12) := box30251_4_gram45_run0Rows.map Grid.ofRows
private theorem box30251_4_gram45_run0_eq : (box30251_4_gram7_right.bind (run row30251Orientation.signs 1 0xa073)) = box30251_4_gram45_run0 := by decide +kernel

private theorem box30251_4_gram45_run : box30251_4_gram7_right.bind (run row30251Orientation.signs 1 0xa073) = box30251_4_gram45_run0 :=
  box30251_4_gram45_run0_eq

private def box30251_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram45_run0 0 0 3 5 (-64837470614227) false).map Grid.toRows)
private def box30251_4_gram45_left : Option (Grid 12) := box30251_4_gram45_leftRows.map Grid.ofRows
private theorem box30251_4_gram45_left_eq : splitChild? row30251Orientation.signs box30251_4_gram45_run0 0 0 3 5 (-64837470614227) false = box30251_4_gram45_left := by decide +kernel

private def box30251_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram45_run0 0 0 3 5 (-64837470614227) true).map Grid.toRows)
private def box30251_4_gram45_right : Option (Grid 12) := box30251_4_gram45_rightRows.map Grid.ofRows
private theorem box30251_4_gram45_right_eq : splitChild? row30251Orientation.signs box30251_4_gram45_run0 0 0 3 5 (-64837470614227) true = box30251_4_gram45_right := by decide +kernel

private def box30251_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram45_left.bind (run row30251Orientation.signs 1 0x6153))).map Grid.toRows)
private def box30251_4_gram46_run0 : Option (Grid 12) := box30251_4_gram46_run0Rows.map Grid.ofRows
private theorem box30251_4_gram46_run0_eq : (box30251_4_gram45_left.bind (run row30251Orientation.signs 1 0x6153)) = box30251_4_gram46_run0 := by decide +kernel

private theorem box30251_4_gram46_run : box30251_4_gram45_left.bind (run row30251Orientation.signs 1 0x6153) = box30251_4_gram46_run0 :=
  box30251_4_gram46_run0_eq

private def box30251_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram46_run0 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box30251_4_gram46_left : Option (Grid 12) := box30251_4_gram46_leftRows.map Grid.ofRows
private theorem box30251_4_gram46_left_eq : splitChild? row30251Orientation.signs box30251_4_gram46_run0 0 0 3 10 (-64837470614227) false = box30251_4_gram46_left := by decide +kernel

private def box30251_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram46_run0 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box30251_4_gram46_right : Option (Grid 12) := box30251_4_gram46_rightRows.map Grid.ofRows
private theorem box30251_4_gram46_right_eq : splitChild? row30251Orientation.signs box30251_4_gram46_run0 0 0 3 10 (-64837470614227) true = box30251_4_gram46_right := by decide +kernel

private def box30251_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram46_left.bind (run row30251Orientation.signs 7 0xa652658282a587a375a3a673a853))).map Grid.toRows)
private def box30251_4_gram47_run0 : Option (Grid 12) := box30251_4_gram47_run0Rows.map Grid.ofRows
private theorem box30251_4_gram47_run0_eq : (box30251_4_gram46_left.bind (run row30251Orientation.signs 7 0xa652658282a587a375a3a673a853)) = box30251_4_gram47_run0 := by decide +kernel

private theorem box30251_4_gram47_run : box30251_4_gram46_left.bind (run row30251Orientation.signs 7 0xa652658282a587a375a3a673a853) = box30251_4_gram47_run0 :=
  box30251_4_gram47_run0_eq

private def box30251_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram47_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box30251_4_gram47_left : Option (Grid 12) := box30251_4_gram47_leftRows.map Grid.ofRows
private theorem box30251_4_gram47_left_eq : splitChild? row30251Orientation.signs box30251_4_gram47_run0 0 0 0 5 (64837470614226) false = box30251_4_gram47_left := by decide +kernel

private def box30251_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram47_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box30251_4_gram47_right : Option (Grid 12) := box30251_4_gram47_rightRows.map Grid.ofRows
private theorem box30251_4_gram47_right_eq : splitChild? row30251Orientation.signs box30251_4_gram47_run0 0 0 0 5 (64837470614226) true = box30251_4_gram47_right := by decide +kernel

private def box30251_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram47_left.bind (run row30251Orientation.signs 13 0x875387a075a0a870a8508750873080a3a053a052802150212150))).map Grid.toRows)
private def box30251_4_gram48_run0 : Option (Grid 12) := box30251_4_gram48_run0Rows.map Grid.ofRows
private theorem box30251_4_gram48_run0_eq : (box30251_4_gram47_left.bind (run row30251Orientation.signs 13 0x875387a075a0a870a8508750873080a3a053a052802150212150)) = box30251_4_gram48_run0 := by decide +kernel

private theorem box30251_4_gram48_run : box30251_4_gram47_left.bind (run row30251Orientation.signs 13 0x875387a075a0a870a8508750873080a3a053a052802150212150) = box30251_4_gram48_run0 :=
  box30251_4_gram48_run0_eq

def box30251_4_gram48 : Tree 12 := .close 13 0x875387a075a0a870a8508750873080a3a053a052802150212150
private theorem box30251_4_gram48_checked : box30251_4_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram48_run (by decide +kernel)

private def box30251_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram47_right.bind (run row30251Orientation.signs 18 0xa870a850873080a3a062a67360327680321031a580a3a051a18680a5a05161206053a182))).map Grid.toRows)
private def box30251_4_gram49_run0 : Option (Grid 12) := box30251_4_gram49_run0Rows.map Grid.ofRows
private theorem box30251_4_gram49_run0_eq : (box30251_4_gram47_right.bind (run row30251Orientation.signs 18 0xa870a850873080a3a062a67360327680321031a580a3a051a18680a5a05161206053a182)) = box30251_4_gram49_run0 := by decide +kernel

private theorem box30251_4_gram49_run : box30251_4_gram47_right.bind (run row30251Orientation.signs 18 0xa870a850873080a3a062a67360327680321031a580a3a051a18680a5a05161206053a182) = box30251_4_gram49_run0 :=
  box30251_4_gram49_run0_eq

def box30251_4_gram49 : Tree 12 := .close 18 0xa870a850873080a3a062a67360327680321031a580a3a051a18680a5a05161206053a182
private theorem box30251_4_gram49_checked : box30251_4_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram49_run (by decide +kernel)

def box30251_4_gram47 : Tree 12 := .split 7 0xa652658282a587a375a3a673a853 0 5 (64837470614226) box30251_4_gram48 box30251_4_gram49
private theorem box30251_4_gram47_checked : box30251_4_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram47_run box30251_4_gram47_left_eq box30251_4_gram47_right_eq box30251_4_gram48_checked box30251_4_gram49_checked

private def box30251_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram46_right.bind (run row30251Orientation.signs 30 0xa05150a7a06350a2a681a051a063615350a2a6526531613031a5a186a063a65265313180613031a580a26032a12082a532a5a28575a3a673a073a853))).map Grid.toRows)
private def box30251_4_gram50_run0 : Option (Grid 12) := box30251_4_gram50_run0Rows.map Grid.ofRows
private theorem box30251_4_gram50_run0_eq : (box30251_4_gram46_right.bind (run row30251Orientation.signs 30 0xa05150a7a06350a2a681a051a063615350a2a6526531613031a5a186a063a65265313180613031a580a26032a12082a532a5a28575a3a673a073a853)) = box30251_4_gram50_run0 := by decide +kernel

private theorem box30251_4_gram50_run : box30251_4_gram46_right.bind (run row30251Orientation.signs 30 0xa05150a7a06350a2a681a051a063615350a2a6526531613031a5a186a063a65265313180613031a580a26032a12082a532a5a28575a3a673a073a853) = box30251_4_gram50_run0 :=
  box30251_4_gram50_run0_eq

def box30251_4_gram50 : Tree 12 := .close 30 0xa05150a7a06350a2a681a051a063615350a2a6526531613031a5a186a063a65265313180613031a580a26032a12082a532a5a28575a3a673a073a853
private theorem box30251_4_gram50_checked : box30251_4_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram50_run (by decide +kernel)

def box30251_4_gram46 : Tree 12 := .split 1 0x6153 3 10 (-64837470614227) box30251_4_gram47 box30251_4_gram50
private theorem box30251_4_gram46_checked : box30251_4_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram46_run box30251_4_gram46_left_eq box30251_4_gram46_right_eq box30251_4_gram47_checked box30251_4_gram50_checked

private theorem box30251_4_gram51_run : box30251_4_gram45_right.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram45_right :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram45_right

private def box30251_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram45_right 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box30251_4_gram51_left : Option (Grid 12) := box30251_4_gram51_leftRows.map Grid.ofRows
private theorem box30251_4_gram51_left_eq : splitChild? row30251Orientation.signs box30251_4_gram45_right 0 0 3 10 (-64837470614227) false = box30251_4_gram51_left := by decide +kernel

private def box30251_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram45_right 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box30251_4_gram51_right : Option (Grid 12) := box30251_4_gram51_rightRows.map Grid.ofRows
private theorem box30251_4_gram51_right_eq : splitChild? row30251Orientation.signs box30251_4_gram45_right 0 0 3 10 (-64837470614227) true = box30251_4_gram51_right := by decide +kernel

private def box30251_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram51_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_4_gram52_run0 : Option (Grid 12) := box30251_4_gram52_run0Rows.map Grid.ofRows
private theorem box30251_4_gram52_run0_eq : (box30251_4_gram51_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_4_gram52_run0 := by decide +kernel

private theorem box30251_4_gram52_run : box30251_4_gram51_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_4_gram52_run0 :=
  box30251_4_gram52_run0_eq

private def box30251_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram52_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box30251_4_gram52_left : Option (Grid 12) := box30251_4_gram52_leftRows.map Grid.ofRows
private theorem box30251_4_gram52_left_eq : splitChild? row30251Orientation.signs box30251_4_gram52_run0 0 0 0 5 (64837470614226) false = box30251_4_gram52_left := by decide +kernel

private def box30251_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram52_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box30251_4_gram52_right : Option (Grid 12) := box30251_4_gram52_rightRows.map Grid.ofRows
private theorem box30251_4_gram52_right_eq : splitChild? row30251Orientation.signs box30251_4_gram52_run0 0 0 0 5 (64837470614226) true = box30251_4_gram52_right := by decide +kernel

private def box30251_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram52_left.bind (run row30251Orientation.signs 9 0x53203210315232a03210a053a05250212150))).map Grid.toRows)
private def box30251_4_gram53_run0 : Option (Grid 12) := box30251_4_gram53_run0Rows.map Grid.ofRows
private theorem box30251_4_gram53_run0_eq : (box30251_4_gram52_left.bind (run row30251Orientation.signs 9 0x53203210315232a03210a053a05250212150)) = box30251_4_gram53_run0 := by decide +kernel

private theorem box30251_4_gram53_run : box30251_4_gram52_left.bind (run row30251Orientation.signs 9 0x53203210315232a03210a053a05250212150) = box30251_4_gram53_run0 :=
  box30251_4_gram53_run0_eq

def box30251_4_gram53 : Tree 12 := .close 9 0x53203210315232a03210a053a05250212150
private theorem box30251_4_gram53_checked : box30251_4_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram53_run (by decide +kernel)

private theorem box30251_4_gram54_run : box30251_4_gram52_right.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram52_right :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram52_right

private def box30251_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram52_right 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box30251_4_gram54_left : Option (Grid 12) := box30251_4_gram54_leftRows.map Grid.ofRows
private theorem box30251_4_gram54_left_eq : splitChild? row30251Orientation.signs box30251_4_gram52_right 0 0 0 5 (88303735957384) false = box30251_4_gram54_left := by decide +kernel

private def box30251_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram52_right 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box30251_4_gram54_right : Option (Grid 12) := box30251_4_gram54_rightRows.map Grid.ofRows
private theorem box30251_4_gram54_right_eq : splitChild? row30251Orientation.signs box30251_4_gram52_right 0 0 0 5 (88303735957384) true = box30251_4_gram54_right := by decide +kernel

private def box30251_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram54_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_4_gram55_run0 : Option (Grid 12) := box30251_4_gram55_run0Rows.map Grid.ofRows
private theorem box30251_4_gram55_run0_eq : (box30251_4_gram54_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_4_gram55_run0 := by decide +kernel

private theorem box30251_4_gram55_run : box30251_4_gram54_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_4_gram55_run0 :=
  box30251_4_gram55_run0_eq

private def box30251_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram55_run0 0 0 3 5 (-41371205271069) false).map Grid.toRows)
private def box30251_4_gram55_left : Option (Grid 12) := box30251_4_gram55_leftRows.map Grid.ofRows
private theorem box30251_4_gram55_left_eq : splitChild? row30251Orientation.signs box30251_4_gram55_run0 0 0 3 5 (-41371205271069) false = box30251_4_gram55_left := by decide +kernel

private def box30251_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram55_run0 0 0 3 5 (-41371205271069) true).map Grid.toRows)
private def box30251_4_gram55_right : Option (Grid 12) := box30251_4_gram55_rightRows.map Grid.ofRows
private theorem box30251_4_gram55_right_eq : splitChild? row30251Orientation.signs box30251_4_gram55_run0 0 0 3 5 (-41371205271069) true = box30251_4_gram55_right := by decide +kernel

private def box30251_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053))).map Grid.toRows)
private def box30251_4_gram56_run0 : Option (Grid 12) := box30251_4_gram56_run0Rows.map Grid.ofRows
private theorem box30251_4_gram56_run0_eq : (box30251_4_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053)) = box30251_4_gram56_run0 := by decide +kernel

private theorem box30251_4_gram56_run : box30251_4_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053) = box30251_4_gram56_run0 :=
  box30251_4_gram56_run0_eq

def box30251_4_gram56 : Tree 12 := .close 11 0xa08380738753a053a05175a0a12075a3a083a8538053
private theorem box30251_4_gram56_checked : box30251_4_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram56_run (by decide +kernel)

private def box30251_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053))).map Grid.toRows)
private def box30251_4_gram57_run0 : Option (Grid 12) := box30251_4_gram57_run0Rows.map Grid.ofRows
private theorem box30251_4_gram57_run0_eq : (box30251_4_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053)) = box30251_4_gram57_run0 := by decide +kernel

private theorem box30251_4_gram57_run : box30251_4_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053) = box30251_4_gram57_run0 :=
  box30251_4_gram57_run0_eq

def box30251_4_gram57 : Tree 12 := .close 5 0x60323250321031856053
private theorem box30251_4_gram57_checked : box30251_4_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram57_run (by decide +kernel)

def box30251_4_gram55 : Tree 12 := .split 2 0xa0522150 3 5 (-41371205271069) box30251_4_gram56 box30251_4_gram57
private theorem box30251_4_gram55_checked : box30251_4_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram55_run box30251_4_gram55_left_eq box30251_4_gram55_right_eq box30251_4_gram56_checked box30251_4_gram57_checked

private def box30251_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150))).map Grid.toRows)
private def box30251_4_gram58_run0 : Option (Grid 12) := box30251_4_gram58_run0Rows.map Grid.ofRows
private theorem box30251_4_gram58_run0_eq : (box30251_4_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150)) = box30251_4_gram58_run0 := by decide +kernel

private theorem box30251_4_gram58_run : box30251_4_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150) = box30251_4_gram58_run0 :=
  box30251_4_gram58_run0_eq

def box30251_4_gram58 : Tree 12 := .close 10 0x6530652060323250321031a5a120a08380532150
private theorem box30251_4_gram58_checked : box30251_4_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram58_run (by decide +kernel)

def box30251_4_gram54 : Tree 12 := .split 0 0x0 0 5 (88303735957384) box30251_4_gram55 box30251_4_gram58
private theorem box30251_4_gram54_checked : box30251_4_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram52_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram54_run box30251_4_gram54_left_eq box30251_4_gram54_right_eq box30251_4_gram55_checked box30251_4_gram58_checked

def box30251_4_gram52 : Tree 12 := .split 1 0xa853 0 5 (64837470614226) box30251_4_gram53 box30251_4_gram54
private theorem box30251_4_gram52_checked : box30251_4_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram52_run box30251_4_gram52_left_eq box30251_4_gram52_right_eq box30251_4_gram53_checked box30251_4_gram54_checked

private def box30251_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram51_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073))).map Grid.toRows)
private def box30251_4_gram59_run0 : Option (Grid 12) := box30251_4_gram59_run0Rows.map Grid.ofRows
private theorem box30251_4_gram59_run0_eq : (box30251_4_gram51_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073)) = box30251_4_gram59_run0 := by decide +kernel

private theorem box30251_4_gram59_run : box30251_4_gram51_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073) = box30251_4_gram59_run0 :=
  box30251_4_gram59_run0_eq

def box30251_4_gram59 : Tree 12 := .close 5 0x6320321031a5a120a073
private theorem box30251_4_gram59_checked : box30251_4_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram59_run (by decide +kernel)

def box30251_4_gram51 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box30251_4_gram52 box30251_4_gram59
private theorem box30251_4_gram51_checked : box30251_4_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram51_run box30251_4_gram51_left_eq box30251_4_gram51_right_eq box30251_4_gram52_checked box30251_4_gram59_checked

def box30251_4_gram45 : Tree 12 := .split 1 0xa073 3 5 (-64837470614227) box30251_4_gram46 box30251_4_gram51
private theorem box30251_4_gram45_checked : box30251_4_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram45_run box30251_4_gram45_left_eq box30251_4_gram45_right_eq box30251_4_gram46_checked box30251_4_gram51_checked

def box30251_4_gram7 : Tree 12 := .split 0 0x0 3 10 (-111770001300544) box30251_4_gram8 box30251_4_gram45
theorem box30251_4_gram7_checked : box30251_4_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram7_run box30251_4_gram7_left_eq box30251_4_gram7_right_eq box30251_4_gram8_checked box30251_4_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
