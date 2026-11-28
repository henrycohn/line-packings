module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

/-! # Gram checks for row 27688 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_12_gram35_run : box27688_12_gram17_right.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram17_right :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram17_right

private def box27688_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram17_right 0 0 3 7 (45519169368483) false).map Grid.toRows)
private def box27688_12_gram35_left : Option (Grid 12) := box27688_12_gram35_leftRows.map Grid.ofRows
private theorem box27688_12_gram35_left_eq : splitChild? row27688Orientation.signs box27688_12_gram17_right 0 0 3 7 (45519169368483) false = box27688_12_gram35_left := by decide +kernel

private def box27688_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram17_right 0 0 3 7 (45519169368483) true).map Grid.toRows)
private def box27688_12_gram35_right : Option (Grid 12) := box27688_12_gram35_rightRows.map Grid.ofRows
private theorem box27688_12_gram35_right_eq : splitChild? row27688Orientation.signs box27688_12_gram17_right 0 0 3 7 (45519169368483) true = box27688_12_gram35_right := by decide +kernel

private theorem box27688_12_gram36_run : box27688_12_gram35_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram35_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram35_left

private def box27688_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram35_left 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27688_12_gram36_left : Option (Grid 12) := box27688_12_gram36_leftRows.map Grid.ofRows
private theorem box27688_12_gram36_left_eq : splitChild? row27688Orientation.signs box27688_12_gram35_left 0 0 1 7 (-81929460027095) false = box27688_12_gram36_left := by decide +kernel

private def box27688_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram35_left 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27688_12_gram36_right : Option (Grid 12) := box27688_12_gram36_rightRows.map Grid.ofRows
private theorem box27688_12_gram36_right_eq : splitChild? row27688Orientation.signs box27688_12_gram35_left 0 0 1 7 (-81929460027095) true = box27688_12_gram36_right := by decide +kernel

private theorem box27688_12_gram37_run : box27688_12_gram36_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram36_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram36_left

private def box27688_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram36_left 0 0 3 7 (36053665426470) false).map Grid.toRows)
private def box27688_12_gram37_left : Option (Grid 12) := box27688_12_gram37_leftRows.map Grid.ofRows
private theorem box27688_12_gram37_left_eq : splitChild? row27688Orientation.signs box27688_12_gram36_left 0 0 3 7 (36053665426470) false = box27688_12_gram37_left := by decide +kernel

private def box27688_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram36_left 0 0 3 7 (36053665426470) true).map Grid.toRows)
private def box27688_12_gram37_right : Option (Grid 12) := box27688_12_gram37_rightRows.map Grid.ofRows
private theorem box27688_12_gram37_right_eq : splitChild? row27688Orientation.signs box27688_12_gram36_left 0 0 3 7 (36053665426470) true = box27688_12_gram37_right := by decide +kernel

private def box27688_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram37_left.bind (run row27688Orientation.signs 12 0xb573b0a27581b1a5b573a17375a1a387a187a08781737031))).map Grid.toRows)
private def box27688_12_gram38_run0 : Option (Grid 12) := box27688_12_gram38_run0Rows.map Grid.ofRows
private theorem box27688_12_gram38_run0_eq : (box27688_12_gram37_left.bind (run row27688Orientation.signs 12 0xb573b0a27581b1a5b573a17375a1a387a187a08781737031)) = box27688_12_gram38_run0 := by decide +kernel

private theorem box27688_12_gram38_run : box27688_12_gram37_left.bind (run row27688Orientation.signs 12 0xb573b0a27581b1a5b573a17375a1a387a187a08781737031) = box27688_12_gram38_run0 :=
  box27688_12_gram38_run0_eq

private def box27688_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram38_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27688_12_gram38_left : Option (Grid 12) := box27688_12_gram38_leftRows.map Grid.ofRows
private theorem box27688_12_gram38_left_eq : splitChild? row27688Orientation.signs box27688_12_gram38_run0 0 0 1 7 (-87463589881359) false = box27688_12_gram38_left := by decide +kernel

private def box27688_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram38_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27688_12_gram38_right : Option (Grid 12) := box27688_12_gram38_rightRows.map Grid.ofRows
private theorem box27688_12_gram38_right_eq : splitChild? row27688Orientation.signs box27688_12_gram38_run0 0 0 1 7 (-87463589881359) true = box27688_12_gram38_right := by decide +kernel

private def box27688_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram38_left.bind (run row27688Orientation.signs 26 0x7320321021a552b6b573b273b371b397b1979740a287b1a5b19382732173904375a1b37140313270a187b1a5a173914343717031))).map Grid.toRows)
private def box27688_12_gram39_run0 : Option (Grid 12) := box27688_12_gram39_run0Rows.map Grid.ofRows
private theorem box27688_12_gram39_run0_eq : (box27688_12_gram38_left.bind (run row27688Orientation.signs 26 0x7320321021a552b6b573b273b371b397b1979740a287b1a5b19382732173904375a1b37140313270a187b1a5a173914343717031)) = box27688_12_gram39_run0 := by decide +kernel

private theorem box27688_12_gram39_run : box27688_12_gram38_left.bind (run row27688Orientation.signs 26 0x7320321021a552b6b573b273b371b397b1979740a287b1a5b19382732173904375a1b37140313270a187b1a5a173914343717031) = box27688_12_gram39_run0 :=
  box27688_12_gram39_run0_eq

def box27688_12_gram39 : Tree 12 := .close 26 0x7320321021a552b6b573b273b371b397b1979740a287b1a5b19382732173904375a1b37140313270a187b1a5a173914343717031
private theorem box27688_12_gram39_checked : box27688_12_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram39_run (by decide +kernel)

private def box27688_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram38_right.bind (run row27688Orientation.signs 32 0x71a57532537152b6b2737532b571b37152b6b193b573b273b371b397b197b39452735371b49097409140b1a5b073904375a1b571b37140313270a187b1a5b493b193a17391437581b37143717031))).map Grid.toRows)
private def box27688_12_gram40_run0 : Option (Grid 12) := box27688_12_gram40_run0Rows.map Grid.ofRows
private theorem box27688_12_gram40_run0_eq : (box27688_12_gram38_right.bind (run row27688Orientation.signs 32 0x71a57532537152b6b2737532b571b37152b6b193b573b273b371b397b197b39452735371b49097409140b1a5b073904375a1b571b37140313270a187b1a5b493b193a17391437581b37143717031)) = box27688_12_gram40_run0 := by decide +kernel

private def box27688_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram40_run0.bind (run row27688Orientation.signs 7 0x71a57532537152b6b2737532b571))).map Grid.toRows)
private def box27688_12_gram40_run32 : Option (Grid 12) := box27688_12_gram40_run32Rows.map Grid.ofRows
private theorem box27688_12_gram40_run32_eq : (box27688_12_gram40_run0.bind (run row27688Orientation.signs 7 0x71a57532537152b6b2737532b571)) = box27688_12_gram40_run32 := by decide +kernel

private theorem box27688_12_gram40_run : box27688_12_gram38_right.bind (run row27688Orientation.signs 39 0x71a57532537152b6b2737532b571b37152b6b193b573b273b371b397b197b39452735371b49097409140b1a5b073904375a1b571b37140313270a187b1a5b493b193a17391437581b37143717031) = box27688_12_gram40_run32 :=
  run_from_eq row27688Orientation.signs 32 7 0x71a57532537152b6b2737532b571b37152b6b193b573b273b371b397b197b39452735371b49097409140b1a5b073904375a1b571b37140313270a187b1a5b493b193a17391437581b37143717031 box27688_12_gram40_run0_eq (box27688_12_gram40_run32_eq)

def box27688_12_gram40 : Tree 12 := .close 39 0x71a57532537152b6b2737532b571b37152b6b193b573b273b371b397b197b39452735371b49097409140b1a5b073904375a1b571b37140313270a187b1a5b493b193a17391437581b37143717031
private theorem box27688_12_gram40_checked : box27688_12_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram40_run (by decide +kernel)

def box27688_12_gram38 : Tree 12 := .split 12 0xb573b0a27581b1a5b573a17375a1a387a187a08781737031 1 7 (-87463589881359) box27688_12_gram39 box27688_12_gram40
private theorem box27688_12_gram38_checked : box27688_12_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram38_run box27688_12_gram38_left_eq box27688_12_gram38_right_eq box27688_12_gram39_checked box27688_12_gram40_checked

private def box27688_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram37_right.bind (run row27688Orientation.signs 3 0x4031a3874371))).map Grid.toRows)
private def box27688_12_gram41_run0 : Option (Grid 12) := box27688_12_gram41_run0Rows.map Grid.ofRows
private theorem box27688_12_gram41_run0_eq : (box27688_12_gram37_right.bind (run row27688Orientation.signs 3 0x4031a3874371)) = box27688_12_gram41_run0 := by decide +kernel

private theorem box27688_12_gram41_run : box27688_12_gram37_right.bind (run row27688Orientation.signs 3 0x4031a3874371) = box27688_12_gram41_run0 :=
  box27688_12_gram41_run0_eq

private def box27688_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram41_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27688_12_gram41_left : Option (Grid 12) := box27688_12_gram41_leftRows.map Grid.ofRows
private theorem box27688_12_gram41_left_eq : splitChild? row27688Orientation.signs box27688_12_gram41_run0 0 0 1 7 (-87463589881359) false = box27688_12_gram41_left := by decide +kernel

private def box27688_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram41_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27688_12_gram41_right : Option (Grid 12) := box27688_12_gram41_rightRows.map Grid.ofRows
private theorem box27688_12_gram41_right_eq : splitChild? row27688Orientation.signs box27688_12_gram41_run0 0 0 1 7 (-87463589881359) true = box27688_12_gram41_right := by decide +kernel

private def box27688_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram41_left.bind (run row27688Orientation.signs 14 0x52b6b573b2735273b39775a3537132709740b37575a3904343717031))).map Grid.toRows)
private def box27688_12_gram42_run0 : Option (Grid 12) := box27688_12_gram42_run0Rows.map Grid.ofRows
private theorem box27688_12_gram42_run0_eq : (box27688_12_gram41_left.bind (run row27688Orientation.signs 14 0x52b6b573b2735273b39775a3537132709740b37575a3904343717031)) = box27688_12_gram42_run0 := by decide +kernel

private theorem box27688_12_gram42_run : box27688_12_gram41_left.bind (run row27688Orientation.signs 14 0x52b6b573b2735273b39775a3537132709740b37575a3904343717031) = box27688_12_gram42_run0 :=
  box27688_12_gram42_run0_eq

def box27688_12_gram42 : Tree 12 := .close 14 0x52b6b573b2735273b39775a3537132709740b37575a3904343717031
private theorem box27688_12_gram42_checked : box27688_12_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram42_run (by decide +kernel)

private def box27688_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram41_right.bind (run row27688Orientation.signs 24 0x52b6b573b2735273b3715371b397b1a575a3b193b57353719740b39775a39043974140313270a1878173914343717031))).map Grid.toRows)
private def box27688_12_gram43_run0 : Option (Grid 12) := box27688_12_gram43_run0Rows.map Grid.ofRows
private theorem box27688_12_gram43_run0_eq : (box27688_12_gram41_right.bind (run row27688Orientation.signs 24 0x52b6b573b2735273b3715371b397b1a575a3b193b57353719740b39775a39043974140313270a1878173914343717031)) = box27688_12_gram43_run0 := by decide +kernel

private theorem box27688_12_gram43_run : box27688_12_gram41_right.bind (run row27688Orientation.signs 24 0x52b6b573b2735273b3715371b397b1a575a3b193b57353719740b39775a39043974140313270a1878173914343717031) = box27688_12_gram43_run0 :=
  box27688_12_gram43_run0_eq

def box27688_12_gram43 : Tree 12 := .close 24 0x52b6b573b2735273b3715371b397b1a575a3b193b57353719740b39775a39043974140313270a1878173914343717031
private theorem box27688_12_gram43_checked : box27688_12_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram43_run (by decide +kernel)

def box27688_12_gram41 : Tree 12 := .split 3 0x4031a3874371 1 7 (-87463589881359) box27688_12_gram42 box27688_12_gram43
private theorem box27688_12_gram41_checked : box27688_12_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram41_run box27688_12_gram41_left_eq box27688_12_gram41_right_eq box27688_12_gram42_checked box27688_12_gram43_checked

def box27688_12_gram37 : Tree 12 := .split 0 0x0 3 7 (36053665426470) box27688_12_gram38 box27688_12_gram41
private theorem box27688_12_gram37_checked : box27688_12_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram37_run box27688_12_gram37_left_eq box27688_12_gram37_right_eq box27688_12_gram38_checked box27688_12_gram41_checked

private def box27688_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram36_right.bind (run row27688Orientation.signs 10 0x758143a775a1a471a371b0a7a187a08781737031))).map Grid.toRows)
private def box27688_12_gram44_run0 : Option (Grid 12) := box27688_12_gram44_run0Rows.map Grid.ofRows
private theorem box27688_12_gram44_run0_eq : (box27688_12_gram36_right.bind (run row27688Orientation.signs 10 0x758143a775a1a471a371b0a7a187a08781737031)) = box27688_12_gram44_run0 := by decide +kernel

private theorem box27688_12_gram44_run : box27688_12_gram36_right.bind (run row27688Orientation.signs 10 0x758143a775a1a471a371b0a7a187a08781737031) = box27688_12_gram44_run0 :=
  box27688_12_gram44_run0_eq

private def box27688_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram44_run0 0 0 3 7 (36053665426470) false).map Grid.toRows)
private def box27688_12_gram44_left : Option (Grid 12) := box27688_12_gram44_leftRows.map Grid.ofRows
private theorem box27688_12_gram44_left_eq : splitChild? row27688Orientation.signs box27688_12_gram44_run0 0 0 3 7 (36053665426470) false = box27688_12_gram44_left := by decide +kernel

private def box27688_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram44_run0 0 0 3 7 (36053665426470) true).map Grid.toRows)
private def box27688_12_gram44_right : Option (Grid 12) := box27688_12_gram44_rightRows.map Grid.ofRows
private theorem box27688_12_gram44_right_eq : splitChild? row27688Orientation.signs box27688_12_gram44_run0 0 0 3 7 (36053665426470) true = box27688_12_gram44_right := by decide +kernel

private def box27688_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram44_left.bind (run row27688Orientation.signs 10 0xb1a5b493b173a173b3714031a387b1a5b5734371))).map Grid.toRows)
private def box27688_12_gram45_run0 : Option (Grid 12) := box27688_12_gram45_run0Rows.map Grid.ofRows
private theorem box27688_12_gram45_run0_eq : (box27688_12_gram44_left.bind (run row27688Orientation.signs 10 0xb1a5b493b173a173b3714031a387b1a5b5734371)) = box27688_12_gram45_run0 := by decide +kernel

private theorem box27688_12_gram45_run : box27688_12_gram44_left.bind (run row27688Orientation.signs 10 0xb1a5b493b173a173b3714031a387b1a5b5734371) = box27688_12_gram45_run0 :=
  box27688_12_gram45_run0_eq

private def box27688_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram45_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27688_12_gram45_left : Option (Grid 12) := box27688_12_gram45_leftRows.map Grid.ofRows
private theorem box27688_12_gram45_left_eq : splitChild? row27688Orientation.signs box27688_12_gram45_run0 0 0 1 7 (-76395330172831) false = box27688_12_gram45_left := by decide +kernel

private def box27688_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram45_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27688_12_gram45_right : Option (Grid 12) := box27688_12_gram45_rightRows.map Grid.ofRows
private theorem box27688_12_gram45_right_eq : splitChild? row27688Orientation.signs box27688_12_gram45_run0 0 0 1 7 (-76395330172831) true = box27688_12_gram45_right := by decide +kernel

private def box27688_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram45_left.bind (run row27688Orientation.signs 32 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073b3715371b4909140a287b1a5b394b194827352732173b073904375a1b3714031b49082703270a187b1a5b193a1738173b073807391439043b571b37143717031))).map Grid.toRows)
private def box27688_12_gram46_run0 : Option (Grid 12) := box27688_12_gram46_run0Rows.map Grid.ofRows
private theorem box27688_12_gram46_run0_eq : (box27688_12_gram45_left.bind (run row27688Orientation.signs 32 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073b3715371b4909140a287b1a5b394b194827352732173b073904375a1b3714031b49082703270a187b1a5b193a1738173b073807391439043b571b37143717031)) = box27688_12_gram46_run0 := by decide +kernel

private def box27688_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram46_run0.bind (run row27688Orientation.signs 32 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073))).map Grid.toRows)
private def box27688_12_gram46_run32 : Option (Grid 12) := box27688_12_gram46_run32Rows.map Grid.ofRows
private theorem box27688_12_gram46_run32_eq : (box27688_12_gram46_run0.bind (run row27688Orientation.signs 32 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073)) = box27688_12_gram46_run32 := by decide +kernel

private def box27688_12_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram46_run32.bind (run row27688Orientation.signs 14 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371))).map Grid.toRows)
private def box27688_12_gram46_run64 : Option (Grid 12) := box27688_12_gram46_run64Rows.map Grid.ofRows
private theorem box27688_12_gram46_run64_eq : (box27688_12_gram46_run32.bind (run row27688Orientation.signs 14 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371)) = box27688_12_gram46_run64 := by decide +kernel

private theorem box27688_12_gram46_run : box27688_12_gram45_left.bind (run row27688Orientation.signs 78 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073b3715371b4909140a287b1a5b394b194827352732173b073904375a1b3714031b49082703270a187b1a5b193a1738173b073807391439043b571b37143717031) = box27688_12_gram46_run64 :=
  run_from_eq row27688Orientation.signs 32 46 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073b3715371b4909140a287b1a5b394b194827352732173b073904375a1b3714031b49082703270a187b1a5b193a1738173b073807391439043b571b37143717031 box27688_12_gram46_run0_eq (run_from_eq row27688Orientation.signs 32 14 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073 box27688_12_gram46_run32_eq (box27688_12_gram46_run64_eq))

def box27688_12_gram46 : Tree 12 := .close 78 0x753275a153713271a18752b671a521a5a175b273753275a1b571b371537152b6b1a5a175b394b193b27352737532b5715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b193b073b3715371b4909140a287b1a5b394b194827352732173b073904375a1b3714031b49082703270a187b1a5b193a1738173b073807391439043b571b37143717031
private theorem box27688_12_gram46_checked : box27688_12_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram46_run (by decide +kernel)

private def box27688_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram45_right.bind (run row27688Orientation.signs 32 0x71a57532537152b6b2737532b571b37152b6b394b193b573b2735273b4909140b1a5b394b073904375a1b37153714031b4903270a187b1a5b173a173b07391439043b571b37143717031))).map Grid.toRows)
private def box27688_12_gram47_run0 : Option (Grid 12) := box27688_12_gram47_run0Rows.map Grid.ofRows
private theorem box27688_12_gram47_run0_eq : (box27688_12_gram45_right.bind (run row27688Orientation.signs 32 0x71a57532537152b6b2737532b571b37152b6b394b193b573b2735273b4909140b1a5b394b073904375a1b37153714031b4903270a187b1a5b173a173b07391439043b571b37143717031)) = box27688_12_gram47_run0 := by decide +kernel

private def box27688_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram47_run0.bind (run row27688Orientation.signs 5 0x71a57532537152b6b273))).map Grid.toRows)
private def box27688_12_gram47_run32 : Option (Grid 12) := box27688_12_gram47_run32Rows.map Grid.ofRows
private theorem box27688_12_gram47_run32_eq : (box27688_12_gram47_run0.bind (run row27688Orientation.signs 5 0x71a57532537152b6b273)) = box27688_12_gram47_run32 := by decide +kernel

private theorem box27688_12_gram47_run : box27688_12_gram45_right.bind (run row27688Orientation.signs 37 0x71a57532537152b6b2737532b571b37152b6b394b193b573b2735273b4909140b1a5b394b073904375a1b37153714031b4903270a187b1a5b173a173b07391439043b571b37143717031) = box27688_12_gram47_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x71a57532537152b6b2737532b571b37152b6b394b193b573b2735273b4909140b1a5b394b073904375a1b37153714031b4903270a187b1a5b173a173b07391439043b571b37143717031 box27688_12_gram47_run0_eq (box27688_12_gram47_run32_eq)

def box27688_12_gram47 : Tree 12 := .close 37 0x71a57532537152b6b2737532b571b37152b6b394b193b573b2735273b4909140b1a5b394b073904375a1b37153714031b4903270a187b1a5b173a173b07391439043b571b37143717031
private theorem box27688_12_gram47_checked : box27688_12_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram47_run (by decide +kernel)

def box27688_12_gram45 : Tree 12 := .split 10 0xb1a5b493b173a173b3714031a387b1a5b5734371 1 7 (-76395330172831) box27688_12_gram46 box27688_12_gram47
private theorem box27688_12_gram45_checked : box27688_12_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram45_run box27688_12_gram45_left_eq box27688_12_gram45_right_eq box27688_12_gram46_checked box27688_12_gram47_checked

private def box27688_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram44_right.bind (run row27688Orientation.signs 30 0xb1a5b375b571b1939140b3a9b375b571a94075a390a3b1935371a9409140b3a9b1a5b37575a3b573a4715371a940a173a0734031a387914343717031))).map Grid.toRows)
private def box27688_12_gram48_run0 : Option (Grid 12) := box27688_12_gram48_run0Rows.map Grid.ofRows
private theorem box27688_12_gram48_run0_eq : (box27688_12_gram44_right.bind (run row27688Orientation.signs 30 0xb1a5b375b571b1939140b3a9b375b571a94075a390a3b1935371a9409140b3a9b1a5b37575a3b573a4715371a940a173a0734031a387914343717031)) = box27688_12_gram48_run0 := by decide +kernel

private theorem box27688_12_gram48_run : box27688_12_gram44_right.bind (run row27688Orientation.signs 30 0xb1a5b375b571b1939140b3a9b375b571a94075a390a3b1935371a9409140b3a9b1a5b37575a3b573a4715371a940a173a0734031a387914343717031) = box27688_12_gram48_run0 :=
  box27688_12_gram48_run0_eq

private def box27688_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram48_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27688_12_gram48_left : Option (Grid 12) := box27688_12_gram48_leftRows.map Grid.ofRows
private theorem box27688_12_gram48_left_eq : splitChild? row27688Orientation.signs box27688_12_gram48_run0 0 0 1 7 (-76395330172831) false = box27688_12_gram48_left := by decide +kernel

private def box27688_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram48_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27688_12_gram48_right : Option (Grid 12) := box27688_12_gram48_rightRows.map Grid.ofRows
private theorem box27688_12_gram48_right_eq : splitChild? row27688Orientation.signs box27688_12_gram48_run0 0 0 1 7 (-76395330172831) true = box27688_12_gram48_right := by decide +kernel

private def box27688_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram48_left.bind (run row27688Orientation.signs 32 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a575a3b193b273a27392735273217390436372b571a471b3715371403192a03270a9409140a187b1a575a3b193a1738173a07391439043b571a471537143717031))).map Grid.toRows)
private def box27688_12_gram49_run0 : Option (Grid 12) := box27688_12_gram49_run0Rows.map Grid.ofRows
private theorem box27688_12_gram49_run0_eq : (box27688_12_gram48_left.bind (run row27688Orientation.signs 32 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a575a3b193b273a27392735273217390436372b571a471b3715371403192a03270a9409140a187b1a575a3b193a1738173a07391439043b571a471537143717031)) = box27688_12_gram49_run0 := by decide +kernel

private def box27688_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram49_run0.bind (run row27688Orientation.signs 32 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a5))).map Grid.toRows)
private def box27688_12_gram49_run32 : Option (Grid 12) := box27688_12_gram49_run32Rows.map Grid.ofRows
private theorem box27688_12_gram49_run32_eq : (box27688_12_gram49_run0.bind (run row27688Orientation.signs 32 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a5)) = box27688_12_gram49_run32 := by decide +kernel

private def box27688_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram49_run32.bind (run row27688Orientation.signs 9 0xb17661a5a6757652a6327632753263b952b6))).map Grid.toRows)
private def box27688_12_gram49_run64 : Option (Grid 12) := box27688_12_gram49_run64Rows.map Grid.ofRows
private theorem box27688_12_gram49_run64_eq : (box27688_12_gram49_run32.bind (run row27688Orientation.signs 9 0xb17661a5a6757652a6327632753263b952b6)) = box27688_12_gram49_run64 := by decide +kernel

private theorem box27688_12_gram49_run : box27688_12_gram48_left.bind (run row27688Orientation.signs 73 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a575a3b193b273a27392735273217390436372b571a471b3715371403192a03270a9409140a187b1a575a3b193a1738173a07391439043b571a471537143717031) = box27688_12_gram49_run64 :=
  run_from_eq row27688Orientation.signs 32 41 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a575a3b193b273a27392735273217390436372b571a471b3715371403192a03270a9409140a187b1a575a3b193a1738173a07391439043b571a471537143717031 box27688_12_gram49_run0_eq (run_from_eq row27688Orientation.signs 32 9 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a5 box27688_12_gram49_run32_eq (box27688_12_gram49_run64_eq))

def box27688_12_gram49 : Tree 12 := .close 73 0xb17661a5a6757652a6327632753263b952b6b37575a3b27352739652635275329671b5719571b37153717621b39752b6b1a575a392a3b193b273527361527532b571b3715371a94097409140b3a952b6b1a575a3b193b273a27392735273217390436372b571a471b3715371403192a03270a9409140a187b1a575a3b193a1738173a07391439043b571a471537143717031
private theorem box27688_12_gram49_checked : box27688_12_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram49_run (by decide +kernel)

private def box27688_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram48_right.bind (run row27688Orientation.signs 32 0xb562b571b27152b621a5b265b193b2735273b5627532b571b3719140b3a952b6b1a5b26575a3b193b273a27352732173b571b371537140313270a940a187b1a575a3b193a1738173a07391439043b571a471b371537143717031))).map Grid.toRows)
private def box27688_12_gram50_run0 : Option (Grid 12) := box27688_12_gram50_run0Rows.map Grid.ofRows
private theorem box27688_12_gram50_run0_eq : (box27688_12_gram48_right.bind (run row27688Orientation.signs 32 0xb562b571b27152b621a5b265b193b2735273b5627532b571b3719140b3a952b6b1a5b26575a3b193b273a27352732173b571b371537140313270a940a187b1a575a3b193a1738173a07391439043b571a471b371537143717031)) = box27688_12_gram50_run0 := by decide +kernel

private def box27688_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram50_run0.bind (run row27688Orientation.signs 13 0xb562b571b27152b621a5b265b193b2735273b5627532b571b371))).map Grid.toRows)
private def box27688_12_gram50_run32 : Option (Grid 12) := box27688_12_gram50_run32Rows.map Grid.ofRows
private theorem box27688_12_gram50_run32_eq : (box27688_12_gram50_run0.bind (run row27688Orientation.signs 13 0xb562b571b27152b621a5b265b193b2735273b5627532b571b371)) = box27688_12_gram50_run32 := by decide +kernel

private theorem box27688_12_gram50_run : box27688_12_gram48_right.bind (run row27688Orientation.signs 45 0xb562b571b27152b621a5b265b193b2735273b5627532b571b3719140b3a952b6b1a5b26575a3b193b273a27352732173b571b371537140313270a940a187b1a575a3b193a1738173a07391439043b571a471b371537143717031) = box27688_12_gram50_run32 :=
  run_from_eq row27688Orientation.signs 32 13 0xb562b571b27152b621a5b265b193b2735273b5627532b571b3719140b3a952b6b1a5b26575a3b193b273a27352732173b571b371537140313270a940a187b1a575a3b193a1738173a07391439043b571a471b371537143717031 box27688_12_gram50_run0_eq (box27688_12_gram50_run32_eq)

def box27688_12_gram50 : Tree 12 := .close 45 0xb562b571b27152b621a5b265b193b2735273b5627532b571b3719140b3a952b6b1a5b26575a3b193b273a27352732173b571b371537140313270a940a187b1a575a3b193a1738173a07391439043b571a471b371537143717031
private theorem box27688_12_gram50_checked : box27688_12_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram50_run (by decide +kernel)

def box27688_12_gram48 : Tree 12 := .split 30 0xb1a5b375b571b1939140b3a9b375b571a94075a390a3b1935371a9409140b3a9b1a5b37575a3b573a4715371a940a173a0734031a387914343717031 1 7 (-76395330172831) box27688_12_gram49 box27688_12_gram50
private theorem box27688_12_gram48_checked : box27688_12_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram48_run box27688_12_gram48_left_eq box27688_12_gram48_right_eq box27688_12_gram49_checked box27688_12_gram50_checked

def box27688_12_gram44 : Tree 12 := .split 10 0x758143a775a1a471a371b0a7a187a08781737031 3 7 (36053665426470) box27688_12_gram45 box27688_12_gram48
private theorem box27688_12_gram44_checked : box27688_12_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram44_run box27688_12_gram44_left_eq box27688_12_gram44_right_eq box27688_12_gram45_checked box27688_12_gram48_checked

def box27688_12_gram36 : Tree 12 := .split 0 0x0 1 7 (-81929460027095) box27688_12_gram37 box27688_12_gram44
private theorem box27688_12_gram36_checked : box27688_12_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram36_run box27688_12_gram36_left_eq box27688_12_gram36_right_eq box27688_12_gram37_checked box27688_12_gram44_checked

private def box27688_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram35_right.bind (run row27688Orientation.signs 3 0xa387a0877031))).map Grid.toRows)
private def box27688_12_gram51_run0 : Option (Grid 12) := box27688_12_gram51_run0Rows.map Grid.ofRows
private theorem box27688_12_gram51_run0_eq : (box27688_12_gram35_right.bind (run row27688Orientation.signs 3 0xa387a0877031)) = box27688_12_gram51_run0 := by decide +kernel

private theorem box27688_12_gram51_run : box27688_12_gram35_right.bind (run row27688Orientation.signs 3 0xa387a0877031) = box27688_12_gram51_run0 :=
  box27688_12_gram51_run0_eq

private def box27688_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram51_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27688_12_gram51_left : Option (Grid 12) := box27688_12_gram51_leftRows.map Grid.ofRows
private theorem box27688_12_gram51_left_eq : splitChild? row27688Orientation.signs box27688_12_gram51_run0 0 0 1 7 (-81929460027095) false = box27688_12_gram51_left := by decide +kernel

private def box27688_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram51_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27688_12_gram51_right : Option (Grid 12) := box27688_12_gram51_rightRows.map Grid.ofRows
private theorem box27688_12_gram51_right_eq : splitChild? row27688Orientation.signs box27688_12_gram51_run0 0 0 1 7 (-81929460027095) true = box27688_12_gram51_right := by decide +kernel

private def box27688_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram51_left.bind (run row27688Orientation.signs 2 0x75a38671))).map Grid.toRows)
private def box27688_12_gram52_run0 : Option (Grid 12) := box27688_12_gram52_run0Rows.map Grid.ofRows
private theorem box27688_12_gram52_run0_eq : (box27688_12_gram51_left.bind (run row27688Orientation.signs 2 0x75a38671)) = box27688_12_gram52_run0 := by decide +kernel

private theorem box27688_12_gram52_run : box27688_12_gram51_left.bind (run row27688Orientation.signs 2 0x75a38671) = box27688_12_gram52_run0 :=
  box27688_12_gram52_run0_eq

private def box27688_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram52_run0 0 0 3 7 (54984673310496) false).map Grid.toRows)
private def box27688_12_gram52_left : Option (Grid 12) := box27688_12_gram52_leftRows.map Grid.ofRows
private theorem box27688_12_gram52_left_eq : splitChild? row27688Orientation.signs box27688_12_gram52_run0 0 0 3 7 (54984673310496) false = box27688_12_gram52_left := by decide +kernel

private def box27688_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram52_run0 0 0 3 7 (54984673310496) true).map Grid.toRows)
private def box27688_12_gram52_right : Option (Grid 12) := box27688_12_gram52_rightRows.map Grid.ofRows
private theorem box27688_12_gram52_right_eq : splitChild? row27688Orientation.signs box27688_12_gram52_run0 0 0 3 7 (54984673310496) true = box27688_12_gram52_right := by decide +kernel

private def box27688_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram52_left.bind (run row27688Orientation.signs 27 0x6185862161858621615252b6b3a575a3b573527386725371b3a9b3a575a3a973b573827321736372537140313270a387817343717031))).map Grid.toRows)
private def box27688_12_gram53_run0 : Option (Grid 12) := box27688_12_gram53_run0Rows.map Grid.ofRows
private theorem box27688_12_gram53_run0_eq : (box27688_12_gram52_left.bind (run row27688Orientation.signs 27 0x6185862161858621615252b6b3a575a3b573527386725371b3a9b3a575a3a973b573827321736372537140313270a387817343717031)) = box27688_12_gram53_run0 := by decide +kernel

private theorem box27688_12_gram53_run : box27688_12_gram52_left.bind (run row27688Orientation.signs 27 0x6185862161858621615252b6b3a575a3b573527386725371b3a9b3a575a3a973b573827321736372537140313270a387817343717031) = box27688_12_gram53_run0 :=
  box27688_12_gram53_run0_eq

private def box27688_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram53_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27688_12_gram53_left : Option (Grid 12) := box27688_12_gram53_leftRows.map Grid.ofRows
private theorem box27688_12_gram53_left_eq : splitChild? row27688Orientation.signs box27688_12_gram53_run0 0 0 1 7 (-87463589881359) false = box27688_12_gram53_left := by decide +kernel

private def box27688_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram53_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27688_12_gram53_right : Option (Grid 12) := box27688_12_gram53_rightRows.map Grid.ofRows
private theorem box27688_12_gram53_right_eq : splitChild? row27688Orientation.signs box27688_12_gram53_run0 0 0 1 7 (-87463589881359) true = box27688_12_gram53_right := by decide +kernel

private def box27688_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram53_left.bind (run row27688Orientation.signs 28 0xb17661a5b193a67376536352763263b9b39752b6b3a5b273967176216321327097406185a173817321739143904386715371437170318621))).map Grid.toRows)
private def box27688_12_gram54_run0 : Option (Grid 12) := box27688_12_gram54_run0Rows.map Grid.ofRows
private theorem box27688_12_gram54_run0_eq : (box27688_12_gram53_left.bind (run row27688Orientation.signs 28 0xb17661a5b193a67376536352763263b9b39752b6b3a5b273967176216321327097406185a173817321739143904386715371437170318621)) = box27688_12_gram54_run0 := by decide +kernel

private theorem box27688_12_gram54_run : box27688_12_gram53_left.bind (run row27688Orientation.signs 28 0xb17661a5b193a67376536352763263b9b39752b6b3a5b273967176216321327097406185a173817321739143904386715371437170318621) = box27688_12_gram54_run0 :=
  box27688_12_gram54_run0_eq

def box27688_12_gram54 : Tree 12 := .close 28 0xb17661a5b193a67376536352763263b9b39752b6b3a5b273967176216321327097406185a173817321739143904386715371437170318621
private theorem box27688_12_gram54_checked : box27688_12_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram54_run (by decide +kernel)

private def box27688_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram53_right.bind (run row27688Orientation.signs 18 0x7152753252b6b27352732173b57132a03270b3a5b17575a3b193a0739143537143717031))).map Grid.toRows)
private def box27688_12_gram55_run0 : Option (Grid 12) := box27688_12_gram55_run0Rows.map Grid.ofRows
private theorem box27688_12_gram55_run0_eq : (box27688_12_gram53_right.bind (run row27688Orientation.signs 18 0x7152753252b6b27352732173b57132a03270b3a5b17575a3b193a0739143537143717031)) = box27688_12_gram55_run0 := by decide +kernel

private theorem box27688_12_gram55_run : box27688_12_gram53_right.bind (run row27688Orientation.signs 18 0x7152753252b6b27352732173b57132a03270b3a5b17575a3b193a0739143537143717031) = box27688_12_gram55_run0 :=
  box27688_12_gram55_run0_eq

def box27688_12_gram55 : Tree 12 := .close 18 0x7152753252b6b27352732173b57132a03270b3a5b17575a3b193a0739143537143717031
private theorem box27688_12_gram55_checked : box27688_12_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram55_run (by decide +kernel)

def box27688_12_gram53 : Tree 12 := .split 27 0x6185862161858621615252b6b3a575a3b573527386725371b3a9b3a575a3a973b573827321736372537140313270a387817343717031 1 7 (-87463589881359) box27688_12_gram54 box27688_12_gram55
private theorem box27688_12_gram53_checked : box27688_12_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram53_run box27688_12_gram53_left_eq box27688_12_gram53_right_eq box27688_12_gram54_checked box27688_12_gram55_checked

private def box27688_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram52_right.bind (run row27688Orientation.signs 19 0x218582752175527352b6b5a375a3b273827353713270b3a7a387b3a575a3b573817353717031))).map Grid.toRows)
private def box27688_12_gram56_run0 : Option (Grid 12) := box27688_12_gram56_run0Rows.map Grid.ofRows
private theorem box27688_12_gram56_run0_eq : (box27688_12_gram52_right.bind (run row27688Orientation.signs 19 0x218582752175527352b6b5a375a3b273827353713270b3a7a387b3a575a3b573817353717031)) = box27688_12_gram56_run0 := by decide +kernel

private theorem box27688_12_gram56_run : box27688_12_gram52_right.bind (run row27688Orientation.signs 19 0x218582752175527352b6b5a375a3b273827353713270b3a7a387b3a575a3b573817353717031) = box27688_12_gram56_run0 :=
  box27688_12_gram56_run0_eq

def box27688_12_gram56 : Tree 12 := .close 19 0x218582752175527352b6b5a375a3b273827353713270b3a7a387b3a575a3b573817353717031
private theorem box27688_12_gram56_checked : box27688_12_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram56_run (by decide +kernel)

def box27688_12_gram52 : Tree 12 := .split 2 0x75a38671 3 7 (54984673310496) box27688_12_gram53 box27688_12_gram56
private theorem box27688_12_gram52_checked : box27688_12_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram52_run box27688_12_gram52_left_eq box27688_12_gram52_right_eq box27688_12_gram53_checked box27688_12_gram56_checked

private theorem box27688_12_gram57_run : box27688_12_gram51_right.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram51_right :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram51_right

private def box27688_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram51_right 0 0 3 7 (54984673310496) false).map Grid.toRows)
private def box27688_12_gram57_left : Option (Grid 12) := box27688_12_gram57_leftRows.map Grid.ofRows
private theorem box27688_12_gram57_left_eq : splitChild? row27688Orientation.signs box27688_12_gram51_right 0 0 3 7 (54984673310496) false = box27688_12_gram57_left := by decide +kernel

private def box27688_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram51_right 0 0 3 7 (54984673310496) true).map Grid.toRows)
private def box27688_12_gram57_right : Option (Grid 12) := box27688_12_gram57_rightRows.map Grid.ofRows
private theorem box27688_12_gram57_right_eq : splitChild? row27688Orientation.signs box27688_12_gram51_right 0 0 3 7 (54984673310496) true = box27688_12_gram57_right := by decide +kernel

private def box27688_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram57_left.bind (run row27688Orientation.signs 32 0xb562b571b271b26152b6b1a521a5617575a3b193b573b2735273b562a152753253717621914052b621a5b375b573b273b56261527532b3a952b6b3a5b26575a3b573b273527391435371a940b3a943a752b6b3a575a390a3a973b573b273a273a1732173a073a471537140313270b3a9a387a187b37575a3a973817343717031))).map Grid.toRows)
private def box27688_12_gram58_run0 : Option (Grid 12) := box27688_12_gram58_run0Rows.map Grid.ofRows
private theorem box27688_12_gram58_run0_eq : (box27688_12_gram57_left.bind (run row27688Orientation.signs 32 0xb562b571b271b26152b6b1a521a5617575a3b193b573b2735273b562a152753253717621914052b621a5b375b573b273b56261527532b3a952b6b3a5b26575a3b573b273527391435371a940b3a943a752b6b3a575a390a3a973b573b273a273a1732173a073a471537140313270b3a9a387a187b37575a3a973817343717031)) = box27688_12_gram58_run0 := by decide +kernel

private def box27688_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram58_run0.bind (run row27688Orientation.signs 32 0xb562b571b271b26152b6b1a521a5617575a3b193b573b2735273b562a152753253717621914052b621a5b375b573b273b56261527532b3a952b6b3a5b26575a3))).map Grid.toRows)
private def box27688_12_gram58_run32 : Option (Grid 12) := box27688_12_gram58_run32Rows.map Grid.ofRows
private theorem box27688_12_gram58_run32_eq : (box27688_12_gram58_run0.bind (run row27688Orientation.signs 32 0xb562b571b271b26152b6b1a521a5617575a3b193b573b2735273b562a152753253717621914052b621a5b375b573b273b56261527532b3a952b6b3a5b26575a3)) = box27688_12_gram58_run32 := by decide +kernel

private theorem box27688_12_gram58_run : box27688_12_gram57_left.bind (run row27688Orientation.signs 64 0xb562b571b271b26152b6b1a521a5617575a3b193b573b2735273b562a152753253717621914052b621a5b375b573b273b56261527532b3a952b6b3a5b26575a3b573b273527391435371a940b3a943a752b6b3a575a390a3a973b573b273a273a1732173a073a471537140313270b3a9a387a187b37575a3a973817343717031) = box27688_12_gram58_run32 :=
  run_from_eq row27688Orientation.signs 32 32 0xb562b571b271b26152b6b1a521a5617575a3b193b573b2735273b562a152753253717621914052b621a5b375b573b273b56261527532b3a952b6b3a5b26575a3b573b273527391435371a940b3a943a752b6b3a575a390a3a973b573b273a273a1732173a073a471537140313270b3a9a387a187b37575a3a973817343717031 box27688_12_gram58_run0_eq (box27688_12_gram58_run32_eq)

def box27688_12_gram58 : Tree 12 := .close 64 0xb562b571b271b26152b6b1a521a5617575a3b193b573b2735273b562a152753253717621914052b621a5b375b573b273b56261527532b3a952b6b3a5b26575a3b573b273527391435371a940b3a943a752b6b3a575a390a3a973b573b273a273a1732173a073a471537140313270b3a9a387a187b37575a3a973817343717031
private theorem box27688_12_gram58_checked : box27688_12_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram58_run (by decide +kernel)

private def box27688_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram57_right.bind (run row27688Orientation.signs 15 0x7152753252b675a352a3b573b273a27321733270b3a7a387b37575a37031))).map Grid.toRows)
private def box27688_12_gram59_run0 : Option (Grid 12) := box27688_12_gram59_run0Rows.map Grid.ofRows
private theorem box27688_12_gram59_run0_eq : (box27688_12_gram57_right.bind (run row27688Orientation.signs 15 0x7152753252b675a352a3b573b273a27321733270b3a7a387b37575a37031)) = box27688_12_gram59_run0 := by decide +kernel

private theorem box27688_12_gram59_run : box27688_12_gram57_right.bind (run row27688Orientation.signs 15 0x7152753252b675a352a3b573b273a27321733270b3a7a387b37575a37031) = box27688_12_gram59_run0 :=
  box27688_12_gram59_run0_eq

def box27688_12_gram59 : Tree 12 := .close 15 0x7152753252b675a352a3b573b273a27321733270b3a7a387b37575a37031
private theorem box27688_12_gram59_checked : box27688_12_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram59_run (by decide +kernel)

def box27688_12_gram57 : Tree 12 := .split 0 0x0 3 7 (54984673310496) box27688_12_gram58 box27688_12_gram59
private theorem box27688_12_gram57_checked : box27688_12_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram57_run box27688_12_gram57_left_eq box27688_12_gram57_right_eq box27688_12_gram58_checked box27688_12_gram59_checked

def box27688_12_gram51 : Tree 12 := .split 3 0xa387a0877031 1 7 (-81929460027095) box27688_12_gram52 box27688_12_gram57
private theorem box27688_12_gram51_checked : box27688_12_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram51_run box27688_12_gram51_left_eq box27688_12_gram51_right_eq box27688_12_gram52_checked box27688_12_gram57_checked

def box27688_12_gram35 : Tree 12 := .split 0 0x0 3 7 (45519169368483) box27688_12_gram36 box27688_12_gram51
theorem box27688_12_gram35_checked : box27688_12_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram35_run box27688_12_gram35_left_eq box27688_12_gram35_right_eq box27688_12_gram36_checked box27688_12_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
