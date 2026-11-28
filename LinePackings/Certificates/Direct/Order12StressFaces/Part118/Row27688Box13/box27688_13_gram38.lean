module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_13_gram38_run : box27688_13_gram37_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram37_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram37_left

private def box27688_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram37_left 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27688_13_gram38_left : Option (Grid 12) := box27688_13_gram38_leftRows.map Grid.ofRows
private theorem box27688_13_gram38_left_eq : splitChild? row27688Orientation.signs box27688_13_gram37_left 0 0 1 7 (-82387224324217) false = box27688_13_gram38_left := by decide +kernel

private def box27688_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram37_left 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27688_13_gram38_right : Option (Grid 12) := box27688_13_gram38_rightRows.map Grid.ofRows
private theorem box27688_13_gram38_right_eq : splitChild? row27688Orientation.signs box27688_13_gram37_left 0 0 1 7 (-82387224324217) true = box27688_13_gram38_right := by decide +kernel

private def box27688_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram38_left.bind (run row27688Orientation.signs 2 0xb1a7a187))).map Grid.toRows)
private def box27688_13_gram39_run0 : Option (Grid 12) := box27688_13_gram39_run0Rows.map Grid.ofRows
private theorem box27688_13_gram39_run0_eq : (box27688_13_gram38_left.bind (run row27688Orientation.signs 2 0xb1a7a187)) = box27688_13_gram39_run0 := by decide +kernel

private theorem box27688_13_gram39_run : box27688_13_gram38_left.bind (run row27688Orientation.signs 2 0xb1a7a187) = box27688_13_gram39_run0 :=
  box27688_13_gram39_run0_eq

private def box27688_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram39_run0 0 0 3 7 (37110452018676) false).map Grid.toRows)
private def box27688_13_gram39_left : Option (Grid 12) := box27688_13_gram39_leftRows.map Grid.ofRows
private theorem box27688_13_gram39_left_eq : splitChild? row27688Orientation.signs box27688_13_gram39_run0 0 0 3 7 (37110452018676) false = box27688_13_gram39_left := by decide +kernel

private def box27688_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram39_run0 0 0 3 7 (37110452018676) true).map Grid.toRows)
private def box27688_13_gram39_right : Option (Grid 12) := box27688_13_gram39_rightRows.map Grid.ofRows
private theorem box27688_13_gram39_right_eq : splitChild? row27688Orientation.signs box27688_13_gram39_run0 0 0 3 7 (37110452018676) true = box27688_13_gram39_right := by decide +kernel

private def box27688_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram39_left.bind (run row27688Orientation.signs 13 0xb1a5b573b1737581b371b1a575a3b573a17375a1a387b0727031))).map Grid.toRows)
private def box27688_13_gram40_run0 : Option (Grid 12) := box27688_13_gram40_run0Rows.map Grid.ofRows
private theorem box27688_13_gram40_run0_eq : (box27688_13_gram39_left.bind (run row27688Orientation.signs 13 0xb1a5b573b1737581b371b1a575a3b573a17375a1a387b0727031)) = box27688_13_gram40_run0 := by decide +kernel

private theorem box27688_13_gram40_run : box27688_13_gram39_left.bind (run row27688Orientation.signs 13 0xb1a5b573b1737581b371b1a575a3b573a17375a1a387b0727031) = box27688_13_gram40_run0 :=
  box27688_13_gram40_run0_eq

private def box27688_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram40_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27688_13_gram40_left : Option (Grid 12) := box27688_13_gram40_leftRows.map Grid.ofRows
private theorem box27688_13_gram40_left_eq : splitChild? row27688Orientation.signs box27688_13_gram40_run0 0 0 1 7 (-87857717546406) false = box27688_13_gram40_left := by decide +kernel

private def box27688_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram40_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27688_13_gram40_right : Option (Grid 12) := box27688_13_gram40_rightRows.map Grid.ofRows
private theorem box27688_13_gram40_right_eq : splitChild? row27688Orientation.signs box27688_13_gram40_run0 0 0 1 7 (-87857717546406) true = box27688_13_gram40_right := by decide +kernel

private def box27688_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram40_left.bind (run row27688Orientation.signs 32 0x21baa28721a5a175b265b1935273753275a152a1b571b371537182713271752181a752b6b1a521a5b193b273a15275a1b571b37152b6b1a5b193b273a1527532b571b371752152b6b273b173b571b371b397b197b1a5b57197409140a287b193827352732173904375a1b37140313270a187a173914343717031))).map Grid.toRows)
private def box27688_13_gram41_run0 : Option (Grid 12) := box27688_13_gram41_run0Rows.map Grid.ofRows
private theorem box27688_13_gram41_run0_eq : (box27688_13_gram40_left.bind (run row27688Orientation.signs 32 0x21baa28721a5a175b265b1935273753275a152a1b571b371537182713271752181a752b6b1a521a5b193b273a15275a1b571b37152b6b1a5b193b273a1527532b571b371752152b6b273b173b571b371b397b197b1a5b57197409140a287b193827352732173904375a1b37140313270a187a173914343717031)) = box27688_13_gram41_run0 := by decide +kernel

private def box27688_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram41_run0.bind (run row27688Orientation.signs 29 0x21baa28721a5a175b265b1935273753275a152a1b571b371537182713271752181a752b6b1a521a5b193b273a15275a1b571b37152b6b1a5b193))).map Grid.toRows)
private def box27688_13_gram41_run32 : Option (Grid 12) := box27688_13_gram41_run32Rows.map Grid.ofRows
private theorem box27688_13_gram41_run32_eq : (box27688_13_gram41_run0.bind (run row27688Orientation.signs 29 0x21baa28721a5a175b265b1935273753275a152a1b571b371537182713271752181a752b6b1a521a5b193b273a15275a1b571b37152b6b1a5b193)) = box27688_13_gram41_run32 := by decide +kernel

private theorem box27688_13_gram41_run : box27688_13_gram40_left.bind (run row27688Orientation.signs 61 0x21baa28721a5a175b265b1935273753275a152a1b571b371537182713271752181a752b6b1a521a5b193b273a15275a1b571b37152b6b1a5b193b273a1527532b571b371752152b6b273b173b571b371b397b197b1a5b57197409140a287b193827352732173904375a1b37140313270a187a173914343717031) = box27688_13_gram41_run32 :=
  run_from_eq row27688Orientation.signs 32 29 0x21baa28721a5a175b265b1935273753275a152a1b571b371537182713271752181a752b6b1a521a5b193b273a15275a1b571b37152b6b1a5b193b273a1527532b571b371752152b6b273b173b571b371b397b197b1a5b57197409140a287b193827352732173904375a1b37140313270a187a173914343717031 box27688_13_gram41_run0_eq (box27688_13_gram41_run32_eq)

def box27688_13_gram41 : Tree 12 := .close 61 0x21baa28721a5a175b265b1935273753275a152a1b571b371537182713271752181a752b6b1a521a5b193b273a15275a1b571b37152b6b1a5b193b273a1527532b571b371752152b6b273b173b571b371b397b197b1a5b57197409140a287b193827352732173904375a1b37140313270a187a173914343717031
private theorem box27688_13_gram41_checked : box27688_13_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram41_run (by decide +kernel)

private def box27688_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram40_right.bind (run row27688Orientation.signs 32 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571b371b397b197b394527353719741b49097409140a287b1a582732173b073904375a1b571b37140313270a187b1a5b493b193a17381739143b571b37143717031))).map Grid.toRows)
private def box27688_13_gram42_run0 : Option (Grid 12) := box27688_13_gram42_run0Rows.map Grid.ofRows
private theorem box27688_13_gram42_run0_eq : (box27688_13_gram40_right.bind (run row27688Orientation.signs 32 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571b371b397b197b394527353719741b49097409140a287b1a582732173b073904375a1b571b37140313270a187b1a5b493b193a17381739143b571b37143717031)) = box27688_13_gram42_run0 := by decide +kernel

private def box27688_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram42_run0.bind (run row27688Orientation.signs 32 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571))).map Grid.toRows)
private def box27688_13_gram42_run32 : Option (Grid 12) := box27688_13_gram42_run32Rows.map Grid.ofRows
private theorem box27688_13_gram42_run32_eq : (box27688_13_gram42_run0.bind (run row27688Orientation.signs 32 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571)) = box27688_13_gram42_run32 := by decide +kernel

private def box27688_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram42_run32.bind (run row27688Orientation.signs 32 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571))).map Grid.toRows)
private def box27688_13_gram42_run64 : Option (Grid 12) := box27688_13_gram42_run64Rows.map Grid.ofRows
private theorem box27688_13_gram42_run64_eq : (box27688_13_gram42_run32.bind (run row27688Orientation.signs 32 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571)) = box27688_13_gram42_run64 := by decide +kernel

private def box27688_13_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram42_run64.bind (run row27688Orientation.signs 22 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5))).map Grid.toRows)
private def box27688_13_gram42_run96 : Option (Grid 12) := box27688_13_gram42_run96Rows.map Grid.ofRows
private theorem box27688_13_gram42_run96_eq : (box27688_13_gram42_run64.bind (run row27688Orientation.signs 22 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5)) = box27688_13_gram42_run96 := by decide +kernel

private theorem box27688_13_gram42_run : box27688_13_gram40_right.bind (run row27688Orientation.signs 118 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571b371b397b197b394527353719741b49097409140a287b1a582732173b073904375a1b571b37140313270a187b1a5b493b193a17381739143b571b37143717031) = box27688_13_gram42_run96 :=
  run_from_eq row27688Orientation.signs 32 86 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571b371b397b197b394527353719741b49097409140a287b1a582732173b073904375a1b571b37140313270a187b1a5b493b193a17381739143b571b37143717031 box27688_13_gram42_run0_eq (run_from_eq row27688Orientation.signs 32 54 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571 box27688_13_gram42_run32_eq (run_from_eq row27688Orientation.signs 32 22 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571 box27688_13_gram42_run64_eq (box27688_13_gram42_run96_eq)))

private def box27688_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram42_run96 0 0 3 7 (32396372060502) false).map Grid.toRows)
private def box27688_13_gram42_left : Option (Grid 12) := box27688_13_gram42_leftRows.map Grid.ofRows
private theorem box27688_13_gram42_left_eq : splitChild? row27688Orientation.signs box27688_13_gram42_run96 0 0 3 7 (32396372060502) false = box27688_13_gram42_left := by decide +kernel

private def box27688_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram42_run96 0 0 3 7 (32396372060502) true).map Grid.toRows)
private def box27688_13_gram42_right : Option (Grid 12) := box27688_13_gram42_rightRows.map Grid.ofRows
private theorem box27688_13_gram42_right_eq : splitChild? row27688Orientation.signs box27688_13_gram42_run96 0 0 3 7 (32396372060502) true = box27688_13_gram42_right := by decide +kernel

private def box27688_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram42_left.bind (run row27688Orientation.signs 4 0xb562b2a1b571b721))).map Grid.toRows)
private def box27688_13_gram43_run0 : Option (Grid 12) := box27688_13_gram43_run0Rows.map Grid.ofRows
private theorem box27688_13_gram43_run0_eq : (box27688_13_gram42_left.bind (run row27688Orientation.signs 4 0xb562b2a1b571b721)) = box27688_13_gram43_run0 := by decide +kernel

private theorem box27688_13_gram43_run : box27688_13_gram42_left.bind (run row27688Orientation.signs 4 0xb562b2a1b571b721) = box27688_13_gram43_run0 :=
  box27688_13_gram43_run0_eq

def box27688_13_gram43 : Tree 12 := .close 4 0xb562b2a1b571b721
private theorem box27688_13_gram43_checked : box27688_13_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram43_run (by decide +kernel)

private def box27688_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram42_right.bind (run row27688Orientation.signs 4 0xb562b2a1b571b721))).map Grid.toRows)
private def box27688_13_gram44_run0 : Option (Grid 12) := box27688_13_gram44_run0Rows.map Grid.ofRows
private theorem box27688_13_gram44_run0_eq : (box27688_13_gram42_right.bind (run row27688Orientation.signs 4 0xb562b2a1b571b721)) = box27688_13_gram44_run0 := by decide +kernel

private theorem box27688_13_gram44_run : box27688_13_gram42_right.bind (run row27688Orientation.signs 4 0xb562b2a1b571b721) = box27688_13_gram44_run0 :=
  box27688_13_gram44_run0_eq

def box27688_13_gram44 : Tree 12 := .close 4 0xb562b2a1b571b721
private theorem box27688_13_gram44_checked : box27688_13_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram44_run (by decide +kernel)

def box27688_13_gram42 : Tree 12 := .split 118 0xa28752b6b1a521a5a175b265b193b27352738253b5a2753275a1b571b3715371827185a7a28752b6b1a521a5a175b265b193b2735273753275a1b571b3715371827152b6b1a521a5a175b193b2735273753275a1b571b371537152b6b1a5a175b193b2735273753275a1b571b371537152b6b1a5a17552737532b571537152b652737532b571537152b6b193b27352737532b571b371537152b6b193b2737532b571b37152b6b193b273b571b371b397b197b394527353719741b49097409140a287b1a582732173b073904375a1b571b37140313270a187b1a5b493b193a17381739143b571b37143717031 3 7 (32396372060502) box27688_13_gram43 box27688_13_gram44
private theorem box27688_13_gram42_checked : box27688_13_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram42_run box27688_13_gram42_left_eq box27688_13_gram42_right_eq box27688_13_gram43_checked box27688_13_gram44_checked

def box27688_13_gram40 : Tree 12 := .split 13 0xb1a5b573b1737581b371b1a575a3b573a17375a1a387b0727031 1 7 (-87857717546406) box27688_13_gram41 box27688_13_gram42
private theorem box27688_13_gram40_checked : box27688_13_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram40_run box27688_13_gram40_left_eq box27688_13_gram40_right_eq box27688_13_gram41_checked box27688_13_gram42_checked

private def box27688_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram39_right.bind (run row27688Orientation.signs 8 0xb3a9b5a7b37575a3a9734031a3874371))).map Grid.toRows)
private def box27688_13_gram45_run0 : Option (Grid 12) := box27688_13_gram45_run0Rows.map Grid.ofRows
private theorem box27688_13_gram45_run0_eq : (box27688_13_gram39_right.bind (run row27688Orientation.signs 8 0xb3a9b5a7b37575a3a9734031a3874371)) = box27688_13_gram45_run0 := by decide +kernel

private theorem box27688_13_gram45_run : box27688_13_gram39_right.bind (run row27688Orientation.signs 8 0xb3a9b5a7b37575a3a9734031a3874371) = box27688_13_gram45_run0 :=
  box27688_13_gram45_run0_eq

private def box27688_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram45_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27688_13_gram45_left : Option (Grid 12) := box27688_13_gram45_leftRows.map Grid.ofRows
private theorem box27688_13_gram45_left_eq : splitChild? row27688Orientation.signs box27688_13_gram45_run0 0 0 1 7 (-87857717546406) false = box27688_13_gram45_left := by decide +kernel

private def box27688_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram45_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27688_13_gram45_right : Option (Grid 12) := box27688_13_gram45_rightRows.map Grid.ofRows
private theorem box27688_13_gram45_right_eq : splitChild? row27688Orientation.signs box27688_13_gram45_run0 0 0 1 7 (-87857717546406) true = box27688_13_gram45_right := by decide +kernel

private def box27688_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram45_left.bind (run row27688Orientation.signs 16 0x71a3a15252b6b573b2735273b397b3a5a273217332709740a173904343717031))).map Grid.toRows)
private def box27688_13_gram46_run0 : Option (Grid 12) := box27688_13_gram46_run0Rows.map Grid.ofRows
private theorem box27688_13_gram46_run0_eq : (box27688_13_gram45_left.bind (run row27688Orientation.signs 16 0x71a3a15252b6b573b2735273b397b3a5a273217332709740a173904343717031)) = box27688_13_gram46_run0 := by decide +kernel

private theorem box27688_13_gram46_run : box27688_13_gram45_left.bind (run row27688Orientation.signs 16 0x71a3a15252b6b573b2735273b397b3a5a273217332709740a173904343717031) = box27688_13_gram46_run0 :=
  box27688_13_gram46_run0_eq

def box27688_13_gram46 : Tree 12 := .close 16 0x71a3a15252b6b573b2735273b397b3a5a273217332709740a173904343717031
private theorem box27688_13_gram46_checked : box27688_13_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram46_run (by decide +kernel)

private def box27688_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram45_right.bind (run row27688Orientation.signs 32 0x71a3a352a1525371752152b6b573b2735273b371b397b1a575a3b193b573b371537197409140b397b197b1a575a3a27321739043b5715371403132709740a187b1a575a3b193a173817391439043537143717031))).map Grid.toRows)
private def box27688_13_gram47_run0 : Option (Grid 12) := box27688_13_gram47_run0Rows.map Grid.ofRows
private theorem box27688_13_gram47_run0_eq : (box27688_13_gram45_right.bind (run row27688Orientation.signs 32 0x71a3a352a1525371752152b6b573b2735273b371b397b1a575a3b193b573b371537197409140b397b197b1a575a3a27321739043b5715371403132709740a187b1a575a3b193a173817391439043537143717031)) = box27688_13_gram47_run0 := by decide +kernel

private def box27688_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram47_run0.bind (run row27688Orientation.signs 10 0x71a3a352a1525371752152b6b573b2735273b371))).map Grid.toRows)
private def box27688_13_gram47_run32 : Option (Grid 12) := box27688_13_gram47_run32Rows.map Grid.ofRows
private theorem box27688_13_gram47_run32_eq : (box27688_13_gram47_run0.bind (run row27688Orientation.signs 10 0x71a3a352a1525371752152b6b573b2735273b371)) = box27688_13_gram47_run32 := by decide +kernel

private theorem box27688_13_gram47_run : box27688_13_gram45_right.bind (run row27688Orientation.signs 42 0x71a3a352a1525371752152b6b573b2735273b371b397b1a575a3b193b573b371537197409140b397b197b1a575a3a27321739043b5715371403132709740a187b1a575a3b193a173817391439043537143717031) = box27688_13_gram47_run32 :=
  run_from_eq row27688Orientation.signs 32 10 0x71a3a352a1525371752152b6b573b2735273b371b397b1a575a3b193b573b371537197409140b397b197b1a575a3a27321739043b5715371403132709740a187b1a575a3b193a173817391439043537143717031 box27688_13_gram47_run0_eq (box27688_13_gram47_run32_eq)

def box27688_13_gram47 : Tree 12 := .close 42 0x71a3a352a1525371752152b6b573b2735273b371b397b1a575a3b193b573b371537197409140b397b197b1a575a3a27321739043b5715371403132709740a187b1a575a3b193a173817391439043537143717031
private theorem box27688_13_gram47_checked : box27688_13_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram47_run (by decide +kernel)

def box27688_13_gram45 : Tree 12 := .split 8 0xb3a9b5a7b37575a3a9734031a3874371 1 7 (-87857717546406) box27688_13_gram46 box27688_13_gram47
private theorem box27688_13_gram45_checked : box27688_13_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram45_run box27688_13_gram45_left_eq box27688_13_gram45_right_eq box27688_13_gram46_checked box27688_13_gram47_checked

def box27688_13_gram39 : Tree 12 := .split 2 0xb1a7a187 3 7 (37110452018676) box27688_13_gram40 box27688_13_gram45
private theorem box27688_13_gram39_checked : box27688_13_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram39_run box27688_13_gram39_left_eq box27688_13_gram39_right_eq box27688_13_gram40_checked box27688_13_gram45_checked

private def box27688_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram38_right.bind (run row27688Orientation.signs 9 0x43a7b0a2a471a371b1a7a187a08775417031))).map Grid.toRows)
private def box27688_13_gram48_run0 : Option (Grid 12) := box27688_13_gram48_run0Rows.map Grid.ofRows
private theorem box27688_13_gram48_run0_eq : (box27688_13_gram38_right.bind (run row27688Orientation.signs 9 0x43a7b0a2a471a371b1a7a187a08775417031)) = box27688_13_gram48_run0 := by decide +kernel

private theorem box27688_13_gram48_run : box27688_13_gram38_right.bind (run row27688Orientation.signs 9 0x43a7b0a2a471a371b1a7a187a08775417031) = box27688_13_gram48_run0 :=
  box27688_13_gram48_run0_eq

private def box27688_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram48_run0 0 0 3 7 (37110452018676) false).map Grid.toRows)
private def box27688_13_gram48_left : Option (Grid 12) := box27688_13_gram48_leftRows.map Grid.ofRows
private theorem box27688_13_gram48_left_eq : splitChild? row27688Orientation.signs box27688_13_gram48_run0 0 0 3 7 (37110452018676) false = box27688_13_gram48_left := by decide +kernel

private def box27688_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram48_run0 0 0 3 7 (37110452018676) true).map Grid.toRows)
private def box27688_13_gram48_right : Option (Grid 12) := box27688_13_gram48_rightRows.map Grid.ofRows
private theorem box27688_13_gram48_right_eq : splitChild? row27688Orientation.signs box27688_13_gram48_run0 0 0 3 7 (37110452018676) true = box27688_13_gram48_right := by decide +kernel

private def box27688_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram48_left.bind (run row27688Orientation.signs 14 0xb1a5b571b173a17375814031a387b1a575a3b573a1738173a3714371))).map Grid.toRows)
private def box27688_13_gram49_run0 : Option (Grid 12) := box27688_13_gram49_run0Rows.map Grid.ofRows
private theorem box27688_13_gram49_run0_eq : (box27688_13_gram48_left.bind (run row27688Orientation.signs 14 0xb1a5b571b173a17375814031a387b1a575a3b573a1738173a3714371)) = box27688_13_gram49_run0 := by decide +kernel

private theorem box27688_13_gram49_run : box27688_13_gram48_left.bind (run row27688Orientation.signs 14 0xb1a5b571b173a17375814031a387b1a575a3b573a1738173a3714371) = box27688_13_gram49_run0 :=
  box27688_13_gram49_run0_eq

private def box27688_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram49_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27688_13_gram49_left : Option (Grid 12) := box27688_13_gram49_leftRows.map Grid.ofRows
private theorem box27688_13_gram49_left_eq : splitChild? row27688Orientation.signs box27688_13_gram49_run0 0 0 1 7 (-76916731102028) false = box27688_13_gram49_left := by decide +kernel

private def box27688_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram49_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27688_13_gram49_right : Option (Grid 12) := box27688_13_gram49_rightRows.map Grid.ofRows
private theorem box27688_13_gram49_right_eq : splitChild? row27688Orientation.signs box27688_13_gram49_run0 0 0 1 7 (-76916731102028) true = box27688_13_gram49_right := by decide +kernel

private def box27688_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram49_left.bind (run row27688Orientation.signs 32 0xb394b193b073b490b394b073b371b490b193b073b371b394b193b490b394b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b394b073904375a1b571b3714031b490a187b1a5b493b193a1738173b07391439043b37143717031))).map Grid.toRows)
private def box27688_13_gram50_run0 : Option (Grid 12) := box27688_13_gram50_run0Rows.map Grid.ofRows
private theorem box27688_13_gram50_run0_eq : (box27688_13_gram49_left.bind (run row27688Orientation.signs 32 0xb394b193b073b490b394b073b371b490b193b073b371b394b193b490b394b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b394b073904375a1b571b3714031b490a187b1a5b493b193a1738173b07391439043b37143717031)) = box27688_13_gram50_run0 := by decide +kernel

private def box27688_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram50_run0.bind (run row27688Orientation.signs 19 0xb394b193b073b490b394b073b371b490b193b073b371b394b193b490b394b073b371b490b394))).map Grid.toRows)
private def box27688_13_gram50_run32 : Option (Grid 12) := box27688_13_gram50_run32Rows.map Grid.ofRows
private theorem box27688_13_gram50_run32_eq : (box27688_13_gram50_run0.bind (run row27688Orientation.signs 19 0xb394b193b073b490b394b073b371b490b193b073b371b394b193b490b394b073b371b490b394)) = box27688_13_gram50_run32 := by decide +kernel

private theorem box27688_13_gram50_run : box27688_13_gram49_left.bind (run row27688Orientation.signs 51 0xb394b193b073b490b394b073b371b490b193b073b371b394b193b490b394b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b394b073904375a1b571b3714031b490a187b1a5b493b193a1738173b07391439043b37143717031) = box27688_13_gram50_run32 :=
  run_from_eq row27688Orientation.signs 32 19 0xb394b193b073b490b394b073b371b490b193b073b371b394b193b490b394b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b394b073904375a1b571b3714031b490a187b1a5b493b193a1738173b07391439043b37143717031 box27688_13_gram50_run0_eq (box27688_13_gram50_run32_eq)

private def box27688_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram50_run32 0 0 3 7 (32396372060502) false).map Grid.toRows)
private def box27688_13_gram50_left : Option (Grid 12) := box27688_13_gram50_leftRows.map Grid.ofRows
private theorem box27688_13_gram50_left_eq : splitChild? row27688Orientation.signs box27688_13_gram50_run32 0 0 3 7 (32396372060502) false = box27688_13_gram50_left := by decide +kernel

private def box27688_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram50_run32 0 0 3 7 (32396372060502) true).map Grid.toRows)
private def box27688_13_gram50_right : Option (Grid 12) := box27688_13_gram50_rightRows.map Grid.ofRows
private theorem box27688_13_gram50_right_eq : splitChild? row27688Orientation.signs box27688_13_gram50_run32 0 0 3 7 (32396372060502) true = box27688_13_gram50_right := by decide +kernel

private def box27688_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram50_left.bind (run row27688Orientation.signs 32 0x52b6b2735273b56275a1b571b371537152b6b1a5b265b394b193b2735273a173753275a1b571b3715371b49032709140a387a18752b6b1a5b394b193b2735273a1738173b07391439043b571b37143717031b4903270))).map Grid.toRows)
private def box27688_13_gram51_run0 : Option (Grid 12) := box27688_13_gram51_run0Rows.map Grid.ofRows
private theorem box27688_13_gram51_run0_eq : (box27688_13_gram50_left.bind (run row27688Orientation.signs 32 0x52b6b2735273b56275a1b571b371537152b6b1a5b265b394b193b2735273a173753275a1b571b3715371b49032709140a387a18752b6b1a5b394b193b2735273a1738173b07391439043b571b37143717031b4903270)) = box27688_13_gram51_run0 := by decide +kernel

private def box27688_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram51_run0.bind (run row27688Orientation.signs 11 0x52b6b2735273b56275a1b571b371537152b6b1a5b265))).map Grid.toRows)
private def box27688_13_gram51_run32 : Option (Grid 12) := box27688_13_gram51_run32Rows.map Grid.ofRows
private theorem box27688_13_gram51_run32_eq : (box27688_13_gram51_run0.bind (run row27688Orientation.signs 11 0x52b6b2735273b56275a1b571b371537152b6b1a5b265)) = box27688_13_gram51_run32 := by decide +kernel

private theorem box27688_13_gram51_run : box27688_13_gram50_left.bind (run row27688Orientation.signs 43 0x52b6b2735273b56275a1b571b371537152b6b1a5b265b394b193b2735273a173753275a1b571b3715371b49032709140a387a18752b6b1a5b394b193b2735273a1738173b07391439043b571b37143717031b4903270) = box27688_13_gram51_run32 :=
  run_from_eq row27688Orientation.signs 32 11 0x52b6b2735273b56275a1b571b371537152b6b1a5b265b394b193b2735273a173753275a1b571b3715371b49032709140a387a18752b6b1a5b394b193b2735273a1738173b07391439043b571b37143717031b4903270 box27688_13_gram51_run0_eq (box27688_13_gram51_run32_eq)

def box27688_13_gram51 : Tree 12 := .close 43 0x52b6b2735273b56275a1b571b371537152b6b1a5b265b394b193b2735273a173753275a1b571b3715371b49032709140a387a18752b6b1a5b394b193b2735273a1738173b07391439043b571b37143717031b4903270
private theorem box27688_13_gram51_checked : box27688_13_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram51_run (by decide +kernel)

private def box27688_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram50_right.bind (run row27688Orientation.signs 32 0x725152b621a575a3b273b562b571b3715371528752b6b1a5b265b39475a352a3b193b273a2738273a17321737532b571b371b49032709140a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270))).map Grid.toRows)
private def box27688_13_gram52_run0 : Option (Grid 12) := box27688_13_gram52_run0Rows.map Grid.ofRows
private theorem box27688_13_gram52_run0_eq : (box27688_13_gram50_right.bind (run row27688Orientation.signs 32 0x725152b621a575a3b273b562b571b3715371528752b6b1a5b265b39475a352a3b193b273a2738273a17321737532b571b371b49032709140a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270)) = box27688_13_gram52_run0 := by decide +kernel

private def box27688_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram52_run0.bind (run row27688Orientation.signs 13 0x725152b621a575a3b273b562b571b3715371528752b6b1a5b265))).map Grid.toRows)
private def box27688_13_gram52_run32 : Option (Grid 12) := box27688_13_gram52_run32Rows.map Grid.ofRows
private theorem box27688_13_gram52_run32_eq : (box27688_13_gram52_run0.bind (run row27688Orientation.signs 13 0x725152b621a575a3b273b562b571b3715371528752b6b1a5b265)) = box27688_13_gram52_run32 := by decide +kernel

private theorem box27688_13_gram52_run : box27688_13_gram50_right.bind (run row27688Orientation.signs 45 0x725152b621a575a3b273b562b571b3715371528752b6b1a5b265b39475a352a3b193b273a2738273a17321737532b571b371b49032709140a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270) = box27688_13_gram52_run32 :=
  run_from_eq row27688Orientation.signs 32 13 0x725152b621a575a3b273b562b571b3715371528752b6b1a5b265b39475a352a3b193b273a2738273a17321737532b571b371b49032709140a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270 box27688_13_gram52_run0_eq (box27688_13_gram52_run32_eq)

def box27688_13_gram52 : Tree 12 := .close 45 0x725152b621a575a3b273b562b571b3715371528752b6b1a5b265b39475a352a3b193b273a2738273a17321737532b571b371b49032709140a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270
private theorem box27688_13_gram52_checked : box27688_13_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram52_run (by decide +kernel)

def box27688_13_gram50 : Tree 12 := .split 51 0xb394b193b073b490b394b073b371b490b193b073b371b394b193b490b394b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b394b073904375a1b571b3714031b490a187b1a5b493b193a1738173b07391439043b37143717031 3 7 (32396372060502) box27688_13_gram51 box27688_13_gram52
private theorem box27688_13_gram50_checked : box27688_13_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram50_run box27688_13_gram50_left_eq box27688_13_gram50_right_eq box27688_13_gram51_checked box27688_13_gram52_checked

private def box27688_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram49_right.bind (run row27688Orientation.signs 32 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b1935273b073b3715371b4909140b1a5b394b194b073904375a1b371a3714031b4903270a187b1a5b193a1738173b07391439043b571b37143717031))).map Grid.toRows)
private def box27688_13_gram53_run0 : Option (Grid 12) := box27688_13_gram53_run0Rows.map Grid.ofRows
private theorem box27688_13_gram53_run0_eq : (box27688_13_gram49_right.bind (run row27688Orientation.signs 32 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b1935273b073b3715371b4909140b1a5b394b194b073904375a1b371a3714031b4903270a187b1a5b193a1738173b07391439043b571b37143717031)) = box27688_13_gram53_run0 := by decide +kernel

private def box27688_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram53_run0.bind (run row27688Orientation.signs 32 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371))).map Grid.toRows)
private def box27688_13_gram53_run32 : Option (Grid 12) := box27688_13_gram53_run32Rows.map Grid.ofRows
private theorem box27688_13_gram53_run32_eq : (box27688_13_gram53_run0.bind (run row27688Orientation.signs 32 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371)) = box27688_13_gram53_run32 := by decide +kernel

private def box27688_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram53_run32.bind (run row27688Orientation.signs 18 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193))).map Grid.toRows)
private def box27688_13_gram53_run64 : Option (Grid 12) := box27688_13_gram53_run64Rows.map Grid.ofRows
private theorem box27688_13_gram53_run64_eq : (box27688_13_gram53_run32.bind (run row27688Orientation.signs 18 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193)) = box27688_13_gram53_run64 := by decide +kernel

private theorem box27688_13_gram53_run : box27688_13_gram49_right.bind (run row27688Orientation.signs 82 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b1935273b073b3715371b4909140b1a5b394b194b073904375a1b371a3714031b4903270a187b1a5b193a1738173b07391439043b571b37143717031) = box27688_13_gram53_run64 :=
  run_from_eq row27688Orientation.signs 32 50 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b1935273b073b3715371b4909140b1a5b394b194b073904375a1b371a3714031b4903270a187b1a5b193a1738173b07391439043b571b37143717031 box27688_13_gram53_run0_eq (run_from_eq row27688Orientation.signs 32 18 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371 box27688_13_gram53_run32_eq (box27688_13_gram53_run64_eq))

def box27688_13_gram53 : Tree 12 := .close 82 0x735275a1537152b6a175b2735273753275a1b571b371537152b6b1a5a175b39475a3b193b27352737532b5715371b49052b6b394b193b273b0737532b571b3715371b49052b6b394b193b273b0737532b571b371b49052b6b394b193b273b073b571b371b490b394b1935273b073b3715371b4909140b1a5b394b194b073904375a1b371a3714031b4903270a187b1a5b193a1738173b07391439043b571b37143717031
private theorem box27688_13_gram53_checked : box27688_13_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram53_run (by decide +kernel)

def box27688_13_gram49 : Tree 12 := .split 14 0xb1a5b571b173a17375814031a387b1a575a3b573a1738173a3714371 1 7 (-76916731102028) box27688_13_gram50 box27688_13_gram53
private theorem box27688_13_gram49_checked : box27688_13_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram49_run box27688_13_gram49_left_eq box27688_13_gram49_right_eq box27688_13_gram50_checked box27688_13_gram53_checked

private def box27688_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram48_right.bind (run row27688Orientation.signs 17 0xb3a9b1a575a3b193b5735371a940a471b37575a3a173a0734031a387914343717031))).map Grid.toRows)
private def box27688_13_gram54_run0 : Option (Grid 12) := box27688_13_gram54_run0Rows.map Grid.ofRows
private theorem box27688_13_gram54_run0_eq : (box27688_13_gram48_right.bind (run row27688Orientation.signs 17 0xb3a9b1a575a3b193b5735371a940a471b37575a3a173a0734031a387914343717031)) = box27688_13_gram54_run0 := by decide +kernel

private theorem box27688_13_gram54_run : box27688_13_gram48_right.bind (run row27688Orientation.signs 17 0xb3a9b1a575a3b193b5735371a940a471b37575a3a173a0734031a387914343717031) = box27688_13_gram54_run0 :=
  box27688_13_gram54_run0_eq

private def box27688_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram54_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27688_13_gram54_left : Option (Grid 12) := box27688_13_gram54_leftRows.map Grid.ofRows
private theorem box27688_13_gram54_left_eq : splitChild? row27688Orientation.signs box27688_13_gram54_run0 0 0 1 7 (-76916731102028) false = box27688_13_gram54_left := by decide +kernel

private def box27688_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram54_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27688_13_gram54_right : Option (Grid 12) := box27688_13_gram54_rightRows.map Grid.ofRows
private theorem box27688_13_gram54_right_eq : splitChild? row27688Orientation.signs box27688_13_gram54_run0 0 0 1 7 (-76916731102028) true = box27688_13_gram54_right := by decide +kernel

private def box27688_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram54_left.bind (run row27688Orientation.signs 32 0xb741b490b176b07661a5b193a673b07363726072763276b1b37163b7b376b1766375617576327532537163b952b69673b273635275329671b371762152b66152b57152b6b1a575a3b193b2735273b571b3715371b397b1a575a3b1939740914021739043637240313270a187b3a5a173817391436371537143717031))).map Grid.toRows)
private def box27688_13_gram55_run0 : Option (Grid 12) := box27688_13_gram55_run0Rows.map Grid.ofRows
private theorem box27688_13_gram55_run0_eq : (box27688_13_gram54_left.bind (run row27688Orientation.signs 32 0xb741b490b176b07661a5b193a673b07363726072763276b1b37163b7b376b1766375617576327532537163b952b69673b273635275329671b371762152b66152b57152b6b1a575a3b193b2735273b571b3715371b397b1a575a3b1939740914021739043637240313270a187b3a5a173817391436371537143717031)) = box27688_13_gram55_run0 := by decide +kernel

private def box27688_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram55_run0.bind (run row27688Orientation.signs 30 0xb741b490b176b07661a5b193a673b07363726072763276b1b37163b7b376b1766375617576327532537163b952b69673b273635275329671b3717621))).map Grid.toRows)
private def box27688_13_gram55_run32 : Option (Grid 12) := box27688_13_gram55_run32Rows.map Grid.ofRows
private theorem box27688_13_gram55_run32_eq : (box27688_13_gram55_run0.bind (run row27688Orientation.signs 30 0xb741b490b176b07661a5b193a673b07363726072763276b1b37163b7b376b1766375617576327532537163b952b69673b273635275329671b3717621)) = box27688_13_gram55_run32 := by decide +kernel

private theorem box27688_13_gram55_run : box27688_13_gram54_left.bind (run row27688Orientation.signs 62 0xb741b490b176b07661a5b193a673b07363726072763276b1b37163b7b376b1766375617576327532537163b952b69673b273635275329671b371762152b66152b57152b6b1a575a3b193b2735273b571b3715371b397b1a575a3b1939740914021739043637240313270a187b3a5a173817391436371537143717031) = box27688_13_gram55_run32 :=
  run_from_eq row27688Orientation.signs 32 30 0xb741b490b176b07661a5b193a673b07363726072763276b1b37163b7b376b1766375617576327532537163b952b69673b273635275329671b371762152b66152b57152b6b1a575a3b193b2735273b571b3715371b397b1a575a3b1939740914021739043637240313270a187b3a5a173817391436371537143717031 box27688_13_gram55_run0_eq (box27688_13_gram55_run32_eq)

def box27688_13_gram55 : Tree 12 := .close 62 0xb741b490b176b07661a5b193a673b07363726072763276b1b37163b7b376b1766375617576327532537163b952b69673b273635275329671b371762152b66152b57152b6b1a575a3b193b2735273b571b3715371b397b1a575a3b1939740914021739043637240313270a187b3a5a173817391436371537143717031
private theorem box27688_13_gram55_checked : box27688_13_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram55_run (by decide +kernel)

private def box27688_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram54_right.bind (run row27688Orientation.signs 32 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140b3a952b6b1a575a3b193b273a273527321739043b571a471b371537140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031))).map Grid.toRows)
private def box27688_13_gram56_run0 : Option (Grid 12) := box27688_13_gram56_run0Rows.map Grid.ofRows
private theorem box27688_13_gram56_run0_eq : (box27688_13_gram54_right.bind (run row27688Orientation.signs 32 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140b3a952b6b1a575a3b193b273a273527321739043b571a471b371537140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031)) = box27688_13_gram56_run0 := by decide +kernel

private def box27688_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram56_run0.bind (run row27688Orientation.signs 32 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140))).map Grid.toRows)
private def box27688_13_gram56_run32 : Option (Grid 12) := box27688_13_gram56_run32Rows.map Grid.ofRows
private theorem box27688_13_gram56_run32_eq : (box27688_13_gram56_run0.bind (run row27688Orientation.signs 32 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140)) = box27688_13_gram56_run32 := by decide +kernel

private def box27688_13_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram56_run32.bind (run row27688Orientation.signs 5 0x10636372607276b163b7))).map Grid.toRows)
private def box27688_13_gram56_run64 : Option (Grid 12) := box27688_13_gram56_run64Rows.map Grid.ofRows
private theorem box27688_13_gram56_run64_eq : (box27688_13_gram56_run32.bind (run row27688Orientation.signs 5 0x10636372607276b163b7)) = box27688_13_gram56_run64 := by decide +kernel

private theorem box27688_13_gram56_run : box27688_13_gram54_right.bind (run row27688Orientation.signs 69 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140b3a952b6b1a575a3b193b273a273527321739043b571a471b371537140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031) = box27688_13_gram56_run64 :=
  run_from_eq row27688Orientation.signs 32 37 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140b3a952b6b1a575a3b193b273a273527321739043b571a471b371537140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031 box27688_13_gram56_run0_eq (run_from_eq row27688Orientation.signs 32 5 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140 box27688_13_gram56_run32_eq (box27688_13_gram56_run64_eq))

def box27688_13_gram56 : Tree 12 := .close 69 0x10636372607276b163b7b376b1766175635276327532537163b952b6b193b273965275329671b5719571b3717621b3a952b692a3b193b27352736152b571b371974192a0a94097409140b3a952b6b1a575a3b193b273a273527321739043b571a471b371537140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031
private theorem box27688_13_gram56_checked : box27688_13_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram56_run (by decide +kernel)

def box27688_13_gram54 : Tree 12 := .split 17 0xb3a9b1a575a3b193b5735371a940a471b37575a3a173a0734031a387914343717031 1 7 (-76916731102028) box27688_13_gram55 box27688_13_gram56
private theorem box27688_13_gram54_checked : box27688_13_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram54_run box27688_13_gram54_left_eq box27688_13_gram54_right_eq box27688_13_gram55_checked box27688_13_gram56_checked

def box27688_13_gram48 : Tree 12 := .split 9 0x43a7b0a2a471a371b1a7a187a08775417031 3 7 (37110452018676) box27688_13_gram49 box27688_13_gram54
private theorem box27688_13_gram48_checked : box27688_13_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram48_run box27688_13_gram48_left_eq box27688_13_gram48_right_eq box27688_13_gram49_checked box27688_13_gram54_checked

def box27688_13_gram38 : Tree 12 := .split 0 0x0 1 7 (-82387224324217) box27688_13_gram39 box27688_13_gram48
theorem box27688_13_gram38_checked : box27688_13_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram38_run box27688_13_gram38_left_eq box27688_13_gram38_right_eq box27688_13_gram39_checked box27688_13_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
