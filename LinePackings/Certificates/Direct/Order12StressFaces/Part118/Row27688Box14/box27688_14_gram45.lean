module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram44_left.bind (run row27688Orientation.signs 4 0x97b443a7a471a187))).map Grid.toRows)
private def box27688_14_gram45_run0 : Option (Grid 12) := box27688_14_gram45_run0Rows.map Grid.ofRows
private theorem box27688_14_gram45_run0_eq : (box27688_14_gram44_left.bind (run row27688Orientation.signs 4 0x97b443a7a471a187)) = box27688_14_gram45_run0 := by decide +kernel

private theorem box27688_14_gram45_run : box27688_14_gram44_left.bind (run row27688Orientation.signs 4 0x97b443a7a471a187) = box27688_14_gram45_run0 :=
  box27688_14_gram45_run0_eq

private def box27688_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram45_run0 0 0 3 7 (38169079917459) false).map Grid.toRows)
private def box27688_14_gram45_left : Option (Grid 12) := box27688_14_gram45_leftRows.map Grid.ofRows
private theorem box27688_14_gram45_left_eq : splitChild? row27688Orientation.signs box27688_14_gram45_run0 0 0 3 7 (38169079917459) false = box27688_14_gram45_left := by decide +kernel

private def box27688_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram45_run0 0 0 3 7 (38169079917459) true).map Grid.toRows)
private def box27688_14_gram45_right : Option (Grid 12) := box27688_14_gram45_rightRows.map Grid.ofRows
private theorem box27688_14_gram45_right_eq : splitChild? row27688Orientation.signs box27688_14_gram45_run0 0 0 3 7 (38169079917459) true = box27688_14_gram45_right := by decide +kernel

private def box27688_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram45_left.bind (run row27688Orientation.signs 18 0xb1a5b571b1737581b371b1a5b573a17375a14031a387a187b19381739143b07243717031))).map Grid.toRows)
private def box27688_14_gram46_run0 : Option (Grid 12) := box27688_14_gram46_run0Rows.map Grid.ofRows
private theorem box27688_14_gram46_run0_eq : (box27688_14_gram45_left.bind (run row27688Orientation.signs 18 0xb1a5b571b1737581b371b1a5b573a17375a14031a387a187b19381739143b07243717031)) = box27688_14_gram46_run0 := by decide +kernel

private theorem box27688_14_gram46_run : box27688_14_gram45_left.bind (run row27688Orientation.signs 18 0xb1a5b571b1737581b371b1a5b573a17375a14031a387a187b19381739143b07243717031) = box27688_14_gram46_run0 :=
  box27688_14_gram46_run0_eq

private def box27688_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram46_run0 0 0 1 7 (-88248378702521) false).map Grid.toRows)
private def box27688_14_gram46_left : Option (Grid 12) := box27688_14_gram46_leftRows.map Grid.ofRows
private theorem box27688_14_gram46_left_eq : splitChild? row27688Orientation.signs box27688_14_gram46_run0 0 0 1 7 (-88248378702521) false = box27688_14_gram46_left := by decide +kernel

private def box27688_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram46_run0 0 0 1 7 (-88248378702521) true).map Grid.toRows)
private def box27688_14_gram46_right : Option (Grid 12) := box27688_14_gram46_rightRows.map Grid.ofRows
private theorem box27688_14_gram46_right_eq : splitChild? row27688Orientation.signs box27688_14_gram46_run0 0 0 1 7 (-88248378702521) true = box27688_14_gram46_right := by decide +kernel

private def box27688_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram46_left.bind (run row27688Orientation.signs 32 0x7532534152b6b57154717532537152b652737532b57152b67532b571537152b67532b57152b6b193b2737532b571b37152b6b193b273b571b371b397b197b1a5b57197409140b197904375a1403132709740a187a173914343717031))).map Grid.toRows)
private def box27688_14_gram47_run0 : Option (Grid 12) := box27688_14_gram47_run0Rows.map Grid.ofRows
private theorem box27688_14_gram47_run0_eq : (box27688_14_gram46_left.bind (run row27688Orientation.signs 32 0x7532534152b6b57154717532537152b652737532b57152b67532b571537152b67532b57152b6b193b2737532b571b37152b6b193b273b571b371b397b197b1a5b57197409140b197904375a1403132709740a187a173914343717031)) = box27688_14_gram47_run0 := by decide +kernel

private def box27688_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram47_run0.bind (run row27688Orientation.signs 14 0x7532534152b6b57154717532537152b652737532b57152b67532b571))).map Grid.toRows)
private def box27688_14_gram47_run32 : Option (Grid 12) := box27688_14_gram47_run32Rows.map Grid.ofRows
private theorem box27688_14_gram47_run32_eq : (box27688_14_gram47_run0.bind (run row27688Orientation.signs 14 0x7532534152b6b57154717532537152b652737532b57152b67532b571)) = box27688_14_gram47_run32 := by decide +kernel

private theorem box27688_14_gram47_run : box27688_14_gram46_left.bind (run row27688Orientation.signs 46 0x7532534152b6b57154717532537152b652737532b57152b67532b571537152b67532b57152b6b193b2737532b571b37152b6b193b273b571b371b397b197b1a5b57197409140b197904375a1403132709740a187a173914343717031) = box27688_14_gram47_run32 :=
  run_from_eq row27688Orientation.signs 32 14 0x7532534152b6b57154717532537152b652737532b57152b67532b571537152b67532b57152b6b193b2737532b571b37152b6b193b273b571b371b397b197b1a5b57197409140b197904375a1403132709740a187a173914343717031 box27688_14_gram47_run0_eq (box27688_14_gram47_run32_eq)

private def box27688_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram47_run32 0 0 3 7 (33473721088084) false).map Grid.toRows)
private def box27688_14_gram47_left : Option (Grid 12) := box27688_14_gram47_leftRows.map Grid.ofRows
private theorem box27688_14_gram47_left_eq : splitChild? row27688Orientation.signs box27688_14_gram47_run32 0 0 3 7 (33473721088084) false = box27688_14_gram47_left := by decide +kernel

private def box27688_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram47_run32 0 0 3 7 (33473721088084) true).map Grid.toRows)
private def box27688_14_gram47_right : Option (Grid 12) := box27688_14_gram47_rightRows.map Grid.ofRows
private theorem box27688_14_gram47_right_eq : splitChild? row27688Orientation.signs box27688_14_gram47_run32 0 0 3 7 (33473721088084) true = box27688_14_gram47_right := by decide +kernel

private def box27688_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram47_left.bind (run row27688Orientation.signs 28 0x721071a521a575325371a28752b6b2738273527375a1b571b3713270b397a187b1a575a3b193a173817391437532b3715371437170313270))).map Grid.toRows)
private def box27688_14_gram48_run0 : Option (Grid 12) := box27688_14_gram48_run0Rows.map Grid.ofRows
private theorem box27688_14_gram48_run0_eq : (box27688_14_gram47_left.bind (run row27688Orientation.signs 28 0x721071a521a575325371a28752b6b2738273527375a1b571b3713270b397a187b1a575a3b193a173817391437532b3715371437170313270)) = box27688_14_gram48_run0 := by decide +kernel

private theorem box27688_14_gram48_run : box27688_14_gram47_left.bind (run row27688Orientation.signs 28 0x721071a521a575325371a28752b6b2738273527375a1b571b3713270b397a187b1a575a3b193a173817391437532b3715371437170313270) = box27688_14_gram48_run0 :=
  box27688_14_gram48_run0_eq

def box27688_14_gram48 : Tree 12 := .close 28 0x721071a521a575325371a28752b6b2738273527375a1b571b3713270b397a187b1a575a3b193a173817391437532b3715371437170313270
private theorem box27688_14_gram48_checked : box27688_14_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram48_run (by decide +kernel)

private def box27688_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram47_right.bind (run row27688Orientation.signs 29 0x321021a5327575a352a3a273a17353a2753252a1534132a03270a387a287a187a08752b6b2738273817321738073b5715471b371437170313270))).map Grid.toRows)
private def box27688_14_gram49_run0 : Option (Grid 12) := box27688_14_gram49_run0Rows.map Grid.ofRows
private theorem box27688_14_gram49_run0_eq : (box27688_14_gram47_right.bind (run row27688Orientation.signs 29 0x321021a5327575a352a3a273a17353a2753252a1534132a03270a387a287a187a08752b6b2738273817321738073b5715471b371437170313270)) = box27688_14_gram49_run0 := by decide +kernel

private theorem box27688_14_gram49_run : box27688_14_gram47_right.bind (run row27688Orientation.signs 29 0x321021a5327575a352a3a273a17353a2753252a1534132a03270a387a287a187a08752b6b2738273817321738073b5715471b371437170313270) = box27688_14_gram49_run0 :=
  box27688_14_gram49_run0_eq

def box27688_14_gram49 : Tree 12 := .close 29 0x321021a5327575a352a3a273a17353a2753252a1534132a03270a387a287a187a08752b6b2738273817321738073b5715471b371437170313270
private theorem box27688_14_gram49_checked : box27688_14_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram49_run (by decide +kernel)

def box27688_14_gram47 : Tree 12 := .split 46 0x7532534152b6b57154717532537152b652737532b57152b67532b571537152b67532b57152b6b193b2737532b571b37152b6b193b273b571b371b397b197b1a5b57197409140b197904375a1403132709740a187a173914343717031 3 7 (33473721088084) box27688_14_gram48 box27688_14_gram49
private theorem box27688_14_gram47_checked : box27688_14_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram47_run box27688_14_gram47_left_eq box27688_14_gram47_right_eq box27688_14_gram48_checked box27688_14_gram49_checked

private def box27688_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram46_right.bind (run row27688Orientation.signs 28 0xb571b193b397b394b490b097b073b371537197409140b197b1a5904375a1b57140319740a187b493b193a173914390437581b37143717031))).map Grid.toRows)
private def box27688_14_gram50_run0 : Option (Grid 12) := box27688_14_gram50_run0Rows.map Grid.ofRows
private theorem box27688_14_gram50_run0_eq : (box27688_14_gram46_right.bind (run row27688Orientation.signs 28 0xb571b193b397b394b490b097b073b371537197409140b197b1a5904375a1b57140319740a187b493b193a173914390437581b37143717031)) = box27688_14_gram50_run0 := by decide +kernel

private theorem box27688_14_gram50_run : box27688_14_gram46_right.bind (run row27688Orientation.signs 28 0xb571b193b397b394b490b097b073b371537197409140b197b1a5904375a1b57140319740a187b493b193a173914390437581b37143717031) = box27688_14_gram50_run0 :=
  box27688_14_gram50_run0_eq

private def box27688_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram50_run0 0 0 3 7 (33473721088084) false).map Grid.toRows)
private def box27688_14_gram50_left : Option (Grid 12) := box27688_14_gram50_leftRows.map Grid.ofRows
private theorem box27688_14_gram50_left_eq : splitChild? row27688Orientation.signs box27688_14_gram50_run0 0 0 3 7 (33473721088084) false = box27688_14_gram50_left := by decide +kernel

private def box27688_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram50_run0 0 0 3 7 (33473721088084) true).map Grid.toRows)
private def box27688_14_gram50_right : Option (Grid 12) := box27688_14_gram50_rightRows.map Grid.ofRows
private theorem box27688_14_gram50_right_eq : splitChild? row27688Orientation.signs box27688_14_gram50_run0 0 0 3 7 (33473721088084) true = box27688_14_gram50_right := by decide +kernel

private def box27688_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram50_left.bind (run row27688Orientation.signs 26 0x71a57532537152b6b27352737532b571b371b39752b6b1a5b193b27375a17581b37132709740b397a18781739143904343717031))).map Grid.toRows)
private def box27688_14_gram51_run0 : Option (Grid 12) := box27688_14_gram51_run0Rows.map Grid.ofRows
private theorem box27688_14_gram51_run0_eq : (box27688_14_gram50_left.bind (run row27688Orientation.signs 26 0x71a57532537152b6b27352737532b571b371b39752b6b1a5b193b27375a17581b37132709740b397a18781739143904343717031)) = box27688_14_gram51_run0 := by decide +kernel

private theorem box27688_14_gram51_run : box27688_14_gram50_left.bind (run row27688Orientation.signs 26 0x71a57532537152b6b27352737532b571b371b39752b6b1a5b193b27375a17581b37132709740b397a18781739143904343717031) = box27688_14_gram51_run0 :=
  box27688_14_gram51_run0_eq

def box27688_14_gram51 : Tree 12 := .close 26 0x71a57532537152b6b27352737532b571b371b39752b6b1a5b193b27375a17581b37132709740b397a18781739143904343717031
private theorem box27688_14_gram51_checked : box27688_14_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram51_run (by decide +kernel)

private def box27688_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram50_right.bind (run row27688Orientation.signs 32 0xa152a25152b6b573b273a273527321737532b371537132a0b39752b6b1a575a352a3b273a173a0737532b57132709740a387a08752b6b193b27391439043b371437170313270))).map Grid.toRows)
private def box27688_14_gram52_run0 : Option (Grid 12) := box27688_14_gram52_run0Rows.map Grid.ofRows
private theorem box27688_14_gram52_run0_eq : (box27688_14_gram50_right.bind (run row27688Orientation.signs 32 0xa152a25152b6b573b273a273527321737532b371537132a0b39752b6b1a575a352a3b273a173a0737532b57132709740a387a08752b6b193b27391439043b371437170313270)) = box27688_14_gram52_run0 := by decide +kernel

private def box27688_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram52_run0.bind (run row27688Orientation.signs 3 0xa152a25152b6))).map Grid.toRows)
private def box27688_14_gram52_run32 : Option (Grid 12) := box27688_14_gram52_run32Rows.map Grid.ofRows
private theorem box27688_14_gram52_run32_eq : (box27688_14_gram52_run0.bind (run row27688Orientation.signs 3 0xa152a25152b6)) = box27688_14_gram52_run32 := by decide +kernel

private theorem box27688_14_gram52_run : box27688_14_gram50_right.bind (run row27688Orientation.signs 35 0xa152a25152b6b573b273a273527321737532b371537132a0b39752b6b1a575a352a3b273a173a0737532b57132709740a387a08752b6b193b27391439043b371437170313270) = box27688_14_gram52_run32 :=
  run_from_eq row27688Orientation.signs 32 3 0xa152a25152b6b573b273a273527321737532b371537132a0b39752b6b1a575a352a3b273a173a0737532b57132709740a387a08752b6b193b27391439043b371437170313270 box27688_14_gram52_run0_eq (box27688_14_gram52_run32_eq)

def box27688_14_gram52 : Tree 12 := .close 35 0xa152a25152b6b573b273a273527321737532b371537132a0b39752b6b1a575a352a3b273a173a0737532b57132709740a387a08752b6b193b27391439043b371437170313270
private theorem box27688_14_gram52_checked : box27688_14_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram52_run (by decide +kernel)

def box27688_14_gram50 : Tree 12 := .split 28 0xb571b193b397b394b490b097b073b371537197409140b197b1a5904375a1b57140319740a187b493b193a173914390437581b37143717031 3 7 (33473721088084) box27688_14_gram51 box27688_14_gram52
private theorem box27688_14_gram50_checked : box27688_14_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram50_run box27688_14_gram50_left_eq box27688_14_gram50_right_eq box27688_14_gram51_checked box27688_14_gram52_checked

def box27688_14_gram46 : Tree 12 := .split 18 0xb1a5b571b1737581b371b1a5b573a17375a14031a387a187b19381739143b07243717031 1 7 (-88248378702521) box27688_14_gram47 box27688_14_gram50
private theorem box27688_14_gram46_checked : box27688_14_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram46_run box27688_14_gram46_left_eq box27688_14_gram46_right_eq box27688_14_gram47_checked box27688_14_gram50_checked

private def box27688_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram45_right.bind (run row27688Orientation.signs 9 0xb37575a3b57375a14031a387a08743717031))).map Grid.toRows)
private def box27688_14_gram53_run0 : Option (Grid 12) := box27688_14_gram53_run0Rows.map Grid.ofRows
private theorem box27688_14_gram53_run0_eq : (box27688_14_gram45_right.bind (run row27688Orientation.signs 9 0xb37575a3b57375a14031a387a08743717031)) = box27688_14_gram53_run0 := by decide +kernel

private theorem box27688_14_gram53_run : box27688_14_gram45_right.bind (run row27688Orientation.signs 9 0xb37575a3b57375a14031a387a08743717031) = box27688_14_gram53_run0 :=
  box27688_14_gram53_run0_eq

private def box27688_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram53_run0 0 0 1 7 (-88248378702521) false).map Grid.toRows)
private def box27688_14_gram53_left : Option (Grid 12) := box27688_14_gram53_leftRows.map Grid.ofRows
private theorem box27688_14_gram53_left_eq : splitChild? row27688Orientation.signs box27688_14_gram53_run0 0 0 1 7 (-88248378702521) false = box27688_14_gram53_left := by decide +kernel

private def box27688_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram53_run0 0 0 1 7 (-88248378702521) true).map Grid.toRows)
private def box27688_14_gram53_right : Option (Grid 12) := box27688_14_gram53_rightRows.map Grid.ofRows
private theorem box27688_14_gram53_right_eq : splitChild? row27688Orientation.signs box27688_14_gram53_run0 0 0 1 7 (-88248378702521) true = box27688_14_gram53_right := by decide +kernel

private def box27688_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram53_left.bind (run row27688Orientation.signs 32 0x71a3a15252b6b573b2735273b3715371b397b1a575a3b193b573b371537197409140b397b197b1a5a27321739043b571403132a032709740a187b1a5b193a1738173a0739143904343717031))).map Grid.toRows)
private def box27688_14_gram54_run0 : Option (Grid 12) := box27688_14_gram54_run0Rows.map Grid.ofRows
private theorem box27688_14_gram54_run0_eq : (box27688_14_gram53_left.bind (run row27688Orientation.signs 32 0x71a3a15252b6b573b2735273b3715371b397b1a575a3b193b573b371537197409140b397b197b1a5a27321739043b571403132a032709740a187b1a5b193a1738173a0739143904343717031)) = box27688_14_gram54_run0 := by decide +kernel

private def box27688_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram54_run0.bind (run row27688Orientation.signs 6 0x71a3a15252b6b573b2735273))).map Grid.toRows)
private def box27688_14_gram54_run32 : Option (Grid 12) := box27688_14_gram54_run32Rows.map Grid.ofRows
private theorem box27688_14_gram54_run32_eq : (box27688_14_gram54_run0.bind (run row27688Orientation.signs 6 0x71a3a15252b6b573b2735273)) = box27688_14_gram54_run32 := by decide +kernel

private theorem box27688_14_gram54_run : box27688_14_gram53_left.bind (run row27688Orientation.signs 38 0x71a3a15252b6b573b2735273b3715371b397b1a575a3b193b573b371537197409140b397b197b1a5a27321739043b571403132a032709740a187b1a5b193a1738173a0739143904343717031) = box27688_14_gram54_run32 :=
  run_from_eq row27688Orientation.signs 32 6 0x71a3a15252b6b573b2735273b3715371b397b1a575a3b193b573b371537197409140b397b197b1a5a27321739043b571403132a032709740a187b1a5b193a1738173a0739143904343717031 box27688_14_gram54_run0_eq (box27688_14_gram54_run32_eq)

def box27688_14_gram54 : Tree 12 := .close 38 0x71a3a15252b6b573b2735273b3715371b397b1a575a3b193b573b371537197409140b397b197b1a5a27321739043b571403132a032709740a187b1a5b193a1738173a0739143904343717031
private theorem box27688_14_gram54_checked : box27688_14_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram54_run (by decide +kernel)

private def box27688_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram53_right.bind (run row27688Orientation.signs 32 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193b573b2735273b3715371b397b1a575a3b571537197409140b197b1a5a2732173904363729741403132709740a187b193b573a173817391439043637143717031))).map Grid.toRows)
private def box27688_14_gram55_run0 : Option (Grid 12) := box27688_14_gram55_run0Rows.map Grid.ofRows
private theorem box27688_14_gram55_run0_eq : (box27688_14_gram53_right.bind (run row27688Orientation.signs 32 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193b573b2735273b3715371b397b1a575a3b571537197409140b197b1a5a2732173904363729741403132709740a187b193b573a173817391439043637143717031)) = box27688_14_gram55_run0 := by decide +kernel

private def box27688_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram55_run0.bind (run row27688Orientation.signs 32 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193))).map Grid.toRows)
private def box27688_14_gram55_run32 : Option (Grid 12) := box27688_14_gram55_run32Rows.map Grid.ofRows
private theorem box27688_14_gram55_run32_eq : (box27688_14_gram55_run0.bind (run row27688Orientation.signs 32 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193)) = box27688_14_gram55_run32 := by decide +kernel

private def box27688_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram55_run32.bind (run row27688Orientation.signs 25 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6))).map Grid.toRows)
private def box27688_14_gram55_run64 : Option (Grid 12) := box27688_14_gram55_run64Rows.map Grid.ofRows
private theorem box27688_14_gram55_run64_eq : (box27688_14_gram55_run32.bind (run row27688Orientation.signs 25 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6)) = box27688_14_gram55_run64 := by decide +kernel

private theorem box27688_14_gram55_run : box27688_14_gram53_right.bind (run row27688Orientation.signs 89 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193b573b2735273b3715371b397b1a575a3b571537197409140b197b1a5a2732173904363729741403132709740a187b193b573a173817391439043637143717031) = box27688_14_gram55_run64 :=
  run_from_eq row27688Orientation.signs 32 57 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193b573b2735273b3715371b397b1a575a3b571537197409140b197b1a5a2732173904363729741403132709740a187b193b573a173817391439043637143717031 box27688_14_gram55_run0_eq (run_from_eq row27688Orientation.signs 32 25 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193 box27688_14_gram55_run32_eq (box27688_14_gram55_run64_eq))

def box27688_14_gram55 : Tree 12 := .close 89 0x10636372607276b1603163b996b761b7b376b17661a5637575a3b193a673b3a263527632753276b196715371b26163b752b6b1a5617576327532b571537163b952b675a3b1939673b273635275329671b571b3715371762152b6b1a5b193b273527361527532b571b37152b6b1a575a3b193b573b2735273b3715371b397b1a575a3b571537197409140b197b1a5a2732173904363729741403132709740a187b193b573a173817391439043637143717031
private theorem box27688_14_gram55_checked : box27688_14_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram55_run (by decide +kernel)

def box27688_14_gram53 : Tree 12 := .split 9 0xb37575a3b57375a14031a387a08743717031 1 7 (-88248378702521) box27688_14_gram54 box27688_14_gram55
private theorem box27688_14_gram53_checked : box27688_14_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram53_run box27688_14_gram53_left_eq box27688_14_gram53_right_eq box27688_14_gram54_checked box27688_14_gram55_checked

def box27688_14_gram45 : Tree 12 := .split 4 0x97b443a7a471a187 3 7 (38169079917459) box27688_14_gram46 box27688_14_gram53
theorem box27688_14_gram45_checked : box27688_14_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram45_run box27688_14_gram45_left_eq box27688_14_gram45_right_eq box27688_14_gram46_checked box27688_14_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
