module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box28249_11_start : Option (Grid 12) := box28249_11_startRows.map Grid.ofRows
private theorem box28249_11_start_eq : (some (angleStart row28249Pattern row28249Cuts (207851678114774, 208221114021707))) = box28249_11_start := by decide +kernel

private def box28249_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_start.bind (run row28249Orientation.signs 7 0x639075a3a083a273904395318230))).map Grid.toRows)
private def box28249_11_gram0_run0 : Option (Grid 12) := box28249_11_gram0_run0Rows.map Grid.ofRows
private theorem box28249_11_gram0_run0_eq : (box28249_11_start.bind (run row28249Orientation.signs 7 0x639075a3a083a273904395318230)) = box28249_11_gram0_run0 := by decide +kernel

private theorem box28249_11_gram0_run : box28249_11_start.bind (run row28249Orientation.signs 7 0x639075a3a083a273904395318230) = box28249_11_gram0_run0 :=
  box28249_11_gram0_run0_eq

private def box28249_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram0_run0 0 0 0 10 (-81880099962643) false).map Grid.toRows)
private def box28249_11_gram0_left : Option (Grid 12) := box28249_11_gram0_leftRows.map Grid.ofRows
private theorem box28249_11_gram0_left_eq : splitChild? row28249Orientation.signs box28249_11_gram0_run0 0 0 0 10 (-81880099962643) false = box28249_11_gram0_left := by decide +kernel

private def box28249_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram0_run0 0 0 0 10 (-81880099962643) true).map Grid.toRows)
private def box28249_11_gram0_right : Option (Grid 12) := box28249_11_gram0_rightRows.map Grid.ofRows
private theorem box28249_11_gram0_right_eq : splitChild? row28249Orientation.signs box28249_11_gram0_run0 0 0 0 10 (-81880099962643) true = box28249_11_gram0_right := by decide +kernel

private theorem box28249_11_gram1_run : box28249_11_gram0_left.bind (run row28249Orientation.signs 0 0x0) = box28249_11_gram0_left :=
  run_from_zero row28249Orientation.signs 0 box28249_11_gram0_left

private def box28249_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram0_left 0 0 0 7 (81316881719244) false).map Grid.toRows)
private def box28249_11_gram1_left : Option (Grid 12) := box28249_11_gram1_leftRows.map Grid.ofRows
private theorem box28249_11_gram1_left_eq : splitChild? row28249Orientation.signs box28249_11_gram0_left 0 0 0 7 (81316881719244) false = box28249_11_gram1_left := by decide +kernel

private def box28249_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram0_left 0 0 0 7 (81316881719244) true).map Grid.toRows)
private def box28249_11_gram1_right : Option (Grid 12) := box28249_11_gram1_rightRows.map Grid.ofRows
private theorem box28249_11_gram1_right_eq : splitChild? row28249Orientation.signs box28249_11_gram0_left 0 0 0 7 (81316881719244) true = box28249_11_gram1_right := by decide +kernel

private def box28249_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram1_left.bind (run row28249Orientation.signs 4 0xa953879397407340))).map Grid.toRows)
private def box28249_11_gram2_run0 : Option (Grid 12) := box28249_11_gram2_run0Rows.map Grid.ofRows
private theorem box28249_11_gram2_run0_eq : (box28249_11_gram1_left.bind (run row28249Orientation.signs 4 0xa953879397407340)) = box28249_11_gram2_run0 := by decide +kernel

private theorem box28249_11_gram2_run : box28249_11_gram1_left.bind (run row28249Orientation.signs 4 0xa953879397407340) = box28249_11_gram2_run0 :=
  box28249_11_gram2_run0_eq

private def box28249_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram2_run0 0 0 0 10 (-129858353988329) false).map Grid.toRows)
private def box28249_11_gram2_left : Option (Grid 12) := box28249_11_gram2_leftRows.map Grid.ofRows
private theorem box28249_11_gram2_left_eq : splitChild? row28249Orientation.signs box28249_11_gram2_run0 0 0 0 10 (-129858353988329) false = box28249_11_gram2_left := by decide +kernel

private def box28249_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram2_run0 0 0 0 10 (-129858353988329) true).map Grid.toRows)
private def box28249_11_gram2_right : Option (Grid 12) := box28249_11_gram2_rightRows.map Grid.ofRows
private theorem box28249_11_gram2_right_eq : splitChild? row28249Orientation.signs box28249_11_gram2_run0 0 0 0 10 (-129858353988329) true = box28249_11_gram2_right := by decide +kernel

private def box28249_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram2_left.bind (run row28249Orientation.signs 4 0x70a8a091a931a190))).map Grid.toRows)
private def box28249_11_gram3_run0 : Option (Grid 12) := box28249_11_gram3_run0Rows.map Grid.ofRows
private theorem box28249_11_gram3_run0_eq : (box28249_11_gram2_left.bind (run row28249Orientation.signs 4 0x70a8a091a931a190)) = box28249_11_gram3_run0 := by decide +kernel

private theorem box28249_11_gram3_run : box28249_11_gram2_left.bind (run row28249Orientation.signs 4 0x70a8a091a931a190) = box28249_11_gram3_run0 :=
  box28249_11_gram3_run0_eq

def box28249_11_gram3 : Tree 12 := .close 4 0x70a8a091a931a190
private theorem box28249_11_gram3_checked : box28249_11_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram3_run (by decide +kernel)

private def box28249_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram2_right.bind (run row28249Orientation.signs 3 0x73a8a390a970))).map Grid.toRows)
private def box28249_11_gram4_run0 : Option (Grid 12) := box28249_11_gram4_run0Rows.map Grid.ofRows
private theorem box28249_11_gram4_run0_eq : (box28249_11_gram2_right.bind (run row28249Orientation.signs 3 0x73a8a390a970)) = box28249_11_gram4_run0 := by decide +kernel

private theorem box28249_11_gram4_run : box28249_11_gram2_right.bind (run row28249Orientation.signs 3 0x73a8a390a970) = box28249_11_gram4_run0 :=
  box28249_11_gram4_run0_eq

def box28249_11_gram4 : Tree 12 := .close 3 0x73a8a390a970
private theorem box28249_11_gram4_checked : box28249_11_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram4_run (by decide +kernel)

def box28249_11_gram2 : Tree 12 := .split 4 0xa953879397407340 0 10 (-129858353988329) box28249_11_gram3 box28249_11_gram4
private theorem box28249_11_gram2_checked : box28249_11_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box28249_11_gram2_run box28249_11_gram2_left_eq box28249_11_gram2_right_eq box28249_11_gram3_checked box28249_11_gram4_checked

private def box28249_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_11_gram5_run0 : Option (Grid 12) := box28249_11_gram5_run0Rows.map Grid.ofRows
private theorem box28249_11_gram5_run0_eq : (box28249_11_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_11_gram5_run0 := by decide +kernel

private theorem box28249_11_gram5_run : box28249_11_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_11_gram5_run0 :=
  box28249_11_gram5_run0_eq

private def box28249_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram5_run0 0 0 0 10 (-130799495285119) false).map Grid.toRows)
private def box28249_11_gram5_left : Option (Grid 12) := box28249_11_gram5_leftRows.map Grid.ofRows
private theorem box28249_11_gram5_left_eq : splitChild? row28249Orientation.signs box28249_11_gram5_run0 0 0 0 10 (-130799495285119) false = box28249_11_gram5_left := by decide +kernel

private def box28249_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram5_run0 0 0 0 10 (-130799495285119) true).map Grid.toRows)
private def box28249_11_gram5_right : Option (Grid 12) := box28249_11_gram5_rightRows.map Grid.ofRows
private theorem box28249_11_gram5_right_eq : splitChild? row28249Orientation.signs box28249_11_gram5_run0 0 0 0 10 (-130799495285119) true = box28249_11_gram5_right := by decide +kernel

private def box28249_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram5_left.bind (run row28249Orientation.signs 3 0xa091a981a190))).map Grid.toRows)
private def box28249_11_gram6_run0 : Option (Grid 12) := box28249_11_gram6_run0Rows.map Grid.ofRows
private theorem box28249_11_gram6_run0_eq : (box28249_11_gram5_left.bind (run row28249Orientation.signs 3 0xa091a981a190)) = box28249_11_gram6_run0 := by decide +kernel

private theorem box28249_11_gram6_run : box28249_11_gram5_left.bind (run row28249Orientation.signs 3 0xa091a981a190) = box28249_11_gram6_run0 :=
  box28249_11_gram6_run0_eq

private def box28249_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram6_run0 0 0 0 7 (108115453268357) false).map Grid.toRows)
private def box28249_11_gram6_left : Option (Grid 12) := box28249_11_gram6_leftRows.map Grid.ofRows
private theorem box28249_11_gram6_left_eq : splitChild? row28249Orientation.signs box28249_11_gram6_run0 0 0 0 7 (108115453268357) false = box28249_11_gram6_left := by decide +kernel

private def box28249_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram6_run0 0 0 0 7 (108115453268357) true).map Grid.toRows)
private def box28249_11_gram6_right : Option (Grid 12) := box28249_11_gram6_rightRows.map Grid.ofRows
private theorem box28249_11_gram6_right_eq : splitChild? row28249Orientation.signs box28249_11_gram6_run0 0 0 0 7 (108115453268357) true = box28249_11_gram6_right := by decide +kernel

private def box28249_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram6_left.bind (run row28249Orientation.signs 10 0x80748793807387a187a0a1907190a97097407340))).map Grid.toRows)
private def box28249_11_gram7_run0 : Option (Grid 12) := box28249_11_gram7_run0Rows.map Grid.ofRows
private theorem box28249_11_gram7_run0_eq : (box28249_11_gram6_left.bind (run row28249Orientation.signs 10 0x80748793807387a187a0a1907190a97097407340)) = box28249_11_gram7_run0 := by decide +kernel

private theorem box28249_11_gram7_run : box28249_11_gram6_left.bind (run row28249Orientation.signs 10 0x80748793807387a187a0a1907190a97097407340) = box28249_11_gram7_run0 :=
  box28249_11_gram7_run0_eq

def box28249_11_gram7 : Tree 12 := .close 10 0x80748793807387a187a0a1907190a97097407340
private theorem box28249_11_gram7_checked : box28249_11_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram7_run (by decide +kernel)

private def box28249_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram6_right.bind (run row28249Orientation.signs 14 0xa270714021307032a091a971327071949743703287a0327097407320))).map Grid.toRows)
private def box28249_11_gram8_run0 : Option (Grid 12) := box28249_11_gram8_run0Rows.map Grid.ofRows
private theorem box28249_11_gram8_run0_eq : (box28249_11_gram6_right.bind (run row28249Orientation.signs 14 0xa270714021307032a091a971327071949743703287a0327097407320)) = box28249_11_gram8_run0 := by decide +kernel

private theorem box28249_11_gram8_run : box28249_11_gram6_right.bind (run row28249Orientation.signs 14 0xa270714021307032a091a971327071949743703287a0327097407320) = box28249_11_gram8_run0 :=
  box28249_11_gram8_run0_eq

private def box28249_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram8_run0 0 0 0 10 (-151476257081118) false).map Grid.toRows)
private def box28249_11_gram8_left : Option (Grid 12) := box28249_11_gram8_leftRows.map Grid.ofRows
private theorem box28249_11_gram8_left_eq : splitChild? row28249Orientation.signs box28249_11_gram8_run0 0 0 0 10 (-151476257081118) false = box28249_11_gram8_left := by decide +kernel

private def box28249_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram8_run0 0 0 0 10 (-151476257081118) true).map Grid.toRows)
private def box28249_11_gram8_right : Option (Grid 12) := box28249_11_gram8_rightRows.map Grid.ofRows
private theorem box28249_11_gram8_right_eq : splitChild? row28249Orientation.signs box28249_11_gram8_run0 0 0 0 10 (-151476257081118) true = box28249_11_gram8_right := by decide +kernel

private def box28249_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram8_left.bind (run row28249Orientation.signs 32 0x52b8b2968273527387a175a18541a190a970b950924095105410921052104210321050a9b0a8428721877184827381738073ba5387a195a1a091a981a190a970a320))).map Grid.toRows)
private def box28249_11_gram9_run0 : Option (Grid 12) := box28249_11_gram9_run0Rows.map Grid.ofRows
private theorem box28249_11_gram9_run0_eq : (box28249_11_gram8_left.bind (run row28249Orientation.signs 32 0x52b8b2968273527387a175a18541a190a970b950924095105410921052104210321050a9b0a8428721877184827381738073ba5387a195a1a091a981a190a970a320)) = box28249_11_gram9_run0 := by decide +kernel

private def box28249_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram9_run0.bind (run row28249Orientation.signs 1 0x52b8))).map Grid.toRows)
private def box28249_11_gram9_run32 : Option (Grid 12) := box28249_11_gram9_run32Rows.map Grid.ofRows
private theorem box28249_11_gram9_run32_eq : (box28249_11_gram9_run0.bind (run row28249Orientation.signs 1 0x52b8)) = box28249_11_gram9_run32 := by decide +kernel

private theorem box28249_11_gram9_run : box28249_11_gram8_left.bind (run row28249Orientation.signs 33 0x52b8b2968273527387a175a18541a190a970b950924095105410921052104210321050a9b0a8428721877184827381738073ba5387a195a1a091a981a190a970a320) = box28249_11_gram9_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0x52b8b2968273527387a175a18541a190a970b950924095105410921052104210321050a9b0a8428721877184827381738073ba5387a195a1a091a981a190a970a320 box28249_11_gram9_run0_eq (box28249_11_gram9_run32_eq)

def box28249_11_gram9 : Tree 12 := .close 33 0x52b8b2968273527387a175a18541a190a970b950924095105410921052104210321050a9b0a8428721877184827381738073ba5387a195a1a091a981a190a970a320
private theorem box28249_11_gram9_checked : box28249_11_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram9_run (by decide +kernel)

private def box28249_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram8_right.bind (run row28249Orientation.signs 32 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273a3827132703287a132a0a190a970a2707140a2302130a3208273a382703287a182a032a0a190a970a270a3208073a382703287a182a032a0a190a970a370a270))).map Grid.toRows)
private def box28249_11_gram10_run0 : Option (Grid 12) := box28249_11_gram10_run0Rows.map Grid.ofRows
private theorem box28249_11_gram10_run0_eq : (box28249_11_gram8_right.bind (run row28249Orientation.signs 32 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273a3827132703287a132a0a190a970a2707140a2302130a3208273a382703287a182a032a0a190a970a270a3208073a382703287a182a032a0a190a970a370a270)) = box28249_11_gram10_run0 := by decide +kernel

private def box28249_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram10_run0.bind (run row28249Orientation.signs 32 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273))).map Grid.toRows)
private def box28249_11_gram10_run32 : Option (Grid 12) := box28249_11_gram10_run32Rows.map Grid.ofRows
private theorem box28249_11_gram10_run32_eq : (box28249_11_gram10_run0.bind (run row28249Orientation.signs 32 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273)) = box28249_11_gram10_run32 := by decide +kernel

private def box28249_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram10_run32.bind (run row28249Orientation.signs 32 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a1))).map Grid.toRows)
private def box28249_11_gram10_run64 : Option (Grid 12) := box28249_11_gram10_run64Rows.map Grid.ofRows
private theorem box28249_11_gram10_run64_eq : (box28249_11_gram10_run32.bind (run row28249Orientation.signs 32 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a1)) = box28249_11_gram10_run64 := by decide +kernel

private def box28249_11_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram10_run64.bind (run row28249Orientation.signs 26 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a2302130))).map Grid.toRows)
private def box28249_11_gram10_run96 : Option (Grid 12) := box28249_11_gram10_run96Rows.map Grid.ofRows
private theorem box28249_11_gram10_run96_eq : (box28249_11_gram10_run64.bind (run row28249Orientation.signs 26 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a2302130)) = box28249_11_gram10_run96 := by decide +kernel

private theorem box28249_11_gram10_run : box28249_11_gram8_right.bind (run row28249Orientation.signs 122 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273a3827132703287a132a0a190a970a2707140a2302130a3208273a382703287a182a032a0a190a970a270a3208073a382703287a182a032a0a190a970a370a270) = box28249_11_gram10_run96 :=
  run_from_eq row28249Orientation.signs 32 90 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273a3827132703287a132a0a190a970a2707140a2302130a3208273a382703287a182a032a0a190a970a270a3208073a382703287a182a032a0a190a970a370a270 box28249_11_gram10_run0_eq (run_from_eq row28249Orientation.signs 32 58 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273 box28249_11_gram10_run32_eq (run_from_eq row28249Orientation.signs 32 26 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a1 box28249_11_gram10_run64_eq (box28249_11_gram10_run96_eq)))

private def box28249_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram10_run96 0 0 0 10 (-141137876183119) false).map Grid.toRows)
private def box28249_11_gram10_left : Option (Grid 12) := box28249_11_gram10_leftRows.map Grid.ofRows
private theorem box28249_11_gram10_left_eq : splitChild? row28249Orientation.signs box28249_11_gram10_run96 0 0 0 10 (-141137876183119) false = box28249_11_gram10_left := by decide +kernel

private def box28249_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram10_run96 0 0 0 10 (-141137876183119) true).map Grid.toRows)
private def box28249_11_gram10_right : Option (Grid 12) := box28249_11_gram10_rightRows.map Grid.ofRows
private theorem box28249_11_gram10_right_eq : splitChild? row28249Orientation.signs box28249_11_gram10_run96 0 0 0 10 (-141137876183119) true = box28249_11_gram10_right := by decide +kernel

private def box28249_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram10_left.bind (run row28249Orientation.signs 14 0x82a782a3a283a273a382873282a132a0a190a270a940a430a230a320))).map Grid.toRows)
private def box28249_11_gram11_run0 : Option (Grid 12) := box28249_11_gram11_run0Rows.map Grid.ofRows
private theorem box28249_11_gram11_run0_eq : (box28249_11_gram10_left.bind (run row28249Orientation.signs 14 0x82a782a3a283a273a382873282a132a0a190a270a940a430a230a320)) = box28249_11_gram11_run0 := by decide +kernel

private theorem box28249_11_gram11_run : box28249_11_gram10_left.bind (run row28249Orientation.signs 14 0x82a782a3a283a273a382873282a132a0a190a270a940a430a230a320) = box28249_11_gram11_run0 :=
  box28249_11_gram11_run0_eq

def box28249_11_gram11 : Tree 12 := .close 14 0x82a782a3a283a273a382873282a132a0a190a270a940a430a230a320
private theorem box28249_11_gram11_checked : box28249_11_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram11_run (by decide +kernel)

private def box28249_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram10_right.bind (run row28249Orientation.signs 23 0xa382a37282a132a0a190a9709740a23081302130a3207320709480a3a273a382703297a082a032a0a270a230a320))).map Grid.toRows)
private def box28249_11_gram12_run0 : Option (Grid 12) := box28249_11_gram12_run0Rows.map Grid.ofRows
private theorem box28249_11_gram12_run0_eq : (box28249_11_gram10_right.bind (run row28249Orientation.signs 23 0xa382a37282a132a0a190a9709740a23081302130a3207320709480a3a273a382703297a082a032a0a270a230a320)) = box28249_11_gram12_run0 := by decide +kernel

private theorem box28249_11_gram12_run : box28249_11_gram10_right.bind (run row28249Orientation.signs 23 0xa382a37282a132a0a190a9709740a23081302130a3207320709480a3a273a382703297a082a032a0a270a230a320) = box28249_11_gram12_run0 :=
  box28249_11_gram12_run0_eq

def box28249_11_gram12 : Tree 12 := .close 23 0xa382a37282a132a0a190a9709740a23081302130a3207320709480a3a273a382703297a082a032a0a270a230a320
private theorem box28249_11_gram12_checked : box28249_11_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram12_run (by decide +kernel)

def box28249_11_gram10 : Tree 12 := .split 122 0xa9838073a382703287a132a0a190a970a270a230a3207184849382738173a3827132703287a132a0a190a970a2709840a23021307184827381738073a3827132703287a132a0a2302130a320718482738173a382713287a132a0a190a970a270a2302130a320718482738173a3827132703287a132a0a190a970a270a2302130a32082738173a3827132703287a132a0a190a970a270a230213082738173a3827132703287a132a0a190a970a2302130a3208273a3827132703287a132a0a190a970a2707140a2302130a3208273a382703287a182a032a0a190a970a270a3208073a382703287a182a032a0a190a970a370a270 0 10 (-141137876183119) box28249_11_gram11 box28249_11_gram12
private theorem box28249_11_gram10_checked : box28249_11_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram10_run box28249_11_gram10_left_eq box28249_11_gram10_right_eq box28249_11_gram11_checked box28249_11_gram12_checked

def box28249_11_gram8 : Tree 12 := .split 14 0xa270714021307032a091a971327071949743703287a0327097407320 0 10 (-151476257081118) box28249_11_gram9 box28249_11_gram10
private theorem box28249_11_gram8_checked : box28249_11_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram8_run box28249_11_gram8_left_eq box28249_11_gram8_right_eq box28249_11_gram9_checked box28249_11_gram10_checked

def box28249_11_gram6 : Tree 12 := .split 3 0xa091a981a190 0 7 (108115453268357) box28249_11_gram7 box28249_11_gram8
private theorem box28249_11_gram6_checked : box28249_11_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box28249_11_gram6_run box28249_11_gram6_left_eq box28249_11_gram6_right_eq box28249_11_gram7_checked box28249_11_gram8_checked

private def box28249_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram5_right.bind (run row28249Orientation.signs 1 0xa981))).map Grid.toRows)
private def box28249_11_gram13_run0 : Option (Grid 12) := box28249_11_gram13_run0Rows.map Grid.ofRows
private theorem box28249_11_gram13_run0_eq : (box28249_11_gram5_right.bind (run row28249Orientation.signs 1 0xa981)) = box28249_11_gram13_run0 := by decide +kernel

private theorem box28249_11_gram13_run : box28249_11_gram5_right.bind (run row28249Orientation.signs 1 0xa981) = box28249_11_gram13_run0 :=
  box28249_11_gram13_run0_eq

private def box28249_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram13_run0 0 0 0 7 (108115453268357) false).map Grid.toRows)
private def box28249_11_gram13_left : Option (Grid 12) := box28249_11_gram13_leftRows.map Grid.ofRows
private theorem box28249_11_gram13_left_eq : splitChild? row28249Orientation.signs box28249_11_gram13_run0 0 0 0 7 (108115453268357) false = box28249_11_gram13_left := by decide +kernel

private def box28249_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram13_run0 0 0 0 7 (108115453268357) true).map Grid.toRows)
private def box28249_11_gram13_right : Option (Grid 12) := box28249_11_gram13_rightRows.map Grid.ofRows
private theorem box28249_11_gram13_right_eq : splitChild? row28249Orientation.signs box28249_11_gram13_run0 0 0 0 7 (108115453268357) true = box28249_11_gram13_right := by decide +kernel

private def box28249_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram13_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340))).map Grid.toRows)
private def box28249_11_gram14_run0 : Option (Grid 12) := box28249_11_gram14_run0Rows.map Grid.ofRows
private theorem box28249_11_gram14_run0_eq : (box28249_11_gram13_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340)) = box28249_11_gram14_run0 := by decide +kernel

private theorem box28249_11_gram14_run : box28249_11_gram13_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340) = box28249_11_gram14_run0 :=
  box28249_11_gram14_run0_eq

def box28249_11_gram14 : Tree 12 := .close 6 0x73a88793a390a97097407340
private theorem box28249_11_gram14_checked : box28249_11_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram14_run (by decide +kernel)

private def box28249_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram13_right.bind (run row28249Orientation.signs 2 0x97437320))).map Grid.toRows)
private def box28249_11_gram15_run0 : Option (Grid 12) := box28249_11_gram15_run0Rows.map Grid.ofRows
private theorem box28249_11_gram15_run0_eq : (box28249_11_gram13_right.bind (run row28249Orientation.signs 2 0x97437320)) = box28249_11_gram15_run0 := by decide +kernel

private theorem box28249_11_gram15_run : box28249_11_gram13_right.bind (run row28249Orientation.signs 2 0x97437320) = box28249_11_gram15_run0 :=
  box28249_11_gram15_run0_eq

private def box28249_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram15_run0 0 0 0 10 (-106339797623881) false).map Grid.toRows)
private def box28249_11_gram15_left : Option (Grid 12) := box28249_11_gram15_leftRows.map Grid.ofRows
private theorem box28249_11_gram15_left_eq : splitChild? row28249Orientation.signs box28249_11_gram15_run0 0 0 0 10 (-106339797623881) false = box28249_11_gram15_left := by decide +kernel

private def box28249_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram15_run0 0 0 0 10 (-106339797623881) true).map Grid.toRows)
private def box28249_11_gram15_right : Option (Grid 12) := box28249_11_gram15_rightRows.map Grid.ofRows
private theorem box28249_11_gram15_right_eq : splitChild? row28249Orientation.signs box28249_11_gram15_run0 0 0 0 10 (-106339797623881) true = box28249_11_gram15_right := by decide +kernel

private def box28249_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram15_left.bind (run row28249Orientation.signs 14 0xa382703232a0a2702130a320703282a032a0a270703232a0a370a270))).map Grid.toRows)
private def box28249_11_gram16_run0 : Option (Grid 12) := box28249_11_gram16_run0Rows.map Grid.ofRows
private theorem box28249_11_gram16_run0_eq : (box28249_11_gram15_left.bind (run row28249Orientation.signs 14 0xa382703232a0a2702130a320703282a032a0a270703232a0a370a270)) = box28249_11_gram16_run0 := by decide +kernel

private theorem box28249_11_gram16_run : box28249_11_gram15_left.bind (run row28249Orientation.signs 14 0xa382703232a0a2702130a320703282a032a0a270703232a0a370a270) = box28249_11_gram16_run0 :=
  box28249_11_gram16_run0_eq

private def box28249_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram16_run0 0 0 0 10 (-118569646454500) false).map Grid.toRows)
private def box28249_11_gram16_left : Option (Grid 12) := box28249_11_gram16_leftRows.map Grid.ofRows
private theorem box28249_11_gram16_left_eq : splitChild? row28249Orientation.signs box28249_11_gram16_run0 0 0 0 10 (-118569646454500) false = box28249_11_gram16_left := by decide +kernel

private def box28249_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram16_run0 0 0 0 10 (-118569646454500) true).map Grid.toRows)
private def box28249_11_gram16_right : Option (Grid 12) := box28249_11_gram16_rightRows.map Grid.ofRows
private theorem box28249_11_gram16_right_eq : splitChild? row28249Orientation.signs box28249_11_gram16_run0 0 0 0 10 (-118569646454500) true = box28249_11_gram16_right := by decide +kernel

private def box28249_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram16_left.bind (run row28249Orientation.signs 27 0xa382a37232a0a230a3207320709482a3a273a38297a082a032a0a270a230a32080a3a983a382703282a132a0a270a940a430a130a320))).map Grid.toRows)
private def box28249_11_gram17_run0 : Option (Grid 12) := box28249_11_gram17_run0Rows.map Grid.ofRows
private theorem box28249_11_gram17_run0_eq : (box28249_11_gram16_left.bind (run row28249Orientation.signs 27 0xa382a37232a0a230a3207320709482a3a273a38297a082a032a0a270a230a32080a3a983a382703282a132a0a270a940a430a130a320)) = box28249_11_gram17_run0 := by decide +kernel

private theorem box28249_11_gram17_run : box28249_11_gram16_left.bind (run row28249Orientation.signs 27 0xa382a37232a0a230a3207320709482a3a273a38297a082a032a0a270a230a32080a3a983a382703282a132a0a270a940a430a130a320) = box28249_11_gram17_run0 :=
  box28249_11_gram17_run0_eq

def box28249_11_gram17 : Tree 12 := .close 27 0xa382a37232a0a230a3207320709482a3a273a38297a082a032a0a270a230a32080a3a983a382703282a132a0a270a940a430a130a320
private theorem box28249_11_gram17_checked : box28249_11_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram17_run (by decide +kernel)

private def box28249_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram16_right.bind (run row28249Orientation.signs 32 0xb2a8b296b9a595a382a3a983a273a382ba90a970a2709740a3209210b0a882a380a3a9832173a382703282a192a032a0a270a9407140a430a1302130a3207032ba8132a0a470a370a270a130))).map Grid.toRows)
private def box28249_11_gram18_run0 : Option (Grid 12) := box28249_11_gram18_run0Rows.map Grid.ofRows
private theorem box28249_11_gram18_run0_eq : (box28249_11_gram16_right.bind (run row28249Orientation.signs 32 0xb2a8b296b9a595a382a3a983a273a382ba90a970a2709740a3209210b0a882a380a3a9832173a382703282a192a032a0a270a9407140a430a1302130a3207032ba8132a0a470a370a270a130)) = box28249_11_gram18_run0 := by decide +kernel

private def box28249_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram18_run0.bind (run row28249Orientation.signs 6 0xb2a8b296b9a595a382a3a983))).map Grid.toRows)
private def box28249_11_gram18_run32 : Option (Grid 12) := box28249_11_gram18_run32Rows.map Grid.ofRows
private theorem box28249_11_gram18_run32_eq : (box28249_11_gram18_run0.bind (run row28249Orientation.signs 6 0xb2a8b296b9a595a382a3a983)) = box28249_11_gram18_run32 := by decide +kernel

private theorem box28249_11_gram18_run : box28249_11_gram16_right.bind (run row28249Orientation.signs 38 0xb2a8b296b9a595a382a3a983a273a382ba90a970a2709740a3209210b0a882a380a3a9832173a382703282a192a032a0a270a9407140a430a1302130a3207032ba8132a0a470a370a270a130) = box28249_11_gram18_run32 :=
  run_from_eq row28249Orientation.signs 32 6 0xb2a8b296b9a595a382a3a983a273a382ba90a970a2709740a3209210b0a882a380a3a9832173a382703282a192a032a0a270a9407140a430a1302130a3207032ba8132a0a470a370a270a130 box28249_11_gram18_run0_eq (box28249_11_gram18_run32_eq)

def box28249_11_gram18 : Tree 12 := .close 38 0xb2a8b296b9a595a382a3a983a273a382ba90a970a2709740a3209210b0a882a380a3a9832173a382703282a192a032a0a270a9407140a430a1302130a3207032ba8132a0a470a370a270a130
private theorem box28249_11_gram18_checked : box28249_11_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram18_run (by decide +kernel)

def box28249_11_gram16 : Tree 12 := .split 14 0xa382703232a0a2702130a320703282a032a0a270703232a0a370a270 0 10 (-118569646454500) box28249_11_gram17 box28249_11_gram18
private theorem box28249_11_gram16_checked : box28249_11_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box28249_11_gram16_run box28249_11_gram16_left_eq box28249_11_gram16_right_eq box28249_11_gram17_checked box28249_11_gram18_checked

private def box28249_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram15_right.bind (run row28249Orientation.signs 7 0xa27097407140703232a0a270a340))).map Grid.toRows)
private def box28249_11_gram19_run0 : Option (Grid 12) := box28249_11_gram19_run0Rows.map Grid.ofRows
private theorem box28249_11_gram19_run0_eq : (box28249_11_gram15_right.bind (run row28249Orientation.signs 7 0xa27097407140703232a0a270a340)) = box28249_11_gram19_run0 := by decide +kernel

private theorem box28249_11_gram19_run : box28249_11_gram15_right.bind (run row28249Orientation.signs 7 0xa27097407140703232a0a270a340) = box28249_11_gram19_run0 :=
  box28249_11_gram19_run0_eq

private def box28249_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram19_run0 0 0 0 10 (-94109948793262) false).map Grid.toRows)
private def box28249_11_gram19_left : Option (Grid 12) := box28249_11_gram19_leftRows.map Grid.ofRows
private theorem box28249_11_gram19_left_eq : splitChild? row28249Orientation.signs box28249_11_gram19_run0 0 0 0 10 (-94109948793262) false = box28249_11_gram19_left := by decide +kernel

private def box28249_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram19_run0 0 0 0 10 (-94109948793262) true).map Grid.toRows)
private def box28249_11_gram19_right : Option (Grid 12) := box28249_11_gram19_rightRows.map Grid.ofRows
private theorem box28249_11_gram19_right_eq : splitChild? row28249Orientation.signs box28249_11_gram19_run0 0 0 0 10 (-94109948793262) true = box28249_11_gram19_right := by decide +kernel

private def box28249_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram19_left.bind (run row28249Orientation.signs 32 0xb2a8b296b9a582a3a38295a192a082a032a0ba90a190a320951050a9b0a880a3a983a38282a182a032a0a190a970a27097402130a3207032ba8132a0a370a270a320))).map Grid.toRows)
private def box28249_11_gram20_run0 : Option (Grid 12) := box28249_11_gram20_run0Rows.map Grid.ofRows
private theorem box28249_11_gram20_run0_eq : (box28249_11_gram19_left.bind (run row28249Orientation.signs 32 0xb2a8b296b9a582a3a38295a192a082a032a0ba90a190a320951050a9b0a880a3a983a38282a182a032a0a190a970a27097402130a3207032ba8132a0a370a270a320)) = box28249_11_gram20_run0 := by decide +kernel

private def box28249_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram20_run0.bind (run row28249Orientation.signs 1 0xb2a8))).map Grid.toRows)
private def box28249_11_gram20_run32 : Option (Grid 12) := box28249_11_gram20_run32Rows.map Grid.ofRows
private theorem box28249_11_gram20_run32_eq : (box28249_11_gram20_run0.bind (run row28249Orientation.signs 1 0xb2a8)) = box28249_11_gram20_run32 := by decide +kernel

private theorem box28249_11_gram20_run : box28249_11_gram19_left.bind (run row28249Orientation.signs 33 0xb2a8b296b9a582a3a38295a192a082a032a0ba90a190a320951050a9b0a880a3a983a38282a182a032a0a190a970a27097402130a3207032ba8132a0a370a270a320) = box28249_11_gram20_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0xb2a8b296b9a582a3a38295a192a082a032a0ba90a190a320951050a9b0a880a3a983a38282a182a032a0a190a970a27097402130a3207032ba8132a0a370a270a320 box28249_11_gram20_run0_eq (box28249_11_gram20_run32_eq)

def box28249_11_gram20 : Tree 12 := .close 33 0xb2a8b296b9a582a3a38295a192a082a032a0ba90a190a320951050a9b0a880a3a983a38282a182a032a0a190a970a27097402130a3207032ba8132a0a370a270a320
private theorem box28249_11_gram20_checked : box28249_11_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram20_run (by decide +kernel)

private def box28249_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram19_right.bind (run row28249Orientation.signs 32 0xb3a2ba82b382a382ba32a320b3a8b296b9a5b9a195a182a1957192a082a032a0ba90a1907190a970a27097402130a3209510b0a8b1a5703275a150a1ba8132a0a190a970a370a270a130))).map Grid.toRows)
private def box28249_11_gram21_run0 : Option (Grid 12) := box28249_11_gram21_run0Rows.map Grid.ofRows
private theorem box28249_11_gram21_run0_eq : (box28249_11_gram19_right.bind (run row28249Orientation.signs 32 0xb3a2ba82b382a382ba32a320b3a8b296b9a5b9a195a182a1957192a082a032a0ba90a1907190a970a27097402130a3209510b0a8b1a5703275a150a1ba8132a0a190a970a370a270a130)) = box28249_11_gram21_run0 := by decide +kernel

private def box28249_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram21_run0.bind (run row28249Orientation.signs 5 0xb3a2ba82b382a382ba32))).map Grid.toRows)
private def box28249_11_gram21_run32 : Option (Grid 12) := box28249_11_gram21_run32Rows.map Grid.ofRows
private theorem box28249_11_gram21_run32_eq : (box28249_11_gram21_run0.bind (run row28249Orientation.signs 5 0xb3a2ba82b382a382ba32)) = box28249_11_gram21_run32 := by decide +kernel

private theorem box28249_11_gram21_run : box28249_11_gram19_right.bind (run row28249Orientation.signs 37 0xb3a2ba82b382a382ba32a320b3a8b296b9a5b9a195a182a1957192a082a032a0ba90a1907190a970a27097402130a3209510b0a8b1a5703275a150a1ba8132a0a190a970a370a270a130) = box28249_11_gram21_run32 :=
  run_from_eq row28249Orientation.signs 32 5 0xb3a2ba82b382a382ba32a320b3a8b296b9a5b9a195a182a1957192a082a032a0ba90a1907190a970a27097402130a3209510b0a8b1a5703275a150a1ba8132a0a190a970a370a270a130 box28249_11_gram21_run0_eq (box28249_11_gram21_run32_eq)

def box28249_11_gram21 : Tree 12 := .close 37 0xb3a2ba82b382a382ba32a320b3a8b296b9a5b9a195a182a1957192a082a032a0ba90a1907190a970a27097402130a3209510b0a8b1a5703275a150a1ba8132a0a190a970a370a270a130
private theorem box28249_11_gram21_checked : box28249_11_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram21_run (by decide +kernel)

def box28249_11_gram19 : Tree 12 := .split 7 0xa27097407140703232a0a270a340 0 10 (-94109948793262) box28249_11_gram20 box28249_11_gram21
private theorem box28249_11_gram19_checked : box28249_11_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram19_run box28249_11_gram19_left_eq box28249_11_gram19_right_eq box28249_11_gram20_checked box28249_11_gram21_checked

def box28249_11_gram15 : Tree 12 := .split 2 0x97437320 0 10 (-106339797623881) box28249_11_gram16 box28249_11_gram19
private theorem box28249_11_gram15_checked : box28249_11_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram15_run box28249_11_gram15_left_eq box28249_11_gram15_right_eq box28249_11_gram16_checked box28249_11_gram19_checked

def box28249_11_gram13 : Tree 12 := .split 1 0xa981 0 7 (108115453268357) box28249_11_gram14 box28249_11_gram15
private theorem box28249_11_gram13_checked : box28249_11_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram13_run box28249_11_gram13_left_eq box28249_11_gram13_right_eq box28249_11_gram14_checked box28249_11_gram15_checked

def box28249_11_gram5 : Tree 12 := .split 1 0x7032 0 10 (-130799495285119) box28249_11_gram6 box28249_11_gram13
private theorem box28249_11_gram5_checked : box28249_11_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram5_run box28249_11_gram5_left_eq box28249_11_gram5_right_eq box28249_11_gram6_checked box28249_11_gram13_checked

def box28249_11_gram1 : Tree 12 := .split 0 0x0 0 7 (81316881719244) box28249_11_gram2 box28249_11_gram5
private theorem box28249_11_gram1_checked : box28249_11_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_11_gram1_run box28249_11_gram1_left_eq box28249_11_gram1_right_eq box28249_11_gram2_checked box28249_11_gram5_checked

private def box28249_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_11_gram22_run0 : Option (Grid 12) := box28249_11_gram22_run0Rows.map Grid.ofRows
private theorem box28249_11_gram22_run0_eq : (box28249_11_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_11_gram22_run0 := by decide +kernel

private theorem box28249_11_gram22_run : box28249_11_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_11_gram22_run0 :=
  box28249_11_gram22_run0_eq

private def box28249_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram22_run0 0 0 0 7 (81316881719244) false).map Grid.toRows)
private def box28249_11_gram22_left : Option (Grid 12) := box28249_11_gram22_leftRows.map Grid.ofRows
private theorem box28249_11_gram22_left_eq : splitChild? row28249Orientation.signs box28249_11_gram22_run0 0 0 0 7 (81316881719244) false = box28249_11_gram22_left := by decide +kernel

private def box28249_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram22_run0 0 0 0 7 (81316881719244) true).map Grid.toRows)
private def box28249_11_gram22_right : Option (Grid 12) := box28249_11_gram22_rightRows.map Grid.ofRows
private theorem box28249_11_gram22_right_eq : splitChild? row28249Orientation.signs box28249_11_gram22_run0 0 0 0 7 (81316881719244) true = box28249_11_gram22_right := by decide +kernel

private def box28249_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram22_left.bind (run row28249Orientation.signs 9 0xb0515091b78187939573a4907190a9709740))).map Grid.toRows)
private def box28249_11_gram23_run0 : Option (Grid 12) := box28249_11_gram23_run0Rows.map Grid.ofRows
private theorem box28249_11_gram23_run0_eq : (box28249_11_gram22_left.bind (run row28249Orientation.signs 9 0xb0515091b78187939573a4907190a9709740)) = box28249_11_gram23_run0 := by decide +kernel

private theorem box28249_11_gram23_run : box28249_11_gram22_left.bind (run row28249Orientation.signs 9 0xb0515091b78187939573a4907190a9709740) = box28249_11_gram23_run0 :=
  box28249_11_gram23_run0_eq

private def box28249_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram23_run0 0 0 0 10 (-32543933822199) false).map Grid.toRows)
private def box28249_11_gram23_left : Option (Grid 12) := box28249_11_gram23_leftRows.map Grid.ofRows
private theorem box28249_11_gram23_left_eq : splitChild? row28249Orientation.signs box28249_11_gram23_run0 0 0 0 10 (-32543933822199) false = box28249_11_gram23_left := by decide +kernel

private def box28249_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram23_run0 0 0 0 10 (-32543933822199) true).map Grid.toRows)
private def box28249_11_gram23_right : Option (Grid 12) := box28249_11_gram23_rightRows.map Grid.ofRows
private theorem box28249_11_gram23_right_eq : splitChild? row28249Orientation.signs box28249_11_gram23_run0 0 0 0 10 (-32543933822199) true = box28249_11_gram23_right := by decide +kernel

private def box28249_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram23_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470))).map Grid.toRows)
private def box28249_11_gram24_run0 : Option (Grid 12) := box28249_11_gram24_run0Rows.map Grid.ofRows
private theorem box28249_11_gram24_run0_eq : (box28249_11_gram23_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470)) = box28249_11_gram24_run0 := by decide +kernel

private theorem box28249_11_gram24_run : box28249_11_gram23_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470) = box28249_11_gram24_run0 :=
  box28249_11_gram24_run0_eq

def box28249_11_gram24 : Tree 12 := .close 5 0x40a880a3a083a340a470
private theorem box28249_11_gram24_checked : box28249_11_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram24_run (by decide +kernel)

private def box28249_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram23_right.bind (run row28249Orientation.signs 26 0xb198b1a5819398b1b981ba90b97098308130a9b8b7a8b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a970a340))).map Grid.toRows)
private def box28249_11_gram25_run0 : Option (Grid 12) := box28249_11_gram25_run0Rows.map Grid.ofRows
private theorem box28249_11_gram25_run0_eq : (box28249_11_gram23_right.bind (run row28249Orientation.signs 26 0xb198b1a5819398b1b981ba90b97098308130a9b8b7a8b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a970a340)) = box28249_11_gram25_run0 := by decide +kernel

private theorem box28249_11_gram25_run : box28249_11_gram23_right.bind (run row28249Orientation.signs 26 0xb198b1a5819398b1b981ba90b97098308130a9b8b7a8b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a970a340) = box28249_11_gram25_run0 :=
  box28249_11_gram25_run0_eq

def box28249_11_gram25 : Tree 12 := .close 26 0xb198b1a5819398b1b981ba90b97098308130a9b8b7a8b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a970a340
private theorem box28249_11_gram25_checked : box28249_11_gram25.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram25_run (by decide +kernel)

def box28249_11_gram23 : Tree 12 := .split 9 0xb0515091b78187939573a4907190a9709740 0 10 (-32543933822199) box28249_11_gram24 box28249_11_gram25
private theorem box28249_11_gram23_checked : box28249_11_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box28249_11_gram23_run box28249_11_gram23_left_eq box28249_11_gram23_right_eq box28249_11_gram24_checked box28249_11_gram25_checked

private def box28249_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram22_right.bind (run row28249Orientation.signs 6 0x974070323270a07370323270))).map Grid.toRows)
private def box28249_11_gram26_run0 : Option (Grid 12) := box28249_11_gram26_run0Rows.map Grid.ofRows
private theorem box28249_11_gram26_run0_eq : (box28249_11_gram22_right.bind (run row28249Orientation.signs 6 0x974070323270a07370323270)) = box28249_11_gram26_run0 := by decide +kernel

private theorem box28249_11_gram26_run : box28249_11_gram22_right.bind (run row28249Orientation.signs 6 0x974070323270a07370323270) = box28249_11_gram26_run0 :=
  box28249_11_gram26_run0_eq

private def box28249_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram26_run0 0 0 0 10 (-34342758991728) false).map Grid.toRows)
private def box28249_11_gram26_left : Option (Grid 12) := box28249_11_gram26_leftRows.map Grid.ofRows
private theorem box28249_11_gram26_left_eq : splitChild? row28249Orientation.signs box28249_11_gram26_run0 0 0 0 10 (-34342758991728) false = box28249_11_gram26_left := by decide +kernel

private def box28249_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram26_run0 0 0 0 10 (-34342758991728) true).map Grid.toRows)
private def box28249_11_gram26_right : Option (Grid 12) := box28249_11_gram26_rightRows.map Grid.ofRows
private theorem box28249_11_gram26_right_eq : splitChild? row28249Orientation.signs box28249_11_gram26_run0 0 0 0 10 (-34342758991728) true = box28249_11_gram26_right := by decide +kernel

private def box28249_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram26_left.bind (run row28249Orientation.signs 1 0xa430))).map Grid.toRows)
private def box28249_11_gram27_run0 : Option (Grid 12) := box28249_11_gram27_run0Rows.map Grid.ofRows
private theorem box28249_11_gram27_run0_eq : (box28249_11_gram26_left.bind (run row28249Orientation.signs 1 0xa430)) = box28249_11_gram27_run0 := by decide +kernel

private theorem box28249_11_gram27_run : box28249_11_gram26_left.bind (run row28249Orientation.signs 1 0xa430) = box28249_11_gram27_run0 :=
  box28249_11_gram27_run0_eq

private def box28249_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram27_run0 0 0 0 7 (108115453268357) false).map Grid.toRows)
private def box28249_11_gram27_left : Option (Grid 12) := box28249_11_gram27_leftRows.map Grid.ofRows
private theorem box28249_11_gram27_left_eq : splitChild? row28249Orientation.signs box28249_11_gram27_run0 0 0 0 7 (108115453268357) false = box28249_11_gram27_left := by decide +kernel

private def box28249_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram27_run0 0 0 0 7 (108115453268357) true).map Grid.toRows)
private def box28249_11_gram27_right : Option (Grid 12) := box28249_11_gram27_rightRows.map Grid.ofRows
private theorem box28249_11_gram27_right_eq : splitChild? row28249Orientation.signs box28249_11_gram27_run0 0 0 0 7 (108115453268357) true = box28249_11_gram27_right := by decide +kernel

private def box28249_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram27_left.bind (run row28249Orientation.signs 32 0xb1a5b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a863976097b0627632ba906397609787a387937692b0627632b0a860977394719480a392737692ba81b7818741a1907190a970a370a27092703270974073407140))).map Grid.toRows)
private def box28249_11_gram28_run0 : Option (Grid 12) := box28249_11_gram28_run0Rows.map Grid.ofRows
private theorem box28249_11_gram28_run0_eq : (box28249_11_gram27_left.bind (run row28249Orientation.signs 32 0xb1a5b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a863976097b0627632ba906397609787a387937692b0627632b0a860977394719480a392737692ba81b7818741a1907190a970a370a27092703270974073407140)) = box28249_11_gram28_run0 := by decide +kernel

private def box28249_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram28_run0.bind (run row28249Orientation.signs 15 0xb1a5b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a8))).map Grid.toRows)
private def box28249_11_gram28_run32 : Option (Grid 12) := box28249_11_gram28_run32Rows.map Grid.ofRows
private theorem box28249_11_gram28_run32_eq : (box28249_11_gram28_run0.bind (run row28249Orientation.signs 15 0xb1a5b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a8)) = box28249_11_gram28_run32 := by decide +kernel

private theorem box28249_11_gram28_run : box28249_11_gram27_left.bind (run row28249Orientation.signs 47 0xb1a5b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a863976097b0627632ba906397609787a387937692b0627632b0a860977394719480a392737692ba81b7818741a1907190a970a370a27092703270974073407140) = box28249_11_gram28_run32 :=
  run_from_eq row28249Orientation.signs 32 15 0xb1a5b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a863976097b0627632ba906397609787a387937692b0627632b0a860977394719480a392737692ba81b7818741a1907190a970a370a27092703270974073407140 box28249_11_gram28_run0_eq (box28249_11_gram28_run32_eq)

private def box28249_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram28_run32 0 0 0 10 (-58111429477186) false).map Grid.toRows)
private def box28249_11_gram28_left : Option (Grid 12) := box28249_11_gram28_leftRows.map Grid.ofRows
private theorem box28249_11_gram28_left_eq : splitChild? row28249Orientation.signs box28249_11_gram28_run32 0 0 0 10 (-58111429477186) false = box28249_11_gram28_left := by decide +kernel

private def box28249_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram28_run32 0 0 0 10 (-58111429477186) true).map Grid.toRows)
private def box28249_11_gram28_right : Option (Grid 12) := box28249_11_gram28_rightRows.map Grid.ofRows
private theorem box28249_11_gram28_right_eq : splitChild? row28249Orientation.signs box28249_11_gram28_run32 0 0 0 10 (-58111429477186) true = box28249_11_gram28_right := by decide +kernel

private def box28249_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram28_left.bind (run row28249Orientation.signs 32 0xa3b2b3a2a370a270b3a873a8ba96b296a6b5b9a5a983a0836573a273a632763295a175a1ba90a190a3409510b0a880a3a9839543b06254a150a1b971a390a190a970a470a620))).map Grid.toRows)
private def box28249_11_gram29_run0 : Option (Grid 12) := box28249_11_gram29_run0Rows.map Grid.ofRows
private theorem box28249_11_gram29_run0_eq : (box28249_11_gram28_left.bind (run row28249Orientation.signs 32 0xa3b2b3a2a370a270b3a873a8ba96b296a6b5b9a5a983a0836573a273a632763295a175a1ba90a190a3409510b0a880a3a9839543b06254a150a1b971a390a190a970a470a620)) = box28249_11_gram29_run0 := by decide +kernel

private def box28249_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram29_run0.bind (run row28249Orientation.signs 3 0xa3b2b3a2a370))).map Grid.toRows)
private def box28249_11_gram29_run32 : Option (Grid 12) := box28249_11_gram29_run32Rows.map Grid.ofRows
private theorem box28249_11_gram29_run32_eq : (box28249_11_gram29_run0.bind (run row28249Orientation.signs 3 0xa3b2b3a2a370)) = box28249_11_gram29_run32 := by decide +kernel

private theorem box28249_11_gram29_run : box28249_11_gram28_left.bind (run row28249Orientation.signs 35 0xa3b2b3a2a370a270b3a873a8ba96b296a6b5b9a5a983a0836573a273a632763295a175a1ba90a190a3409510b0a880a3a9839543b06254a150a1b971a390a190a970a470a620) = box28249_11_gram29_run32 :=
  run_from_eq row28249Orientation.signs 32 3 0xa3b2b3a2a370a270b3a873a8ba96b296a6b5b9a5a983a0836573a273a632763295a175a1ba90a190a3409510b0a880a3a9839543b06254a150a1b971a390a190a970a470a620 box28249_11_gram29_run0_eq (box28249_11_gram29_run32_eq)

def box28249_11_gram29 : Tree 12 := .close 35 0xa3b2b3a2a370a270b3a873a8ba96b296a6b5b9a5a983a0836573a273a632763295a175a1ba90a190a3409510b0a880a3a9839543b06254a150a1b971a390a190a970a470a620
private theorem box28249_11_gram29_checked : box28249_11_gram29.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram29_run (by decide +kernel)

private def box28249_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram28_right.bind (run row28249Orientation.signs 32 0xa0b9b084b4938493b3a2b091b981b4819840b3a8ba96b296a6b5b1a584936573a632763275a1b97192a0ba90a190a9409840b7a8b0a86397b796b4a5b1a587a380a3b062763254a1b971ba90a190a970a470a370a270a620))).map Grid.toRows)
private def box28249_11_gram30_run0 : Option (Grid 12) := box28249_11_gram30_run0Rows.map Grid.ofRows
private theorem box28249_11_gram30_run0_eq : (box28249_11_gram28_right.bind (run row28249Orientation.signs 32 0xa0b9b084b4938493b3a2b091b981b4819840b3a8ba96b296a6b5b1a584936573a632763275a1b97192a0ba90a190a9409840b7a8b0a86397b796b4a5b1a587a380a3b062763254a1b971ba90a190a970a470a370a270a620)) = box28249_11_gram30_run0 := by decide +kernel

private def box28249_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram30_run0.bind (run row28249Orientation.signs 12 0xa0b9b084b4938493b3a2b091b981b4819840b3a8ba96b296))).map Grid.toRows)
private def box28249_11_gram30_run32 : Option (Grid 12) := box28249_11_gram30_run32Rows.map Grid.ofRows
private theorem box28249_11_gram30_run32_eq : (box28249_11_gram30_run0.bind (run row28249Orientation.signs 12 0xa0b9b084b4938493b3a2b091b981b4819840b3a8ba96b296)) = box28249_11_gram30_run32 := by decide +kernel

private theorem box28249_11_gram30_run : box28249_11_gram28_right.bind (run row28249Orientation.signs 44 0xa0b9b084b4938493b3a2b091b981b4819840b3a8ba96b296a6b5b1a584936573a632763275a1b97192a0ba90a190a9409840b7a8b0a86397b796b4a5b1a587a380a3b062763254a1b971ba90a190a970a470a370a270a620) = box28249_11_gram30_run32 :=
  run_from_eq row28249Orientation.signs 32 12 0xa0b9b084b4938493b3a2b091b981b4819840b3a8ba96b296a6b5b1a584936573a632763275a1b97192a0ba90a190a9409840b7a8b0a86397b796b4a5b1a587a380a3b062763254a1b971ba90a190a970a470a370a270a620 box28249_11_gram30_run0_eq (box28249_11_gram30_run32_eq)

def box28249_11_gram30 : Tree 12 := .close 44 0xa0b9b084b4938493b3a2b091b981b4819840b3a8ba96b296a6b5b1a584936573a632763275a1b97192a0ba90a190a9409840b7a8b0a86397b796b4a5b1a587a380a3b062763254a1b971ba90a190a970a470a370a270a620
private theorem box28249_11_gram30_checked : box28249_11_gram30.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram30_run (by decide +kernel)

def box28249_11_gram28 : Tree 12 := .split 47 0xb1a5b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a863976097b0627632ba906397609787a387937692b0627632b0a860977394719480a392737692ba81b7818741a1907190a970a370a27092703270974073407140 0 10 (-58111429477186) box28249_11_gram29 box28249_11_gram30
private theorem box28249_11_gram28_checked : box28249_11_gram28.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box28249_11_gram28_run box28249_11_gram28_left_eq box28249_11_gram28_right_eq box28249_11_gram29_checked box28249_11_gram30_checked

private def box28249_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram27_right.bind (run row28249Orientation.signs 17 0x9510b1a5ba81a190a970974071407032a37032707032327050739743703232707320))).map Grid.toRows)
private def box28249_11_gram31_run0 : Option (Grid 12) := box28249_11_gram31_run0Rows.map Grid.ofRows
private theorem box28249_11_gram31_run0_eq : (box28249_11_gram27_right.bind (run row28249Orientation.signs 17 0x9510b1a5ba81a190a970974071407032a37032707032327050739743703232707320)) = box28249_11_gram31_run0 := by decide +kernel

private theorem box28249_11_gram31_run : box28249_11_gram27_right.bind (run row28249Orientation.signs 17 0x9510b1a5ba81a190a970974071407032a37032707032327050739743703232707320) = box28249_11_gram31_run0 :=
  box28249_11_gram31_run0_eq

private def box28249_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram31_run0 0 0 0 10 (-58111429477186) false).map Grid.toRows)
private def box28249_11_gram31_left : Option (Grid 12) := box28249_11_gram31_leftRows.map Grid.ofRows
private theorem box28249_11_gram31_left_eq : splitChild? row28249Orientation.signs box28249_11_gram31_run0 0 0 0 10 (-58111429477186) false = box28249_11_gram31_left := by decide +kernel

private def box28249_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_11_gram31_run0 0 0 0 10 (-58111429477186) true).map Grid.toRows)
private def box28249_11_gram31_right : Option (Grid 12) := box28249_11_gram31_rightRows.map Grid.ofRows
private theorem box28249_11_gram31_right_eq : splitChild? row28249Orientation.signs box28249_11_gram31_run0 0 0 0 10 (-58111429477186) true = box28249_11_gram31_right := by decide +kernel

private def box28249_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram31_left.bind (run row28249Orientation.signs 32 0x21b8b1a5ba8282b1ba2182a02130b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130))).map Grid.toRows)
private def box28249_11_gram32_run0 : Option (Grid 12) := box28249_11_gram32_run0Rows.map Grid.ofRows
private theorem box28249_11_gram32_run0_eq : (box28249_11_gram31_left.bind (run row28249Orientation.signs 32 0x21b8b1a5ba8282b1ba2182a02130b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130)) = box28249_11_gram32_run0 := by decide +kernel

private def box28249_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram32_run0.bind (run row28249Orientation.signs 4 0x21b8b1a5ba8282b1))).map Grid.toRows)
private def box28249_11_gram32_run32 : Option (Grid 12) := box28249_11_gram32_run32Rows.map Grid.ofRows
private theorem box28249_11_gram32_run32_eq : (box28249_11_gram32_run0.bind (run row28249Orientation.signs 4 0x21b8b1a5ba8282b1)) = box28249_11_gram32_run32 := by decide +kernel

private theorem box28249_11_gram32_run : box28249_11_gram31_left.bind (run row28249Orientation.signs 36 0x21b8b1a5ba8282b1ba2182a02130b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130) = box28249_11_gram32_run32 :=
  run_from_eq row28249Orientation.signs 32 4 0x21b8b1a5ba8282b1ba2182a02130b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130 box28249_11_gram32_run0_eq (box28249_11_gram32_run32_eq)

def box28249_11_gram32 : Tree 12 := .close 36 0x21b8b1a5ba8282b1ba2182a02130b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130
private theorem box28249_11_gram32_checked : box28249_11_gram32.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box28249_11_gram32_run (by decide +kernel)

private def box28249_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram31_right.bind (run row28249Orientation.signs 30 0xa3b2b38282b1b391b981b281b92182709840213082a7b296b9a5b1a587a380a321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130))).map Grid.toRows)
private def box28249_11_gram33_run0 : Option (Grid 12) := box28249_11_gram33_run0Rows.map Grid.ofRows
private theorem box28249_11_gram33_run0_eq : (box28249_11_gram31_right.bind (run row28249Orientation.signs 30 0xa3b2b38282b1b391b981b281b92182709840213082a7b296b9a5b1a587a380a321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130)) = box28249_11_gram33_run0 := by decide +kernel

private theorem box28249_11_gram33_run : box28249_11_gram31_right.bind (run row28249Orientation.signs 30 0xa3b2b38282b1b391b981b281b92182709840213082a7b296b9a5b1a587a380a321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130) = box28249_11_gram33_run0 :=
  box28249_11_gram33_run0_eq

def box28249_11_gram33 : Tree 12 := .close 30 0xa3b2b38282b1b391b981b281b92182709840213082a7b296b9a5b1a587a380a321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130
private theorem box28249_11_gram33_checked : box28249_11_gram33.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram33_run (by decide +kernel)

def box28249_11_gram31 : Tree 12 := .split 17 0x9510b1a5ba81a190a970974071407032a37032707032327050739743703232707320 0 10 (-58111429477186) box28249_11_gram32 box28249_11_gram33
private theorem box28249_11_gram31_checked : box28249_11_gram31.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram31_run box28249_11_gram31_left_eq box28249_11_gram31_right_eq box28249_11_gram32_checked box28249_11_gram33_checked

def box28249_11_gram27 : Tree 12 := .split 1 0xa430 0 7 (108115453268357) box28249_11_gram28 box28249_11_gram31
private theorem box28249_11_gram27_checked : box28249_11_gram27.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box28249_11_gram27_run box28249_11_gram27_left_eq box28249_11_gram27_right_eq box28249_11_gram28_checked box28249_11_gram31_checked

private def box28249_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_11_gram26_right.bind (run row28249Orientation.signs 20 0x98b1b981b1a5b9a0ba90a190a94081309810b0a880a3a073ba8173a0a190a970a470a370a940a430))).map Grid.toRows)
private def box28249_11_gram34_run0 : Option (Grid 12) := box28249_11_gram34_run0Rows.map Grid.ofRows
private theorem box28249_11_gram34_run0_eq : (box28249_11_gram26_right.bind (run row28249Orientation.signs 20 0x98b1b981b1a5b9a0ba90a190a94081309810b0a880a3a073ba8173a0a190a970a470a370a940a430)) = box28249_11_gram34_run0 := by decide +kernel

private theorem box28249_11_gram34_run : box28249_11_gram26_right.bind (run row28249Orientation.signs 20 0x98b1b981b1a5b9a0ba90a190a94081309810b0a880a3a073ba8173a0a190a970a470a370a940a430) = box28249_11_gram34_run0 :=
  box28249_11_gram34_run0_eq

def box28249_11_gram34 : Tree 12 := .close 20 0x98b1b981b1a5b9a0ba90a190a94081309810b0a880a3a073ba8173a0a190a970a470a370a940a430
private theorem box28249_11_gram34_checked : box28249_11_gram34.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box28249_11_gram34_run (by decide +kernel)

def box28249_11_gram26 : Tree 12 := .split 6 0x974070323270a07370323270 0 10 (-34342758991728) box28249_11_gram27 box28249_11_gram34
private theorem box28249_11_gram26_checked : box28249_11_gram26.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram26_run box28249_11_gram26_left_eq box28249_11_gram26_right_eq box28249_11_gram27_checked box28249_11_gram34_checked

def box28249_11_gram22 : Tree 12 := .split 1 0xa930 0 7 (81316881719244) box28249_11_gram23 box28249_11_gram26
private theorem box28249_11_gram22_checked : box28249_11_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_11_gram22_run box28249_11_gram22_left_eq box28249_11_gram22_right_eq box28249_11_gram23_checked box28249_11_gram26_checked

def box28249_11_gram0 : Tree 12 := .split 7 0x639075a3a083a273904395318230 0 10 (-81880099962643) box28249_11_gram1 box28249_11_gram22
private theorem box28249_11_gram0_checked : box28249_11_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_11_start = true :=
  Tree.checkToFrom_split_eq box28249_11_gram0_run box28249_11_gram0_left_eq box28249_11_gram0_right_eq box28249_11_gram1_checked box28249_11_gram22_checked

def box28249_11 : CoherenceTree 12 := .box box28249_11_gram0

theorem box28249_11_checked : box28249_11.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box28249_11_gram0)
    box28249_11_start_eq box28249_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
