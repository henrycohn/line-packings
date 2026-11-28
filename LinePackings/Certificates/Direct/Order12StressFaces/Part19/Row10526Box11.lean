module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10526_11_start : Option (Grid 12) := box10526_11_startRows.map Grid.ofRows
private theorem box10526_11_start_eq : (some (angleStart row10526Pattern row10526Cuts (207851678114774, 208221114021707))) = box10526_11_start := by decide +kernel

private def box10526_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_start.bind (run row10526Orientation.signs 5 0xa0837263326021303210))).map Grid.toRows)
private def box10526_11_gram0_run0 : Option (Grid 12) := box10526_11_gram0_run0Rows.map Grid.ofRows
private theorem box10526_11_gram0_run0_eq : (box10526_11_start.bind (run row10526Orientation.signs 5 0xa0837263326021303210)) = box10526_11_gram0_run0 := by decide +kernel

private theorem box10526_11_gram0_run : box10526_11_start.bind (run row10526Orientation.signs 5 0xa0837263326021303210) = box10526_11_gram0_run0 :=
  box10526_11_gram0_run0_eq

private def box10526_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram0_run0 0 0 4 7 (-115052523533645) false).map Grid.toRows)
private def box10526_11_gram0_left : Option (Grid 12) := box10526_11_gram0_leftRows.map Grid.ofRows
private theorem box10526_11_gram0_left_eq : splitChild? row10526Orientation.signs box10526_11_gram0_run0 0 0 4 7 (-115052523533645) false = box10526_11_gram0_left := by decide +kernel

private def box10526_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram0_run0 0 0 4 7 (-115052523533645) true).map Grid.toRows)
private def box10526_11_gram0_right : Option (Grid 12) := box10526_11_gram0_rightRows.map Grid.ofRows
private theorem box10526_11_gram0_right_eq : splitChild? row10526Orientation.signs box10526_11_gram0_run0 0 0 4 7 (-115052523533645) true = box10526_11_gram0_right := by decide +kernel

private def box10526_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram0_left.bind (run row10526Orientation.signs 5 0xb183648775b4b3748174))).map Grid.toRows)
private def box10526_11_gram1_run0 : Option (Grid 12) := box10526_11_gram1_run0Rows.map Grid.ofRows
private theorem box10526_11_gram1_run0_eq : (box10526_11_gram0_left.bind (run row10526Orientation.signs 5 0xb183648775b4b3748174)) = box10526_11_gram1_run0 := by decide +kernel

private theorem box10526_11_gram1_run : box10526_11_gram0_left.bind (run row10526Orientation.signs 5 0xb183648775b4b3748174) = box10526_11_gram1_run0 :=
  box10526_11_gram1_run0_eq

private def box10526_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram1_run0 0 0 3 4 (88052883302557) false).map Grid.toRows)
private def box10526_11_gram1_left : Option (Grid 12) := box10526_11_gram1_leftRows.map Grid.ofRows
private theorem box10526_11_gram1_left_eq : splitChild? row10526Orientation.signs box10526_11_gram1_run0 0 0 3 4 (88052883302557) false = box10526_11_gram1_left := by decide +kernel

private def box10526_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram1_run0 0 0 3 4 (88052883302557) true).map Grid.toRows)
private def box10526_11_gram1_right : Option (Grid 12) := box10526_11_gram1_rightRows.map Grid.ofRows
private theorem box10526_11_gram1_right_eq : splitChild? row10526Orientation.signs box10526_11_gram1_run0 0 0 3 4 (88052883302557) true = box10526_11_gram1_right := by decide +kernel

private def box10526_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram1_left.bind (run row10526Orientation.signs 24 0x70838743b043b4714031438053b7b1836184b374a04140314380a687a1838743814380434031438076944083804374b1))).map Grid.toRows)
private def box10526_11_gram2_run0 : Option (Grid 12) := box10526_11_gram2_run0Rows.map Grid.ofRows
private theorem box10526_11_gram2_run0_eq : (box10526_11_gram1_left.bind (run row10526Orientation.signs 24 0x70838743b043b4714031438053b7b1836184b374a04140314380a687a1838743814380434031438076944083804374b1)) = box10526_11_gram2_run0 := by decide +kernel

private theorem box10526_11_gram2_run : box10526_11_gram1_left.bind (run row10526Orientation.signs 24 0x70838743b043b4714031438053b7b1836184b374a04140314380a687a1838743814380434031438076944083804374b1) = box10526_11_gram2_run0 :=
  box10526_11_gram2_run0_eq

private def box10526_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram2_run0 0 0 4 7 (-133706578445536) false).map Grid.toRows)
private def box10526_11_gram2_left : Option (Grid 12) := box10526_11_gram2_leftRows.map Grid.ofRows
private theorem box10526_11_gram2_left_eq : splitChild? row10526Orientation.signs box10526_11_gram2_run0 0 0 4 7 (-133706578445536) false = box10526_11_gram2_left := by decide +kernel

private def box10526_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram2_run0 0 0 4 7 (-133706578445536) true).map Grid.toRows)
private def box10526_11_gram2_right : Option (Grid 12) := box10526_11_gram2_rightRows.map Grid.ofRows
private theorem box10526_11_gram2_right_eq : splitChild? row10526Orientation.signs box10526_11_gram2_run0 0 0 4 7 (-133706578445536) true = box10526_11_gram2_right := by decide +kernel

private def box10526_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174))).map Grid.toRows)
private def box10526_11_gram3_run0 : Option (Grid 12) := box10526_11_gram3_run0Rows.map Grid.ofRows
private theorem box10526_11_gram3_run0_eq : (box10526_11_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174)) = box10526_11_gram3_run0 := by decide +kernel

private theorem box10526_11_gram3_run : box10526_11_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174) = box10526_11_gram3_run0 :=
  box10526_11_gram3_run0_eq

def box10526_11_gram3 : Tree 12 := .close 3 0xb831b374b174
private theorem box10526_11_gram3_checked : box10526_11_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_11_gram3_run (by decide +kernel)

private def box10526_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram2_right.bind (run row10526Orientation.signs 22 0xa3b7ba94ba40b9a7a043ba40a3b7ba94a043a3b7b9a7ba40a04395a754a7a09770b490a4ba94a694a974b074))).map Grid.toRows)
private def box10526_11_gram4_run0 : Option (Grid 12) := box10526_11_gram4_run0Rows.map Grid.ofRows
private theorem box10526_11_gram4_run0_eq : (box10526_11_gram2_right.bind (run row10526Orientation.signs 22 0xa3b7ba94ba40b9a7a043ba40a3b7ba94a043a3b7b9a7ba40a04395a754a7a09770b490a4ba94a694a974b074)) = box10526_11_gram4_run0 := by decide +kernel

private theorem box10526_11_gram4_run : box10526_11_gram2_right.bind (run row10526Orientation.signs 22 0xa3b7ba94ba40b9a7a043ba40a3b7ba94a043a3b7b9a7ba40a04395a754a7a09770b490a4ba94a694a974b074) = box10526_11_gram4_run0 :=
  box10526_11_gram4_run0_eq

private def box10526_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram4_run0 0 0 3 4 (70776108489208) false).map Grid.toRows)
private def box10526_11_gram4_left : Option (Grid 12) := box10526_11_gram4_leftRows.map Grid.ofRows
private theorem box10526_11_gram4_left_eq : splitChild? row10526Orientation.signs box10526_11_gram4_run0 0 0 3 4 (70776108489208) false = box10526_11_gram4_left := by decide +kernel

private def box10526_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram4_run0 0 0 3 4 (70776108489208) true).map Grid.toRows)
private def box10526_11_gram4_right : Option (Grid 12) := box10526_11_gram4_rightRows.map Grid.ofRows
private theorem box10526_11_gram4_right_eq : splitChild? row10526Orientation.signs box10526_11_gram4_run0 0 0 3 4 (70776108489208) true = box10526_11_gram4_right := by decide +kernel

private def box10526_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram4_left.bind (run row10526Orientation.signs 5 0x81434381814343104083))).map Grid.toRows)
private def box10526_11_gram5_run0 : Option (Grid 12) := box10526_11_gram5_run0Rows.map Grid.ofRows
private theorem box10526_11_gram5_run0_eq : (box10526_11_gram4_left.bind (run row10526Orientation.signs 5 0x81434381814343104083)) = box10526_11_gram5_run0 := by decide +kernel

private theorem box10526_11_gram5_run : box10526_11_gram4_left.bind (run row10526Orientation.signs 5 0x81434381814343104083) = box10526_11_gram5_run0 :=
  box10526_11_gram5_run0_eq

def box10526_11_gram5 : Tree 12 := .close 5 0x81434381814343104083
private theorem box10526_11_gram5_checked : box10526_11_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_11_gram5_run (by decide +kernel)

private def box10526_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram4_right.bind (run row10526Orientation.signs 32 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183a183b643b043506260327691b4803260ba40a84063b853b7b6a7a68770b493a4a69461846084b374b07465a364838743b6438143b043a0438043704376914031))).map Grid.toRows)
private def box10526_11_gram6_run0 : Option (Grid 12) := box10526_11_gram6_run0Rows.map Grid.ofRows
private theorem box10526_11_gram6_run0_eq : (box10526_11_gram4_right.bind (run row10526Orientation.signs 32 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183a183b643b043506260327691b4803260ba40a84063b853b7b6a7a68770b493a4a69461846084b374b07465a364838743b6438143b043a0438043704376914031)) = box10526_11_gram6_run0 := by decide +kernel

private def box10526_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram6_run0.bind (run row10526Orientation.signs 32 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183))).map Grid.toRows)
private def box10526_11_gram6_run32 : Option (Grid 12) := box10526_11_gram6_run32Rows.map Grid.ofRows
private theorem box10526_11_gram6_run32_eq : (box10526_11_gram6_run0.bind (run row10526Orientation.signs 32 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183)) = box10526_11_gram6_run32 := by decide +kernel

private def box10526_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram6_run32.bind (run row10526Orientation.signs 28 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643))).map Grid.toRows)
private def box10526_11_gram6_run64 : Option (Grid 12) := box10526_11_gram6_run64Rows.map Grid.ofRows
private theorem box10526_11_gram6_run64_eq : (box10526_11_gram6_run32.bind (run row10526Orientation.signs 28 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643)) = box10526_11_gram6_run64 := by decide +kernel

private theorem box10526_11_gram6_run : box10526_11_gram4_right.bind (run row10526Orientation.signs 92 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183a183b643b043506260327691b4803260ba40a84063b853b7b6a7a68770b493a4a69461846084b374b07465a364838743b6438143b043a0438043704376914031) = box10526_11_gram6_run64 :=
  run_from_eq row10526Orientation.signs 32 60 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183a183b643b043506260327691b4803260ba40a84063b853b7b6a7a68770b493a4a69461846084b374b07465a364838743b6438143b043a0438043704376914031 box10526_11_gram6_run0_eq (run_from_eq row10526Orientation.signs 32 28 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183 box10526_11_gram6_run32_eq (box10526_11_gram6_run64_eq))

def box10526_11_gram6 : Tree 12 := .close 92 0x652060b8b0a550b465a354a3b643a0435062603254b0b480ba4053403240421063b8a3b7b6a7429653b450b4ba94a694608465a354a3b643b043a04350627691b4806170ba4053409230213053b950b963b860b8a3b7b9a7b6a7a687648795b493b471b470b491a490a4ba94a694a07487b365a36483b183a183b643b043506260327691b4803260ba40a84063b853b7b6a7a68770b493a4a69461846084b374b07465a364838743b6438143b043a0438043704376914031
private theorem box10526_11_gram6_checked : box10526_11_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_11_gram6_run (by decide +kernel)

def box10526_11_gram4 : Tree 12 := .split 22 0xa3b7ba94ba40b9a7a043ba40a3b7ba94a043a3b7b9a7ba40a04395a754a7a09770b490a4ba94a694a974b074 3 4 (70776108489208) box10526_11_gram5 box10526_11_gram6
private theorem box10526_11_gram4_checked : box10526_11_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_11_gram4_run box10526_11_gram4_left_eq box10526_11_gram4_right_eq box10526_11_gram5_checked box10526_11_gram6_checked

def box10526_11_gram2 : Tree 12 := .split 24 0x70838743b043b4714031438053b7b1836184b374a04140314380a687a1838743814380434031438076944083804374b1 4 7 (-133706578445536) box10526_11_gram3 box10526_11_gram4
private theorem box10526_11_gram2_checked : box10526_11_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_11_gram2_run box10526_11_gram2_left_eq box10526_11_gram2_right_eq box10526_11_gram3_checked box10526_11_gram4_checked

private def box10526_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram1_right.bind (run row10526Orientation.signs 1 0xb374))).map Grid.toRows)
private def box10526_11_gram7_run0 : Option (Grid 12) := box10526_11_gram7_run0Rows.map Grid.ofRows
private theorem box10526_11_gram7_run0_eq : (box10526_11_gram1_right.bind (run row10526Orientation.signs 1 0xb374)) = box10526_11_gram7_run0 := by decide +kernel

private theorem box10526_11_gram7_run : box10526_11_gram1_right.bind (run row10526Orientation.signs 1 0xb374) = box10526_11_gram7_run0 :=
  box10526_11_gram7_run0_eq

def box10526_11_gram7 : Tree 12 := .close 1 0xb374
private theorem box10526_11_gram7_checked : box10526_11_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_11_gram7_run (by decide +kernel)

def box10526_11_gram1 : Tree 12 := .split 5 0xb183648775b4b3748174 3 4 (88052883302557) box10526_11_gram2 box10526_11_gram7
private theorem box10526_11_gram1_checked : box10526_11_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_11_gram1_run box10526_11_gram1_left_eq box10526_11_gram1_right_eq box10526_11_gram2_checked box10526_11_gram7_checked

private def box10526_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram0_right.bind (run row10526Orientation.signs 9 0x403143804310403143804310403143804031))).map Grid.toRows)
private def box10526_11_gram8_run0 : Option (Grid 12) := box10526_11_gram8_run0Rows.map Grid.ofRows
private theorem box10526_11_gram8_run0_eq : (box10526_11_gram0_right.bind (run row10526Orientation.signs 9 0x403143804310403143804310403143804031)) = box10526_11_gram8_run0 := by decide +kernel

private theorem box10526_11_gram8_run : box10526_11_gram0_right.bind (run row10526Orientation.signs 9 0x403143804310403143804310403143804031) = box10526_11_gram8_run0 :=
  box10526_11_gram8_run0_eq

private def box10526_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram8_run0 0 0 3 4 (97285276063198) false).map Grid.toRows)
private def box10526_11_gram8_left : Option (Grid 12) := box10526_11_gram8_leftRows.map Grid.ofRows
private theorem box10526_11_gram8_left_eq : splitChild? row10526Orientation.signs box10526_11_gram8_run0 0 0 3 4 (97285276063198) false = box10526_11_gram8_left := by decide +kernel

private def box10526_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram8_run0 0 0 3 4 (97285276063198) true).map Grid.toRows)
private def box10526_11_gram8_right : Option (Grid 12) := box10526_11_gram8_rightRows.map Grid.ofRows
private theorem box10526_11_gram8_right_eq : splitChild? row10526Orientation.signs box10526_11_gram8_run0 0 0 3 4 (97285276063198) true = box10526_11_gram8_right := by decide +kernel

private def box10526_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram8_left.bind (run row10526Orientation.signs 3 0xa041a1838143))).map Grid.toRows)
private def box10526_11_gram9_run0 : Option (Grid 12) := box10526_11_gram9_run0Rows.map Grid.ofRows
private theorem box10526_11_gram9_run0_eq : (box10526_11_gram8_left.bind (run row10526Orientation.signs 3 0xa041a1838143)) = box10526_11_gram9_run0 := by decide +kernel

private theorem box10526_11_gram9_run : box10526_11_gram8_left.bind (run row10526Orientation.signs 3 0xa041a1838143) = box10526_11_gram9_run0 :=
  box10526_11_gram9_run0_eq

private def box10526_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram9_run0 0 0 4 7 (-70274246969372) false).map Grid.toRows)
private def box10526_11_gram9_left : Option (Grid 12) := box10526_11_gram9_leftRows.map Grid.ofRows
private theorem box10526_11_gram9_left_eq : splitChild? row10526Orientation.signs box10526_11_gram9_run0 0 0 4 7 (-70274246969372) false = box10526_11_gram9_left := by decide +kernel

private def box10526_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram9_run0 0 0 4 7 (-70274246969372) true).map Grid.toRows)
private def box10526_11_gram9_right : Option (Grid 12) := box10526_11_gram9_rightRows.map Grid.ofRows
private theorem box10526_11_gram9_right_eq : splitChild? row10526Orientation.signs box10526_11_gram9_run0 0 0 4 7 (-70274246969372) true = box10526_11_gram9_right := by decide +kernel

private def box10526_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram9_left.bind (run row10526Orientation.signs 2 0xa974b374))).map Grid.toRows)
private def box10526_11_gram10_run0 : Option (Grid 12) := box10526_11_gram10_run0Rows.map Grid.ofRows
private theorem box10526_11_gram10_run0_eq : (box10526_11_gram9_left.bind (run row10526Orientation.signs 2 0xa974b374)) = box10526_11_gram10_run0 := by decide +kernel

private theorem box10526_11_gram10_run : box10526_11_gram9_left.bind (run row10526Orientation.signs 2 0xa974b374) = box10526_11_gram10_run0 :=
  box10526_11_gram10_run0_eq

private def box10526_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram10_run0 0 0 3 4 (73812367589434) false).map Grid.toRows)
private def box10526_11_gram10_left : Option (Grid 12) := box10526_11_gram10_leftRows.map Grid.ofRows
private theorem box10526_11_gram10_left_eq : splitChild? row10526Orientation.signs box10526_11_gram10_run0 0 0 3 4 (73812367589434) false = box10526_11_gram10_left := by decide +kernel

private def box10526_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram10_run0 0 0 3 4 (73812367589434) true).map Grid.toRows)
private def box10526_11_gram10_right : Option (Grid 12) := box10526_11_gram10_rightRows.map Grid.ofRows
private theorem box10526_11_gram10_right_eq : splitChild? row10526Orientation.signs box10526_11_gram10_run0 0 0 3 4 (73812367589434) true = box10526_11_gram10_right := by decide +kernel

private def box10526_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram10_left.bind (run row10526Orientation.signs 32 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a043704360327691438064706170764032402130421091a470838743a14370436032769180313240a1402130429670a4a694b3846184648392638143a04343803260421093a47694608464834083b0738043))).map Grid.toRows)
private def box10526_11_gram11_run0 : Option (Grid 12) := box10526_11_gram11_run0Rows.map Grid.ofRows
private theorem box10526_11_gram11_run0_eq : (box10526_11_gram10_left.bind (run row10526Orientation.signs 32 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a043704360327691438064706170764032402130421091a470838743a14370436032769180313240a1402130429670a4a694b3846184648392638143a04343803260421093a47694608464834083b0738043)) = box10526_11_gram11_run0 := by decide +kernel

private def box10526_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram11_run0.bind (run row10526Orientation.signs 32 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a04370436032769143806470617076403240))).map Grid.toRows)
private def box10526_11_gram11_run32 : Option (Grid 12) := box10526_11_gram11_run32Rows.map Grid.ofRows
private theorem box10526_11_gram11_run32_eq : (box10526_11_gram11_run0.bind (run row10526Orientation.signs 32 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a04370436032769143806470617076403240)) = box10526_11_gram11_run32 := by decide +kernel

private def box10526_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram11_run32.bind (run row10526Orientation.signs 32 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a8))).map Grid.toRows)
private def box10526_11_gram11_run64 : Option (Grid 12) := box10526_11_gram11_run64Rows.map Grid.ofRows
private theorem box10526_11_gram11_run64_eq : (box10526_11_gram11_run32.bind (run row10526Orientation.signs 32 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a8)) = box10526_11_gram11_run64 := by decide +kernel

private def box10526_11_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram11_run64.bind (run row10526Orientation.signs 21 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243))).map Grid.toRows)
private def box10526_11_gram11_run96 : Option (Grid 12) := box10526_11_gram11_run96Rows.map Grid.ofRows
private theorem box10526_11_gram11_run96_eq : (box10526_11_gram11_run64.bind (run row10526Orientation.signs 21 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243)) = box10526_11_gram11_run96 := by decide +kernel

private theorem box10526_11_gram11_run : box10526_11_gram10_left.bind (run row10526Orientation.signs 117 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a043704360327691438064706170764032402130421091a470838743a14370436032769180313240a1402130429670a4a694b3846184648392638143a04343803260421093a47694608464834083b0738043) = box10526_11_gram11_run96 :=
  run_from_eq row10526Orientation.signs 32 85 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a043704360327691438064706170764032402130421091a470838743a14370436032769180313240a1402130429670a4a694b3846184648392638143a04343803260421093a47694608464834083b0738043 box10526_11_gram11_run0_eq (run_from_eq row10526Orientation.signs 32 53 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a04370436032769143806470617076403240 box10526_11_gram11_run32_eq (run_from_eq row10526Orientation.signs 32 21 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a8 box10526_11_gram11_run64_eq (box10526_11_gram11_run96_eq)))

def box10526_11_gram11 : Tree 12 := .close 117 0x32a772a6a2b5b2a572a4b243a243724374a2a342a6324280ba407240324082a6a2b542a34263a643b243b042a63282a042a03240a2b54263b243423132402130421042636470ba40a84032402130421042967063a04360327691438064706170926032402130421072a842966184b0846084603276918031647061709260324021304210429691a490a46184608470838743a1438143b043a043704360327691438064706170764032402130421091a470838743a14370436032769180313240a1402130429670a4a694b3846184648392638143a04343803260421093a47694608464834083b0738043
private theorem box10526_11_gram11_checked : box10526_11_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box10526_11_gram11_run (by decide +kernel)

private def box10526_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram10_right.bind (run row10526Orientation.signs 13 0x21303260603276b9618442a36483b073b6438143704360434031))).map Grid.toRows)
private def box10526_11_gram12_run0 : Option (Grid 12) := box10526_11_gram12_run0Rows.map Grid.ofRows
private theorem box10526_11_gram12_run0_eq : (box10526_11_gram10_right.bind (run row10526Orientation.signs 13 0x21303260603276b9618442a36483b073b6438143704360434031)) = box10526_11_gram12_run0 := by decide +kernel

private theorem box10526_11_gram12_run : box10526_11_gram10_right.bind (run row10526Orientation.signs 13 0x21303260603276b9618442a36483b073b6438143704360434031) = box10526_11_gram12_run0 :=
  box10526_11_gram12_run0_eq

private def box10526_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram12_run0 0 0 4 7 (-92663385251509) false).map Grid.toRows)
private def box10526_11_gram12_left : Option (Grid 12) := box10526_11_gram12_leftRows.map Grid.ofRows
private theorem box10526_11_gram12_left_eq : splitChild? row10526Orientation.signs box10526_11_gram12_run0 0 0 4 7 (-92663385251509) false = box10526_11_gram12_left := by decide +kernel

private def box10526_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram12_run0 0 0 4 7 (-92663385251509) true).map Grid.toRows)
private def box10526_11_gram12_right : Option (Grid 12) := box10526_11_gram12_rightRows.map Grid.ofRows
private theorem box10526_11_gram12_right_eq : splitChild? row10526Orientation.signs box10526_11_gram12_run0 0 0 4 7 (-92663385251509) true = box10526_11_gram12_right := by decide +kernel

private def box10526_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram12_left.bind (run row10526Orientation.signs 5 0xb18375b4a974b374a174))).map Grid.toRows)
private def box10526_11_gram13_run0 : Option (Grid 12) := box10526_11_gram13_run0Rows.map Grid.ofRows
private theorem box10526_11_gram13_run0_eq : (box10526_11_gram12_left.bind (run row10526Orientation.signs 5 0xb18375b4a974b374a174)) = box10526_11_gram13_run0 := by decide +kernel

private theorem box10526_11_gram13_run : box10526_11_gram12_left.bind (run row10526Orientation.signs 5 0xb18375b4a974b374a174) = box10526_11_gram13_run0 :=
  box10526_11_gram13_run0_eq

private def box10526_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram13_run0 0 0 3 4 (85548821826316) false).map Grid.toRows)
private def box10526_11_gram13_left : Option (Grid 12) := box10526_11_gram13_leftRows.map Grid.ofRows
private theorem box10526_11_gram13_left_eq : splitChild? row10526Orientation.signs box10526_11_gram13_run0 0 0 3 4 (85548821826316) false = box10526_11_gram13_left := by decide +kernel

private def box10526_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram13_run0 0 0 3 4 (85548821826316) true).map Grid.toRows)
private def box10526_11_gram13_right : Option (Grid 12) := box10526_11_gram13_rightRows.map Grid.ofRows
private theorem box10526_11_gram13_right_eq : splitChild? row10526Orientation.signs box10526_11_gram13_run0 0 0 3 4 (85548821826316) true = box10526_11_gram13_right := by decide +kernel

private def box10526_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram13_left.bind (run row10526Orientation.signs 20 0x423121303240423142107691213091a4a143ba403240a1404210618464838143b043a04380434031))).map Grid.toRows)
private def box10526_11_gram14_run0 : Option (Grid 12) := box10526_11_gram14_run0Rows.map Grid.ofRows
private theorem box10526_11_gram14_run0_eq : (box10526_11_gram13_left.bind (run row10526Orientation.signs 20 0x423121303240423142107691213091a4a143ba403240a1404210618464838143b043a04380434031)) = box10526_11_gram14_run0 := by decide +kernel

private theorem box10526_11_gram14_run : box10526_11_gram13_left.bind (run row10526Orientation.signs 20 0x423121303240423142107691213091a4a143ba403240a1404210618464838143b043a04380434031) = box10526_11_gram14_run0 :=
  box10526_11_gram14_run0_eq

private def box10526_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram14_run0 0 0 4 7 (-103857954392577) false).map Grid.toRows)
private def box10526_11_gram14_left : Option (Grid 12) := box10526_11_gram14_leftRows.map Grid.ofRows
private theorem box10526_11_gram14_left_eq : splitChild? row10526Orientation.signs box10526_11_gram14_run0 0 0 4 7 (-103857954392577) false = box10526_11_gram14_left := by decide +kernel

private def box10526_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram14_run0 0 0 4 7 (-103857954392577) true).map Grid.toRows)
private def box10526_11_gram14_right : Option (Grid 12) := box10526_11_gram14_rightRows.map Grid.ofRows
private theorem box10526_11_gram14_right_eq : splitChild? row10526Orientation.signs box10526_11_gram14_run0 0 0 4 7 (-103857954392577) true = box10526_11_gram14_right := by decide +kernel

private def box10526_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram14_left.bind (run row10526Orientation.signs 32 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7b9a7b6a7429690a4ba94a6946084a074b643b043704376914231b4803240923053b7b9a795a754a775b470b493a491a490a4ba94a974b3749374a174b0747043))).map Grid.toRows)
private def box10526_11_gram15_run0 : Option (Grid 12) := box10526_11_gram15_run0Rows.map Grid.ofRows
private theorem box10526_11_gram15_run0_eq : (box10526_11_gram14_left.bind (run row10526Orientation.signs 32 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7b9a7b6a7429690a4ba94a6946084a074b643b043704376914231b4803240923053b7b9a795a754a775b470b493a491a490a4ba94a974b3749374a174b0747043)) = box10526_11_gram15_run0 := by decide +kernel

private def box10526_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram15_run0.bind (run row10526Orientation.signs 32 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7))).map Grid.toRows)
private def box10526_11_gram15_run32 : Option (Grid 12) := box10526_11_gram15_run32Rows.map Grid.ofRows
private theorem box10526_11_gram15_run32_eq : (box10526_11_gram15_run0.bind (run row10526Orientation.signs 32 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7)) = box10526_11_gram15_run32 := by decide +kernel

private def box10526_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram15_run32.bind (run row10526Orientation.signs 8 0xb05454a350a353a250a2a3425342a042))).map Grid.toRows)
private def box10526_11_gram15_run64 : Option (Grid 12) := box10526_11_gram15_run64Rows.map Grid.ofRows
private theorem box10526_11_gram15_run64_eq : (box10526_11_gram15_run32.bind (run row10526Orientation.signs 8 0xb05454a350a353a250a2a3425342a042)) = box10526_11_gram15_run64 := by decide +kernel

private theorem box10526_11_gram15_run : box10526_11_gram14_left.bind (run row10526Orientation.signs 72 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7b9a7b6a7429690a4ba94a6946084a074b643b043704376914231b4803240923053b7b9a795a754a775b470b493a491a490a4ba94a974b3749374a174b0747043) = box10526_11_gram15_run64 :=
  run_from_eq row10526Orientation.signs 32 40 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7b9a7b6a7429690a4ba94a6946084a074b643b043704376914231b4803240923053b7b9a795a754a775b470b493a491a490a4ba94a974b3749374a174b0747043 box10526_11_gram15_run0_eq (run_from_eq row10526Orientation.signs 32 8 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7 box10526_11_gram15_run32_eq (box10526_11_gram15_run64_eq))

def box10526_11_gram15 : Tree 12 := .close 72 0xb05454a350a353a250a2a3425342a042a2804280324053b9a3b7b9a782a64286a2b595b4ba94a69482a042a0ba40b240a6204296a2b582a3648360324231b480ba40a840b24032409230213063b8a3b7b9a7b6a7429690a4ba94a6946084a074b643b043704376914231b4803240923053b7b9a795a754a775b470b493a491a490a4ba94a974b3749374a174b0747043
private theorem box10526_11_gram15_checked : box10526_11_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box10526_11_gram15_run (by decide +kernel)

private def box10526_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram14_right.bind (run row10526Orientation.signs 32 0x312032a8218782a672a6a2b572b5b2a5a69482a3a2637691647061707260b240324063b8b6a7a39793764276a69461846084937487436032b6917691423172903290647061709260a840874076402130b9a793a491a490a4ba74a974a3749374b174a1746174b074a07460747143704360323240))).map Grid.toRows)
private def box10526_11_gram16_run0 : Option (Grid 12) := box10526_11_gram16_run0Rows.map Grid.ofRows
private theorem box10526_11_gram16_run0_eq : (box10526_11_gram14_right.bind (run row10526Orientation.signs 32 0x312032a8218782a672a6a2b572b5b2a5a69482a3a2637691647061707260b240324063b8b6a7a39793764276a69461846084937487436032b6917691423172903290647061709260a840874076402130b9a793a491a490a4ba74a974a3749374b174a1746174b074a07460747143704360323240)) = box10526_11_gram16_run0 := by decide +kernel

private def box10526_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram16_run0.bind (run row10526Orientation.signs 26 0x312032a8218782a672a6a2b572b5b2a5a69482a3a2637691647061707260b240324063b8b6a7a39793764276a694618460849374))).map Grid.toRows)
private def box10526_11_gram16_run32 : Option (Grid 12) := box10526_11_gram16_run32Rows.map Grid.ofRows
private theorem box10526_11_gram16_run32_eq : (box10526_11_gram16_run0.bind (run row10526Orientation.signs 26 0x312032a8218782a672a6a2b572b5b2a5a69482a3a2637691647061707260b240324063b8b6a7a39793764276a694618460849374)) = box10526_11_gram16_run32 := by decide +kernel

private theorem box10526_11_gram16_run : box10526_11_gram14_right.bind (run row10526Orientation.signs 58 0x312032a8218782a672a6a2b572b5b2a5a69482a3a2637691647061707260b240324063b8b6a7a39793764276a69461846084937487436032b6917691423172903290647061709260a840874076402130b9a793a491a490a4ba74a974a3749374b174a1746174b074a07460747143704360323240) = box10526_11_gram16_run32 :=
  run_from_eq row10526Orientation.signs 32 26 0x312032a8218782a672a6a2b572b5b2a5a69482a3a2637691647061707260b240324063b8b6a7a39793764276a69461846084937487436032b6917691423172903290647061709260a840874076402130b9a793a491a490a4ba74a974a3749374b174a1746174b074a07460747143704360323240 box10526_11_gram16_run0_eq (box10526_11_gram16_run32_eq)

def box10526_11_gram16 : Tree 12 := .close 58 0x312032a8218782a672a6a2b572b5b2a5a69482a3a2637691647061707260b240324063b8b6a7a39793764276a69461846084937487436032b6917691423172903290647061709260a840874076402130b9a793a491a490a4ba74a974a3749374b174a1746174b074a07460747143704360323240
private theorem box10526_11_gram16_checked : box10526_11_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box10526_11_gram16_run (by decide +kernel)

def box10526_11_gram14 : Tree 12 := .split 20 0x423121303240423142107691213091a4a143ba403240a1404210618464838143b043a04380434031 4 7 (-103857954392577) box10526_11_gram15 box10526_11_gram16
private theorem box10526_11_gram14_checked : box10526_11_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box10526_11_gram14_run box10526_11_gram14_left_eq box10526_11_gram14_right_eq box10526_11_gram15_checked box10526_11_gram16_checked

private def box10526_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram13_right.bind (run row10526Orientation.signs 32 0x432032a882a6a2b5a6944263a6326432b24032404286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210a694b07442a3b043a043804370434031))).map Grid.toRows)
private def box10526_11_gram17_run0 : Option (Grid 12) := box10526_11_gram17_run0Rows.map Grid.ofRows
private theorem box10526_11_gram17_run0_eq : (box10526_11_gram13_right.bind (run row10526Orientation.signs 32 0x432032a882a6a2b5a6944263a6326432b24032404286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210a694b07442a3b043a043804370434031)) = box10526_11_gram17_run0 := by decide +kernel

private def box10526_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram17_run0.bind (run row10526Orientation.signs 19 0x432032a882a6a2b5a6944263a6326432b24032404286a2b56432423182a0b240324021304286))).map Grid.toRows)
private def box10526_11_gram17_run32 : Option (Grid 12) := box10526_11_gram17_run32Rows.map Grid.ofRows
private theorem box10526_11_gram17_run32_eq : (box10526_11_gram17_run0.bind (run row10526Orientation.signs 19 0x432032a882a6a2b5a6944263a6326432b24032404286a2b56432423182a0b240324021304286)) = box10526_11_gram17_run32 := by decide +kernel

private theorem box10526_11_gram17_run : box10526_11_gram13_right.bind (run row10526Orientation.signs 51 0x432032a882a6a2b5a6944263a6326432b24032404286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210a694b07442a3b043a043804370434031) = box10526_11_gram17_run32 :=
  run_from_eq row10526Orientation.signs 32 19 0x432032a882a6a2b5a6944263a6326432b24032404286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210a694b07442a3b043a043804370434031 box10526_11_gram17_run0_eq (box10526_11_gram17_run32_eq)

def box10526_11_gram17 : Tree 12 := .close 51 0x432032a882a6a2b5a6944263a6326432b24032404286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210a694b07442a3b043a043804370434031
private theorem box10526_11_gram17_checked : box10526_11_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box10526_11_gram17_run (by decide +kernel)

def box10526_11_gram13 : Tree 12 := .split 5 0xb18375b4a974b374a174 3 4 (85548821826316) box10526_11_gram14 box10526_11_gram17
private theorem box10526_11_gram13_checked : box10526_11_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box10526_11_gram13_run box10526_11_gram13_left_eq box10526_11_gram13_right_eq box10526_11_gram14_checked box10526_11_gram17_checked

private def box10526_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram12_right.bind (run row10526Orientation.signs 6 0x769191a4a174a197a9747143))).map Grid.toRows)
private def box10526_11_gram18_run0 : Option (Grid 12) := box10526_11_gram18_run0Rows.map Grid.ofRows
private theorem box10526_11_gram18_run0_eq : (box10526_11_gram12_right.bind (run row10526Orientation.signs 6 0x769191a4a174a197a9747143)) = box10526_11_gram18_run0 := by decide +kernel

private theorem box10526_11_gram18_run : box10526_11_gram12_right.bind (run row10526Orientation.signs 6 0x769191a4a174a197a9747143) = box10526_11_gram18_run0 :=
  box10526_11_gram18_run0_eq

private def box10526_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram18_run0 0 0 3 4 (85548821826316) false).map Grid.toRows)
private def box10526_11_gram18_left : Option (Grid 12) := box10526_11_gram18_leftRows.map Grid.ofRows
private theorem box10526_11_gram18_left_eq : splitChild? row10526Orientation.signs box10526_11_gram18_run0 0 0 3 4 (85548821826316) false = box10526_11_gram18_left := by decide +kernel

private def box10526_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_11_gram18_run0 0 0 3 4 (85548821826316) true).map Grid.toRows)
private def box10526_11_gram18_right : Option (Grid 12) := box10526_11_gram18_rightRows.map Grid.ofRows
private theorem box10526_11_gram18_right_eq : splitChild? row10526Orientation.signs box10526_11_gram18_run0 0 0 3 4 (85548821826316) true = box10526_11_gram18_right := by decide +kernel

private def box10526_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram18_left.bind (run row10526Orientation.signs 32 0x82b782a672a68276a2b572b5b2a5a2638263a64372603260b24075a872a8a687a3764276a6946374607472638743a643764360326470ba40a8408740764032404210a694a374b074a07460746483a04370434031))).map Grid.toRows)
private def box10526_11_gram19_run0 : Option (Grid 12) := box10526_11_gram19_run0Rows.map Grid.ofRows
private theorem box10526_11_gram19_run0_eq : (box10526_11_gram18_left.bind (run row10526Orientation.signs 32 0x82b782a672a68276a2b572b5b2a5a2638263a64372603260b24075a872a8a687a3764276a6946374607472638743a643764360326470ba40a8408740764032404210a694a374b074a07460746483a04370434031)) = box10526_11_gram19_run0 := by decide +kernel

private def box10526_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram19_run0.bind (run row10526Orientation.signs 10 0x82b782a672a68276a2b572b5b2a5a2638263a643))).map Grid.toRows)
private def box10526_11_gram19_run32 : Option (Grid 12) := box10526_11_gram19_run32Rows.map Grid.ofRows
private theorem box10526_11_gram19_run32_eq : (box10526_11_gram19_run0.bind (run row10526Orientation.signs 10 0x82b782a672a68276a2b572b5b2a5a2638263a643)) = box10526_11_gram19_run32 := by decide +kernel

private theorem box10526_11_gram19_run : box10526_11_gram18_left.bind (run row10526Orientation.signs 42 0x82b782a672a68276a2b572b5b2a5a2638263a64372603260b24075a872a8a687a3764276a6946374607472638743a643764360326470ba40a8408740764032404210a694a374b074a07460746483a04370434031) = box10526_11_gram19_run32 :=
  run_from_eq row10526Orientation.signs 32 10 0x82b782a672a68276a2b572b5b2a5a2638263a64372603260b24075a872a8a687a3764276a6946374607472638743a643764360326470ba40a8408740764032404210a694a374b074a07460746483a04370434031 box10526_11_gram19_run0_eq (box10526_11_gram19_run32_eq)

def box10526_11_gram19 : Tree 12 := .close 42 0x82b782a672a68276a2b572b5b2a5a2638263a64372603260b24075a872a8a687a3764276a6946374607472638743a643764360326470ba40a8408740764032404210a694a374b074a07460746483a04370434031
private theorem box10526_11_gram19_checked : box10526_11_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box10526_11_gram19_run (by decide +kernel)

private def box10526_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram18_right.bind (run row10526Orientation.signs 32 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b240724032402130427661846084ba7471837263874360327691423164706170ba40a840874076403240421091a46184a174b074a074607442a3648381437143b043a043804370434031))).map Grid.toRows)
private def box10526_11_gram20_run0 : Option (Grid 12) := box10526_11_gram20_run0Rows.map Grid.ofRows
private theorem box10526_11_gram20_run0_eq : (box10526_11_gram18_right.bind (run row10526Orientation.signs 32 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b240724032402130427661846084ba7471837263874360327691423164706170ba40a840874076403240421091a46184a174b074a074607442a3648381437143b043a043804370434031)) = box10526_11_gram20_run0 := by decide +kernel

private def box10526_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram20_run0.bind (run row10526Orientation.signs 32 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b2407240324021304276))).map Grid.toRows)
private def box10526_11_gram20_run32 : Option (Grid 12) := box10526_11_gram20_run32Rows.map Grid.ofRows
private theorem box10526_11_gram20_run32_eq : (box10526_11_gram20_run0.bind (run row10526Orientation.signs 32 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b2407240324021304276)) = box10526_11_gram20_run32 := by decide +kernel

private def box10526_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram20_run32.bind (run row10526Orientation.signs 1 0xa673))).map Grid.toRows)
private def box10526_11_gram20_run64 : Option (Grid 12) := box10526_11_gram20_run64Rows.map Grid.ofRows
private theorem box10526_11_gram20_run64_eq : (box10526_11_gram20_run32.bind (run row10526Orientation.signs 1 0xa673)) = box10526_11_gram20_run64 := by decide +kernel

private theorem box10526_11_gram20_run : box10526_11_gram18_right.bind (run row10526Orientation.signs 65 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b240724032402130427661846084ba7471837263874360327691423164706170ba40a840874076403240421091a46184a174b074a074607442a3648381437143b043a043804370434031) = box10526_11_gram20_run64 :=
  run_from_eq row10526Orientation.signs 32 33 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b240724032402130427661846084ba7471837263874360327691423164706170ba40a840874076403240421091a46184a174b074a074607442a3648381437143b043a043804370434031 box10526_11_gram20_run0_eq (run_from_eq row10526Orientation.signs 32 1 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b2407240324021304276 box10526_11_gram20_run32_eq (box10526_11_gram20_run64_eq))

def box10526_11_gram20 : Tree 12 := .close 65 0xa673764374a2a342a63242807240324082a6a2b5b2a5a26342638243a632b240324063204276a2b5a6946084769142316470617072607640b240724032402130427661846084ba7471837263874360327691423164706170ba40a840874076403240421091a46184a174b074a074607442a3648381437143b043a043804370434031
private theorem box10526_11_gram20_checked : box10526_11_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box10526_11_gram20_run (by decide +kernel)

def box10526_11_gram18 : Tree 12 := .split 6 0x769191a4a174a197a9747143 3 4 (85548821826316) box10526_11_gram19 box10526_11_gram20
private theorem box10526_11_gram18_checked : box10526_11_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box10526_11_gram18_run box10526_11_gram18_left_eq box10526_11_gram18_right_eq box10526_11_gram19_checked box10526_11_gram20_checked

def box10526_11_gram12 : Tree 12 := .split 13 0x21303260603276b9618442a36483b073b6438143704360434031 4 7 (-92663385251509) box10526_11_gram13 box10526_11_gram18
private theorem box10526_11_gram12_checked : box10526_11_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_11_gram12_run box10526_11_gram12_left_eq box10526_11_gram12_right_eq box10526_11_gram13_checked box10526_11_gram18_checked

def box10526_11_gram10 : Tree 12 := .split 2 0xa974b374 3 4 (73812367589434) box10526_11_gram11 box10526_11_gram12
private theorem box10526_11_gram10_checked : box10526_11_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_11_gram10_run box10526_11_gram10_left_eq box10526_11_gram10_right_eq box10526_11_gram11_checked box10526_11_gram12_checked

private def box10526_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram9_right.bind (run row10526Orientation.signs 5 0xa97474a9a97474a9a974))).map Grid.toRows)
private def box10526_11_gram21_run0 : Option (Grid 12) := box10526_11_gram21_run0Rows.map Grid.ofRows
private theorem box10526_11_gram21_run0_eq : (box10526_11_gram9_right.bind (run row10526Orientation.signs 5 0xa97474a9a97474a9a974)) = box10526_11_gram21_run0 := by decide +kernel

private theorem box10526_11_gram21_run : box10526_11_gram9_right.bind (run row10526Orientation.signs 5 0xa97474a9a97474a9a974) = box10526_11_gram21_run0 :=
  box10526_11_gram21_run0_eq

def box10526_11_gram21 : Tree 12 := .close 5 0xa97474a9a97474a9a974
private theorem box10526_11_gram21_checked : box10526_11_gram21.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_11_gram21_run (by decide +kernel)

def box10526_11_gram9 : Tree 12 := .split 3 0xa041a1838143 4 7 (-70274246969372) box10526_11_gram10 box10526_11_gram21
private theorem box10526_11_gram9_checked : box10526_11_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_11_gram9_run box10526_11_gram9_left_eq box10526_11_gram9_right_eq box10526_11_gram10_checked box10526_11_gram21_checked

private def box10526_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram8_right.bind (run row10526Orientation.signs 32 0x613063206184608481438043603240316480324064306320431060848043643260324231403142a0324021304310a043a04142314031324021304310a183814340313240431042104031431042a3649340314310))).map Grid.toRows)
private def box10526_11_gram22_run0 : Option (Grid 12) := box10526_11_gram22_run0Rows.map Grid.ofRows
private theorem box10526_11_gram22_run0_eq : (box10526_11_gram8_right.bind (run row10526Orientation.signs 32 0x613063206184608481438043603240316480324064306320431060848043643260324231403142a0324021304310a043a04142314031324021304310a183814340313240431042104031431042a3649340314310)) = box10526_11_gram22_run0 := by decide +kernel

private def box10526_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_11_gram22_run0.bind (run row10526Orientation.signs 10 0x6130632061846084814380436032403164803240))).map Grid.toRows)
private def box10526_11_gram22_run32 : Option (Grid 12) := box10526_11_gram22_run32Rows.map Grid.ofRows
private theorem box10526_11_gram22_run32_eq : (box10526_11_gram22_run0.bind (run row10526Orientation.signs 10 0x6130632061846084814380436032403164803240)) = box10526_11_gram22_run32 := by decide +kernel

private theorem box10526_11_gram22_run : box10526_11_gram8_right.bind (run row10526Orientation.signs 42 0x613063206184608481438043603240316480324064306320431060848043643260324231403142a0324021304310a043a04142314031324021304310a183814340313240431042104031431042a3649340314310) = box10526_11_gram22_run32 :=
  run_from_eq row10526Orientation.signs 32 10 0x613063206184608481438043603240316480324064306320431060848043643260324231403142a0324021304310a043a04142314031324021304310a183814340313240431042104031431042a3649340314310 box10526_11_gram22_run0_eq (box10526_11_gram22_run32_eq)

def box10526_11_gram22 : Tree 12 := .close 42 0x613063206184608481438043603240316480324064306320431060848043643260324231403142a0324021304310a043a04142314031324021304310a183814340313240431042104031431042a3649340314310
private theorem box10526_11_gram22_checked : box10526_11_gram22.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_11_gram22_run (by decide +kernel)

def box10526_11_gram8 : Tree 12 := .split 9 0x403143804310403143804310403143804031 3 4 (97285276063198) box10526_11_gram9 box10526_11_gram22
private theorem box10526_11_gram8_checked : box10526_11_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_11_gram8_run box10526_11_gram8_left_eq box10526_11_gram8_right_eq box10526_11_gram9_checked box10526_11_gram22_checked

def box10526_11_gram0 : Tree 12 := .split 5 0xa0837263326021303210 4 7 (-115052523533645) box10526_11_gram1 box10526_11_gram8
private theorem box10526_11_gram0_checked : box10526_11_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_11_start = true :=
  Tree.checkToFrom_split_eq box10526_11_gram0_run box10526_11_gram0_left_eq box10526_11_gram0_right_eq box10526_11_gram1_checked box10526_11_gram8_checked

def box10526_11 : CoherenceTree 12 := .box box10526_11_gram0

theorem box10526_11_checked : box10526_11.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10526_11_gram0)
    box10526_11_start_eq box10526_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
