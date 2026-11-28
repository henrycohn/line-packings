module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box28022_12_start : Option (Grid 12) := box28022_12_startRows.map Grid.ofRows
private theorem box28022_12_start_eq : (some (angleStart row28022Pattern row28022Cuts (208221114021707, 208590549928640))) = box28022_12_start := by decide +kernel

private def box28022_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_start.bind (run row28022Orientation.signs 6 0xa953a153a043869160918640))).map Grid.toRows)
private def box28022_12_gram0_run0 : Option (Grid 12) := box28022_12_gram0_run0Rows.map Grid.ofRows
private theorem box28022_12_gram0_run0_eq : (box28022_12_start.bind (run row28022Orientation.signs 6 0xa953a153a043869160918640)) = box28022_12_gram0_run0 := by decide +kernel

private theorem box28022_12_gram0_run : box28022_12_start.bind (run row28022Orientation.signs 6 0xa953a153a043869160918640) = box28022_12_gram0_run0 :=
  box28022_12_gram0_run0_eq

private def box28022_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram0_run0 0 0 3 11 (-117589355706549) false).map Grid.toRows)
private def box28022_12_gram0_left : Option (Grid 12) := box28022_12_gram0_leftRows.map Grid.ofRows
private theorem box28022_12_gram0_left_eq : splitChild? row28022Orientation.signs box28022_12_gram0_run0 0 0 3 11 (-117589355706549) false = box28022_12_gram0_left := by decide +kernel

private def box28022_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram0_run0 0 0 3 11 (-117589355706549) true).map Grid.toRows)
private def box28022_12_gram0_right : Option (Grid 12) := box28022_12_gram0_rightRows.map Grid.ofRows
private theorem box28022_12_gram0_right_eq : splitChild? row28022Orientation.signs box28022_12_gram0_run0 0 0 3 11 (-117589355706549) true = box28022_12_gram0_right := by decide +kernel

private def box28022_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_12_gram1_run0 : Option (Grid 12) := box28022_12_gram1_run0Rows.map Grid.ofRows
private theorem box28022_12_gram1_run0_eq : (box28022_12_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_12_gram1_run0 := by decide +kernel

private theorem box28022_12_gram1_run : box28022_12_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_12_gram1_run0 :=
  box28022_12_gram1_run0_eq

private def box28022_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram1_run0 0 0 1 11 (78845741490512) false).map Grid.toRows)
private def box28022_12_gram1_left : Option (Grid 12) := box28022_12_gram1_leftRows.map Grid.ofRows
private theorem box28022_12_gram1_left_eq : splitChild? row28022Orientation.signs box28022_12_gram1_run0 0 0 1 11 (78845741490512) false = box28022_12_gram1_left := by decide +kernel

private def box28022_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram1_run0 0 0 1 11 (78845741490512) true).map Grid.toRows)
private def box28022_12_gram1_right : Option (Grid 12) := box28022_12_gram1_rightRows.map Grid.ofRows
private theorem box28022_12_gram1_right_eq : splitChild? row28022Orientation.signs box28022_12_gram1_run0 0 0 1 11 (78845741490512) true = box28022_12_gram1_right := by decide +kernel

private def box28022_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram1_left.bind (run row28022Orientation.signs 32 0xa9212190a920a287a964a893a05350b192618261b19021909260a940a64060b46184b084a96484939483918390838043b6918691b0916091b4819481b490a6406184b0846084849381939183908398b186b1b691b091))).map Grid.toRows)
private def box28022_12_gram2_run0 : Option (Grid 12) := box28022_12_gram2_run0Rows.map Grid.ofRows
private theorem box28022_12_gram2_run0_eq : (box28022_12_gram1_left.bind (run row28022Orientation.signs 32 0xa9212190a920a287a964a893a05350b192618261b19021909260a940a64060b46184b084a96484939483918390838043b6918691b0916091b4819481b490a6406184b0846084849381939183908398b186b1b691b091)) = box28022_12_gram2_run0 := by decide +kernel

private def box28022_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram2_run0.bind (run row28022Orientation.signs 11 0xa9212190a920a287a964a893a05350b192618261b190))).map Grid.toRows)
private def box28022_12_gram2_run32 : Option (Grid 12) := box28022_12_gram2_run32Rows.map Grid.ofRows
private theorem box28022_12_gram2_run32_eq : (box28022_12_gram2_run0.bind (run row28022Orientation.signs 11 0xa9212190a920a287a964a893a05350b192618261b190)) = box28022_12_gram2_run32 := by decide +kernel

private theorem box28022_12_gram2_run : box28022_12_gram1_left.bind (run row28022Orientation.signs 43 0xa9212190a920a287a964a893a05350b192618261b19021909260a940a64060b46184b084a96484939483918390838043b6918691b0916091b4819481b490a6406184b0846084849381939183908398b186b1b691b091) = box28022_12_gram2_run32 :=
  run_from_eq row28022Orientation.signs 32 11 0xa9212190a920a287a964a893a05350b192618261b19021909260a940a64060b46184b084a96484939483918390838043b6918691b0916091b4819481b490a6406184b0846084849381939183908398b186b1b691b091 box28022_12_gram2_run0_eq (box28022_12_gram2_run32_eq)

def box28022_12_gram2 : Tree 12 := .close 43 0xa9212190a920a287a964a893a05350b192618261b19021909260a940a64060b46184b084a96484939483918390838043b6918691b0916091b4819481b490a6406184b0846084849381939183908398b186b1b691b091
private theorem box28022_12_gram2_checked : box28022_12_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram2_run (by decide +kernel)

private theorem box28022_12_gram3_run : box28022_12_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_12_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_12_gram1_right

private def box28022_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram1_right 0 0 3 11 (-148652697292726) false).map Grid.toRows)
private def box28022_12_gram3_left : Option (Grid 12) := box28022_12_gram3_leftRows.map Grid.ofRows
private theorem box28022_12_gram3_left_eq : splitChild? row28022Orientation.signs box28022_12_gram1_right 0 0 3 11 (-148652697292726) false = box28022_12_gram3_left := by decide +kernel

private def box28022_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram1_right 0 0 3 11 (-148652697292726) true).map Grid.toRows)
private def box28022_12_gram3_right : Option (Grid 12) := box28022_12_gram3_rightRows.map Grid.ofRows
private theorem box28022_12_gram3_right_eq : splitChild? row28022Orientation.signs box28022_12_gram1_right 0 0 3 11 (-148652697292726) true = box28022_12_gram3_right := by decide +kernel

private def box28022_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_12_gram4_run0 : Option (Grid 12) := box28022_12_gram4_run0Rows.map Grid.ofRows
private theorem box28022_12_gram4_run0_eq : (box28022_12_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_12_gram4_run0 := by decide +kernel

private theorem box28022_12_gram4_run : box28022_12_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_12_gram4_run0 :=
  box28022_12_gram4_run0_eq

def box28022_12_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_12_gram4_checked : box28022_12_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram4_run (by decide +kernel)

private def box28022_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram3_right.bind (run row28022Orientation.signs 21 0x61848193914386916091823063946184819380939483914380438691943084939083b04398b3b493b083))).map Grid.toRows)
private def box28022_12_gram5_run0 : Option (Grid 12) := box28022_12_gram5_run0Rows.map Grid.ofRows
private theorem box28022_12_gram5_run0_eq : (box28022_12_gram3_right.bind (run row28022Orientation.signs 21 0x61848193914386916091823063946184819380939483914380438691943084939083b04398b3b493b083)) = box28022_12_gram5_run0 := by decide +kernel

private theorem box28022_12_gram5_run : box28022_12_gram3_right.bind (run row28022Orientation.signs 21 0x61848193914386916091823063946184819380939483914380438691943084939083b04398b3b493b083) = box28022_12_gram5_run0 :=
  box28022_12_gram5_run0_eq

private def box28022_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram5_run0 0 0 1 11 (99872173381913) false).map Grid.toRows)
private def box28022_12_gram5_left : Option (Grid 12) := box28022_12_gram5_leftRows.map Grid.ofRows
private theorem box28022_12_gram5_left_eq : splitChild? row28022Orientation.signs box28022_12_gram5_run0 0 0 1 11 (99872173381913) false = box28022_12_gram5_left := by decide +kernel

private def box28022_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram5_run0 0 0 1 11 (99872173381913) true).map Grid.toRows)
private def box28022_12_gram5_right : Option (Grid 12) := box28022_12_gram5_rightRows.map Grid.ofRows
private theorem box28022_12_gram5_right_eq : splitChild? row28022Orientation.signs box28022_12_gram5_run0 0 0 1 11 (99872173381913) true = box28022_12_gram5_right := by decide +kernel

private def box28022_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram5_left.bind (run row28022Orientation.signs 10 0xa953a964a65365b165915091549095b150b1b691))).map Grid.toRows)
private def box28022_12_gram6_run0 : Option (Grid 12) := box28022_12_gram6_run0Rows.map Grid.ofRows
private theorem box28022_12_gram6_run0_eq : (box28022_12_gram5_left.bind (run row28022Orientation.signs 10 0xa953a964a65365b165915091549095b150b1b691)) = box28022_12_gram6_run0 := by decide +kernel

private theorem box28022_12_gram6_run : box28022_12_gram5_left.bind (run row28022Orientation.signs 10 0xa953a964a65365b165915091549095b150b1b691) = box28022_12_gram6_run0 :=
  box28022_12_gram6_run0_eq

private def box28022_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram6_run0 0 0 3 11 (-133121026499638) false).map Grid.toRows)
private def box28022_12_gram6_left : Option (Grid 12) := box28022_12_gram6_leftRows.map Grid.ofRows
private theorem box28022_12_gram6_left_eq : splitChild? row28022Orientation.signs box28022_12_gram6_run0 0 0 3 11 (-133121026499638) false = box28022_12_gram6_left := by decide +kernel

private def box28022_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram6_run0 0 0 3 11 (-133121026499638) true).map Grid.toRows)
private def box28022_12_gram6_right : Option (Grid 12) := box28022_12_gram6_rightRows.map Grid.ofRows
private theorem box28022_12_gram6_right_eq : splitChild? row28022Orientation.signs box28022_12_gram6_run0 0 0 3 11 (-133121026499638) true = box28022_12_gram6_right := by decide +kernel

private def box28022_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram6_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_12_gram7_run0 : Option (Grid 12) := box28022_12_gram7_run0Rows.map Grid.ofRows
private theorem box28022_12_gram7_run0_eq : (box28022_12_gram6_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_12_gram7_run0 := by decide +kernel

private theorem box28022_12_gram7_run : box28022_12_gram6_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_12_gram7_run0 :=
  box28022_12_gram7_run0_eq

def box28022_12_gram7 : Tree 12 := .close 1 0xb031
private theorem box28022_12_gram7_checked : box28022_12_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram7_run (by decide +kernel)

private def box28022_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram6_right.bind (run row28022Orientation.signs 32 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291a091609150919261534195b021608230a28760b46184a964a893b49384938193b0938093948391839083a953b04354b18691509195b0a1b598b3ba93b493b083))).map Grid.toRows)
private def box28022_12_gram8_run0 : Option (Grid 12) := box28022_12_gram8_run0Rows.map Grid.ofRows
private theorem box28022_12_gram8_run0_eq : (box28022_12_gram6_right.bind (run row28022Orientation.signs 32 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291a091609150919261534195b021608230a28760b46184a964a893b49384938193b0938093948391839083a953b04354b18691509195b0a1b598b3ba93b493b083)) = box28022_12_gram8_run0 := by decide +kernel

private def box28022_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram8_run0.bind (run row28022Orientation.signs 32 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291))).map Grid.toRows)
private def box28022_12_gram8_run32 : Option (Grid 12) := box28022_12_gram8_run32Rows.map Grid.ofRows
private theorem box28022_12_gram8_run32_eq : (box28022_12_gram8_run0.bind (run row28022Orientation.signs 32 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291)) = box28022_12_gram8_run32 := by decide +kernel

private def box28022_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram8_run32.bind (run row28022Orientation.signs 6 0xa952a93252b1b2a132a1a291))).map Grid.toRows)
private def box28022_12_gram8_run64 : Option (Grid 12) := box28022_12_gram8_run64Rows.map Grid.ofRows
private theorem box28022_12_gram8_run64_eq : (box28022_12_gram8_run32.bind (run row28022Orientation.signs 6 0xa952a93252b1b2a132a1a291)) = box28022_12_gram8_run64 := by decide +kernel

private theorem box28022_12_gram8_run : box28022_12_gram6_right.bind (run row28022Orientation.signs 70 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291a091609150919261534195b021608230a28760b46184a964a893b49384938193b0938093948391839083a953b04354b18691509195b0a1b598b3ba93b493b083) = box28022_12_gram8_run64 :=
  run_from_eq row28022Orientation.signs 32 38 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291a091609150919261534195b021608230a28760b46184a964a893b49384938193b0938093948391839083a953b04354b18691509195b0a1b598b3ba93b493b083 box28022_12_gram8_run0_eq (run_from_eq row28022Orientation.signs 32 6 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291 box28022_12_gram8_run32_eq (box28022_12_gram8_run64_eq))

def box28022_12_gram8 : Tree 12 := .close 70 0xa952a93252b1b2a132a1a2915291b2819281926182615261ba51a9218621a32195b0ba90b290a19021909260862061209210321021a982a7a287a1b5ba93a893a1939183a953a062a691a291a091609150919261534195b021608230a28760b46184a964a893b49384938193b0938093948391839083a953b04354b18691509195b0a1b598b3ba93b493b083
private theorem box28022_12_gram8_checked : box28022_12_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box28022_12_gram8_run (by decide +kernel)

def box28022_12_gram6 : Tree 12 := .split 10 0xa953a964a65365b165915091549095b150b1b691 3 11 (-133121026499638) box28022_12_gram7 box28022_12_gram8
private theorem box28022_12_gram6_checked : box28022_12_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box28022_12_gram6_run box28022_12_gram6_left_eq box28022_12_gram6_right_eq box28022_12_gram7_checked box28022_12_gram8_checked

private def box28022_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram5_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_12_gram9_run0 : Option (Grid 12) := box28022_12_gram9_run0Rows.map Grid.ofRows
private theorem box28022_12_gram9_run0_eq : (box28022_12_gram5_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_12_gram9_run0 := by decide +kernel

private theorem box28022_12_gram9_run : box28022_12_gram5_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_12_gram9_run0 :=
  box28022_12_gram9_run0_eq

def box28022_12_gram9 : Tree 12 := .close 1 0xb031
private theorem box28022_12_gram9_checked : box28022_12_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box28022_12_gram9_run (by decide +kernel)

def box28022_12_gram5 : Tree 12 := .split 21 0x61848193914386916091823063946184819380939483914380438691943084939083b04398b3b493b083 1 11 (99872173381913) box28022_12_gram6 box28022_12_gram9
private theorem box28022_12_gram5_checked : box28022_12_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box28022_12_gram5_run box28022_12_gram5_left_eq box28022_12_gram5_right_eq box28022_12_gram6_checked box28022_12_gram9_checked

def box28022_12_gram3 : Tree 12 := .split 0 0x0 3 11 (-148652697292726) box28022_12_gram4 box28022_12_gram5
private theorem box28022_12_gram3_checked : box28022_12_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_12_gram3_run box28022_12_gram3_left_eq box28022_12_gram3_right_eq box28022_12_gram4_checked box28022_12_gram5_checked

def box28022_12_gram1 : Tree 12 := .split 1 0xb493 1 11 (78845741490512) box28022_12_gram2 box28022_12_gram3
private theorem box28022_12_gram1_checked : box28022_12_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_12_gram1_run box28022_12_gram1_left_eq box28022_12_gram1_right_eq box28022_12_gram2_checked box28022_12_gram3_checked

private theorem box28022_12_gram10_run : box28022_12_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_12_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_12_gram0_right

private def box28022_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram0_right 0 0 1 11 (85243520504161) false).map Grid.toRows)
private def box28022_12_gram10_left : Option (Grid 12) := box28022_12_gram10_leftRows.map Grid.ofRows
private theorem box28022_12_gram10_left_eq : splitChild? row28022Orientation.signs box28022_12_gram0_right 0 0 1 11 (85243520504161) false = box28022_12_gram10_left := by decide +kernel

private def box28022_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram0_right 0 0 1 11 (85243520504161) true).map Grid.toRows)
private def box28022_12_gram10_right : Option (Grid 12) := box28022_12_gram10_rightRows.map Grid.ofRows
private theorem box28022_12_gram10_right_eq : splitChild? row28022Orientation.signs box28022_12_gram0_right 0 0 1 11 (85243520504161) true = box28022_12_gram10_right := by decide +kernel

private def box28022_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram10_left.bind (run row28022Orientation.signs 32 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b0919261b19021909260a940a64060b4618498b3819394839143b043b6918691b0916091b481b4909430b130b398618484938193b0939183908398b186b1b691b091))).map Grid.toRows)
private def box28022_12_gram11_run0 : Option (Grid 12) := box28022_12_gram11_run0Rows.map Grid.ofRows
private theorem box28022_12_gram11_run0_eq : (box28022_12_gram10_left.bind (run row28022Orientation.signs 32 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b0919261b19021909260a940a64060b4618498b3819394839143b043b6918691b0916091b481b4909430b130b398618484938193b0939183908398b186b1b691b091)) = box28022_12_gram11_run0 := by decide +kernel

private def box28022_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram11_run0.bind (run row28022Orientation.signs 32 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b091))).map Grid.toRows)
private def box28022_12_gram11_run32 : Option (Grid 12) := box28022_12_gram11_run32Rows.map Grid.ofRows
private theorem box28022_12_gram11_run32_eq : (box28022_12_gram11_run0.bind (run row28022Orientation.signs 32 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b091)) = box28022_12_gram11_run32 := by decide +kernel

private def box28022_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram11_run32.bind (run row28022Orientation.signs 11 0x321021a9a287a1b532a552a4ba64a964a893a653b691))).map Grid.toRows)
private def box28022_12_gram11_run64 : Option (Grid 12) := box28022_12_gram11_run64Rows.map Grid.ofRows
private theorem box28022_12_gram11_run64_eq : (box28022_12_gram11_run32.bind (run row28022Orientation.signs 11 0x321021a9a287a1b532a552a4ba64a964a893a653b691)) = box28022_12_gram11_run64 := by decide +kernel

private theorem box28022_12_gram11_run : box28022_12_gram10_left.bind (run row28022Orientation.signs 75 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b0919261b19021909260a940a64060b4618498b3819394839143b043b6918691b0916091b481b4909430b130b398618484938193b0939183908398b186b1b691b091) = box28022_12_gram11_run64 :=
  run_from_eq row28022Orientation.signs 32 43 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b0919261b19021909260a940a64060b4618498b3819394839143b043b6918691b0916091b481b4909430b130b398618484938193b0939183908398b186b1b691b091 box28022_12_gram11_run0_eq (run_from_eq row28022Orientation.signs 32 11 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b091 box28022_12_gram11_run32_eq (box28022_12_gram11_run64_eq))

def box28022_12_gram11 : Tree 12 := .close 75 0x321021a9a287a1b532a552a4ba64a964a893a653b691659182915291926195b094b054b042b06590b490b290b1902190a940521063b9a28763b460b46184a964a893849381939083a053914350b1b69186918291b0919261b19021909260a940a64060b4618498b3819394839143b043b6918691b0916091b481b4909430b130b398618484938193b0939183908398b186b1b691b091
private theorem box28022_12_gram11_checked : box28022_12_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram11_run (by decide +kernel)

private def box28022_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram10_right.bind (run row28022Orientation.signs 2 0xb195b051))).map Grid.toRows)
private def box28022_12_gram12_run0 : Option (Grid 12) := box28022_12_gram12_run0Rows.map Grid.ofRows
private theorem box28022_12_gram12_run0_eq : (box28022_12_gram10_right.bind (run row28022Orientation.signs 2 0xb195b051)) = box28022_12_gram12_run0 := by decide +kernel

private theorem box28022_12_gram12_run : box28022_12_gram10_right.bind (run row28022Orientation.signs 2 0xb195b051) = box28022_12_gram12_run0 :=
  box28022_12_gram12_run0_eq

private def box28022_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram12_run0 0 0 3 11 (-72088758595504) false).map Grid.toRows)
private def box28022_12_gram12_left : Option (Grid 12) := box28022_12_gram12_leftRows.map Grid.ofRows
private theorem box28022_12_gram12_left_eq : splitChild? row28022Orientation.signs box28022_12_gram12_run0 0 0 3 11 (-72088758595504) false = box28022_12_gram12_left := by decide +kernel

private def box28022_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram12_run0 0 0 3 11 (-72088758595504) true).map Grid.toRows)
private def box28022_12_gram12_right : Option (Grid 12) := box28022_12_gram12_rightRows.map Grid.ofRows
private theorem box28022_12_gram12_right_eq : splitChild? row28022Orientation.signs box28022_12_gram12_run0 0 0 3 11 (-72088758595504) true = box28022_12_gram12_right := by decide +kernel

private theorem box28022_12_gram13_run : box28022_12_gram12_left.bind (run row28022Orientation.signs 0 0x0) = box28022_12_gram12_left :=
  run_from_zero row28022Orientation.signs 0 box28022_12_gram12_left

private def box28022_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram12_left 0 0 1 11 (110623912893575) false).map Grid.toRows)
private def box28022_12_gram13_left : Option (Grid 12) := box28022_12_gram13_leftRows.map Grid.ofRows
private theorem box28022_12_gram13_left_eq : splitChild? row28022Orientation.signs box28022_12_gram12_left 0 0 1 11 (110623912893575) false = box28022_12_gram13_left := by decide +kernel

private def box28022_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram12_left 0 0 1 11 (110623912893575) true).map Grid.toRows)
private def box28022_12_gram13_right : Option (Grid 12) := box28022_12_gram13_rightRows.map Grid.ofRows
private theorem box28022_12_gram13_right_eq : splitChild? row28022Orientation.signs box28022_12_gram12_left 0 0 1 11 (110623912893575) true = box28022_12_gram13_right := by decide +kernel

private def box28022_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram13_left.bind (run row28022Orientation.signs 7 0x6591b481b451541095b150b1b091))).map Grid.toRows)
private def box28022_12_gram14_run0 : Option (Grid 12) := box28022_12_gram14_run0Rows.map Grid.ofRows
private theorem box28022_12_gram14_run0_eq : (box28022_12_gram13_left.bind (run row28022Orientation.signs 7 0x6591b481b451541095b150b1b091)) = box28022_12_gram14_run0 := by decide +kernel

private theorem box28022_12_gram14_run : box28022_12_gram13_left.bind (run row28022Orientation.signs 7 0x6591b481b451541095b150b1b091) = box28022_12_gram14_run0 :=
  box28022_12_gram14_run0_eq

private def box28022_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram14_run0 0 0 3 11 (-94839057151027) false).map Grid.toRows)
private def box28022_12_gram14_left : Option (Grid 12) := box28022_12_gram14_leftRows.map Grid.ofRows
private theorem box28022_12_gram14_left_eq : splitChild? row28022Orientation.signs box28022_12_gram14_run0 0 0 3 11 (-94839057151027) false = box28022_12_gram14_left := by decide +kernel

private def box28022_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram14_run0 0 0 3 11 (-94839057151027) true).map Grid.toRows)
private def box28022_12_gram14_right : Option (Grid 12) := box28022_12_gram14_rightRows.map Grid.ofRows
private theorem box28022_12_gram14_right_eq : splitChild? row28022Orientation.signs box28022_12_gram14_run0 0 0 3 11 (-94839057151027) true = box28022_12_gram14_right := by decide +kernel

private def box28022_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram14_left.bind (run row28022Orientation.signs 3 0x849398b3b493))).map Grid.toRows)
private def box28022_12_gram15_run0 : Option (Grid 12) := box28022_12_gram15_run0Rows.map Grid.ofRows
private theorem box28022_12_gram15_run0_eq : (box28022_12_gram14_left.bind (run row28022Orientation.signs 3 0x849398b3b493)) = box28022_12_gram15_run0 := by decide +kernel

private theorem box28022_12_gram15_run : box28022_12_gram14_left.bind (run row28022Orientation.signs 3 0x849398b3b493) = box28022_12_gram15_run0 :=
  box28022_12_gram15_run0_eq

private def box28022_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram15_run0 0 0 1 11 (97933716698868) false).map Grid.toRows)
private def box28022_12_gram15_left : Option (Grid 12) := box28022_12_gram15_leftRows.map Grid.ofRows
private theorem box28022_12_gram15_left_eq : splitChild? row28022Orientation.signs box28022_12_gram15_run0 0 0 1 11 (97933716698868) false = box28022_12_gram15_left := by decide +kernel

private def box28022_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram15_run0 0 0 1 11 (97933716698868) true).map Grid.toRows)
private def box28022_12_gram15_right : Option (Grid 12) := box28022_12_gram15_rightRows.map Grid.ofRows
private theorem box28022_12_gram15_right_eq : splitChild? row28022Orientation.signs box28022_12_gram15_run0 0 0 1 11 (97933716698868) true = box28022_12_gram15_right := by decide +kernel

private def box28022_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram15_left.bind (run row28022Orientation.signs 16 0xa953a964a65365a4a653a640541063b494b3a05395b165b150b1b691b091b481))).map Grid.toRows)
private def box28022_12_gram16_run0 : Option (Grid 12) := box28022_12_gram16_run0Rows.map Grid.ofRows
private theorem box28022_12_gram16_run0_eq : (box28022_12_gram15_left.bind (run row28022Orientation.signs 16 0xa953a964a65365a4a653a640541063b494b3a05395b165b150b1b691b091b481)) = box28022_12_gram16_run0 := by decide +kernel

private theorem box28022_12_gram16_run : box28022_12_gram15_left.bind (run row28022Orientation.signs 16 0xa953a964a65365a4a653a640541063b494b3a05395b165b150b1b691b091b481) = box28022_12_gram16_run0 :=
  box28022_12_gram16_run0_eq

private def box28022_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram16_run0 0 0 3 11 (-106214206428788) false).map Grid.toRows)
private def box28022_12_gram16_left : Option (Grid 12) := box28022_12_gram16_leftRows.map Grid.ofRows
private theorem box28022_12_gram16_left_eq : splitChild? row28022Orientation.signs box28022_12_gram16_run0 0 0 3 11 (-106214206428788) false = box28022_12_gram16_left := by decide +kernel

private def box28022_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram16_run0 0 0 3 11 (-106214206428788) true).map Grid.toRows)
private def box28022_12_gram16_right : Option (Grid 12) := box28022_12_gram16_rightRows.map Grid.ofRows
private theorem box28022_12_gram16_right_eq : splitChild? row28022Orientation.signs box28022_12_gram16_run0 0 0 3 11 (-106214206428788) true = box28022_12_gram16_right := by decide +kernel

private def box28022_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram16_left.bind (run row28022Orientation.signs 32 0xa084a893a953a872a062a291a09160919261826195b0219082a7a287a1b56184ba93a8938193a953a6539143804365b1b69186916391a291829192615341504195b0a1b565a463946184a964ba9384938193b09394839083914354b18691216060b4a96498b394b3b493b083))).map Grid.toRows)
private def box28022_12_gram17_run0 : Option (Grid 12) := box28022_12_gram17_run0Rows.map Grid.ofRows
private theorem box28022_12_gram17_run0_eq : (box28022_12_gram16_left.bind (run row28022Orientation.signs 32 0xa084a893a953a872a062a291a09160919261826195b0219082a7a287a1b56184ba93a8938193a953a6539143804365b1b69186916391a291829192615341504195b0a1b565a463946184a964ba9384938193b09394839083914354b18691216060b4a96498b394b3b493b083)) = box28022_12_gram17_run0 := by decide +kernel

private def box28022_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram17_run0.bind (run row28022Orientation.signs 22 0xa084a893a953a872a062a291a09160919261826195b0219082a7a287a1b56184ba93a8938193a953a6539143))).map Grid.toRows)
private def box28022_12_gram17_run32 : Option (Grid 12) := box28022_12_gram17_run32Rows.map Grid.ofRows
private theorem box28022_12_gram17_run32_eq : (box28022_12_gram17_run0.bind (run row28022Orientation.signs 22 0xa084a893a953a872a062a291a09160919261826195b0219082a7a287a1b56184ba93a8938193a953a6539143)) = box28022_12_gram17_run32 := by decide +kernel

private theorem box28022_12_gram17_run : box28022_12_gram16_left.bind (run row28022Orientation.signs 54 0xa084a893a953a872a062a291a09160919261826195b0219082a7a287a1b56184ba93a8938193a953a6539143804365b1b69186916391a291829192615341504195b0a1b565a463946184a964ba9384938193b09394839083914354b18691216060b4a96498b394b3b493b083) = box28022_12_gram17_run32 :=
  run_from_eq row28022Orientation.signs 32 22 0xa084a893a953a872a062a291a09160919261826195b0219082a7a287a1b56184ba93a8938193a953a6539143804365b1b69186916391a291829192615341504195b0a1b565a463946184a964ba9384938193b09394839083914354b18691216060b4a96498b394b3b493b083 box28022_12_gram17_run0_eq (box28022_12_gram17_run32_eq)

def box28022_12_gram17 : Tree 12 := .close 54 0xa084a893a953a872a062a291a09160919261826195b0219082a7a287a1b56184ba93a8938193a953a6539143804365b1b69186916391a291829192615341504195b0a1b565a463946184a964ba9384938193b09394839083914354b18691216060b4a96498b394b3b493b083
private theorem box28022_12_gram17_checked : box28022_12_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram17_run (by decide +kernel)

private def box28022_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram16_right.bind (run row28022Orientation.signs 32 0xa35252b1b281b261b29052902190b2105210321021a982a7a287a291926182612190a1956184a893a9538691926195b0216060b46184a964b6918691b0916091b48153415041618484939083914354b1869198b394b3b493b083))).map Grid.toRows)
private def box28022_12_gram18_run0 : Option (Grid 12) := box28022_12_gram18_run0Rows.map Grid.ofRows
private theorem box28022_12_gram18_run0_eq : (box28022_12_gram16_right.bind (run row28022Orientation.signs 32 0xa35252b1b281b261b29052902190b2105210321021a982a7a287a291926182612190a1956184a893a9538691926195b0216060b46184a964b6918691b0916091b48153415041618484939083914354b1869198b394b3b493b083)) = box28022_12_gram18_run0 := by decide +kernel

private def box28022_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram18_run0.bind (run row28022Orientation.signs 13 0xa35252b1b281b261b29052902190b2105210321021a982a7a287))).map Grid.toRows)
private def box28022_12_gram18_run32 : Option (Grid 12) := box28022_12_gram18_run32Rows.map Grid.ofRows
private theorem box28022_12_gram18_run32_eq : (box28022_12_gram18_run0.bind (run row28022Orientation.signs 13 0xa35252b1b281b261b29052902190b2105210321021a982a7a287)) = box28022_12_gram18_run32 := by decide +kernel

private theorem box28022_12_gram18_run : box28022_12_gram16_right.bind (run row28022Orientation.signs 45 0xa35252b1b281b261b29052902190b2105210321021a982a7a287a291926182612190a1956184a893a9538691926195b0216060b46184a964b6918691b0916091b48153415041618484939083914354b1869198b394b3b493b083) = box28022_12_gram18_run32 :=
  run_from_eq row28022Orientation.signs 32 13 0xa35252b1b281b261b29052902190b2105210321021a982a7a287a291926182612190a1956184a893a9538691926195b0216060b46184a964b6918691b0916091b48153415041618484939083914354b1869198b394b3b493b083 box28022_12_gram18_run0_eq (box28022_12_gram18_run32_eq)

def box28022_12_gram18 : Tree 12 := .close 45 0xa35252b1b281b261b29052902190b2105210321021a982a7a287a291926182612190a1956184a893a9538691926195b0216060b46184a964b6918691b0916091b48153415041618484939083914354b1869198b394b3b493b083
private theorem box28022_12_gram18_checked : box28022_12_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box28022_12_gram18_run (by decide +kernel)

def box28022_12_gram16 : Tree 12 := .split 16 0xa953a964a65365a4a653a640541063b494b3a05395b165b150b1b691b091b481 3 11 (-106214206428788) box28022_12_gram17 box28022_12_gram18
private theorem box28022_12_gram16_checked : box28022_12_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box28022_12_gram16_run box28022_12_gram16_left_eq box28022_12_gram16_right_eq box28022_12_gram17_checked box28022_12_gram18_checked

private def box28022_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram15_right.bind (run row28022Orientation.signs 10 0xb45165b154b1b69154b0a64091b5a05350b1b051))).map Grid.toRows)
private def box28022_12_gram19_run0 : Option (Grid 12) := box28022_12_gram19_run0Rows.map Grid.ofRows
private theorem box28022_12_gram19_run0_eq : (box28022_12_gram15_right.bind (run row28022Orientation.signs 10 0xb45165b154b1b69154b0a64091b5a05350b1b051)) = box28022_12_gram19_run0 := by decide +kernel

private theorem box28022_12_gram19_run : box28022_12_gram15_right.bind (run row28022Orientation.signs 10 0xb45165b154b1b69154b0a64091b5a05350b1b051) = box28022_12_gram19_run0 :=
  box28022_12_gram19_run0_eq

private def box28022_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram19_run0 0 0 3 11 (-106214206428788) false).map Grid.toRows)
private def box28022_12_gram19_left : Option (Grid 12) := box28022_12_gram19_leftRows.map Grid.ofRows
private theorem box28022_12_gram19_left_eq : splitChild? row28022Orientation.signs box28022_12_gram19_run0 0 0 3 11 (-106214206428788) false = box28022_12_gram19_left := by decide +kernel

private def box28022_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram19_run0 0 0 3 11 (-106214206428788) true).map Grid.toRows)
private def box28022_12_gram19_right : Option (Grid 12) := box28022_12_gram19_rightRows.map Grid.ofRows
private theorem box28022_12_gram19_right_eq : splitChild? row28022Orientation.signs box28022_12_gram19_run0 0 0 3 11 (-106214206428788) true = box28022_12_gram19_right := by decide +kernel

private def box28022_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram19_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_12_gram20_run0 : Option (Grid 12) := box28022_12_gram20_run0Rows.map Grid.ofRows
private theorem box28022_12_gram20_run0_eq : (box28022_12_gram19_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_12_gram20_run0 := by decide +kernel

private theorem box28022_12_gram20_run : box28022_12_gram19_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_12_gram20_run0 :=
  box28022_12_gram20_run0_eq

def box28022_12_gram20 : Tree 12 := .close 1 0xb031
private theorem box28022_12_gram20_checked : box28022_12_gram20.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram20_run (by decide +kernel)

private def box28022_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram19_right.bind (run row28022Orientation.signs 32 0xa062a29192612190a287a195a864a953a653a05395b16091509192618261216063b961848193914395b165b1b69186916091b651534165a46184a9648493819394839083a653914354b1869163b498b394b3b493))).map Grid.toRows)
private def box28022_12_gram21_run0 : Option (Grid 12) := box28022_12_gram21_run0Rows.map Grid.ofRows
private theorem box28022_12_gram21_run0_eq : (box28022_12_gram19_right.bind (run row28022Orientation.signs 32 0xa062a29192612190a287a195a864a953a653a05395b16091509192618261216063b961848193914395b165b1b69186916091b651534165a46184a9648493819394839083a653914354b1869163b498b394b3b493)) = box28022_12_gram21_run0 := by decide +kernel

private def box28022_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram21_run0.bind (run row28022Orientation.signs 10 0xa062a29192612190a287a195a864a953a653a053))).map Grid.toRows)
private def box28022_12_gram21_run32 : Option (Grid 12) := box28022_12_gram21_run32Rows.map Grid.ofRows
private theorem box28022_12_gram21_run32_eq : (box28022_12_gram21_run0.bind (run row28022Orientation.signs 10 0xa062a29192612190a287a195a864a953a653a053)) = box28022_12_gram21_run32 := by decide +kernel

private theorem box28022_12_gram21_run : box28022_12_gram19_right.bind (run row28022Orientation.signs 42 0xa062a29192612190a287a195a864a953a653a05395b16091509192618261216063b961848193914395b165b1b69186916091b651534165a46184a9648493819394839083a653914354b1869163b498b394b3b493) = box28022_12_gram21_run32 :=
  run_from_eq row28022Orientation.signs 32 10 0xa062a29192612190a287a195a864a953a653a05395b16091509192618261216063b961848193914395b165b1b69186916091b651534165a46184a9648493819394839083a653914354b1869163b498b394b3b493 box28022_12_gram21_run0_eq (box28022_12_gram21_run32_eq)

def box28022_12_gram21 : Tree 12 := .close 42 0xa062a29192612190a287a195a864a953a653a05395b16091509192618261216063b961848193914395b165b1b69186916091b651534165a46184a9648493819394839083a653914354b1869163b498b394b3b493
private theorem box28022_12_gram21_checked : box28022_12_gram21.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box28022_12_gram21_run (by decide +kernel)

def box28022_12_gram19 : Tree 12 := .split 10 0xb45165b154b1b69154b0a64091b5a05350b1b051 3 11 (-106214206428788) box28022_12_gram20 box28022_12_gram21
private theorem box28022_12_gram19_checked : box28022_12_gram19.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box28022_12_gram19_run box28022_12_gram19_left_eq box28022_12_gram19_right_eq box28022_12_gram20_checked box28022_12_gram21_checked

def box28022_12_gram15 : Tree 12 := .split 3 0x849398b3b493 1 11 (97933716698868) box28022_12_gram16 box28022_12_gram19
private theorem box28022_12_gram15_checked : box28022_12_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box28022_12_gram15_run box28022_12_gram15_left_eq box28022_12_gram15_right_eq box28022_12_gram16_checked box28022_12_gram19_checked

private def box28022_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram14_right.bind (run row28022Orientation.signs 7 0x54b0b053509198b395b3b493b083))).map Grid.toRows)
private def box28022_12_gram22_run0 : Option (Grid 12) := box28022_12_gram22_run0Rows.map Grid.ofRows
private theorem box28022_12_gram22_run0_eq : (box28022_12_gram14_right.bind (run row28022Orientation.signs 7 0x54b0b053509198b395b3b493b083)) = box28022_12_gram22_run0 := by decide +kernel

private theorem box28022_12_gram22_run : box28022_12_gram14_right.bind (run row28022Orientation.signs 7 0x54b0b053509198b395b3b493b083) = box28022_12_gram22_run0 :=
  box28022_12_gram22_run0_eq

private def box28022_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram22_run0 0 0 1 11 (97933716698868) false).map Grid.toRows)
private def box28022_12_gram22_left : Option (Grid 12) := box28022_12_gram22_leftRows.map Grid.ofRows
private theorem box28022_12_gram22_left_eq : splitChild? row28022Orientation.signs box28022_12_gram22_run0 0 0 1 11 (97933716698868) false = box28022_12_gram22_left := by decide +kernel

private def box28022_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram22_run0 0 0 1 11 (97933716698868) true).map Grid.toRows)
private def box28022_12_gram22_right : Option (Grid 12) := box28022_12_gram22_rightRows.map Grid.ofRows
private theorem box28022_12_gram22_right_eq : splitChild? row28022Orientation.signs box28022_12_gram22_run0 0 0 1 11 (97933716698868) true = box28022_12_gram22_right := by decide +kernel

private def box28022_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram22_left.bind (run row28022Orientation.signs 2 0xb091b031))).map Grid.toRows)
private def box28022_12_gram23_run0 : Option (Grid 12) := box28022_12_gram23_run0Rows.map Grid.ofRows
private theorem box28022_12_gram23_run0_eq : (box28022_12_gram22_left.bind (run row28022Orientation.signs 2 0xb091b031)) = box28022_12_gram23_run0 := by decide +kernel

private theorem box28022_12_gram23_run : box28022_12_gram22_left.bind (run row28022Orientation.signs 2 0xb091b031) = box28022_12_gram23_run0 :=
  box28022_12_gram23_run0_eq

def box28022_12_gram23 : Tree 12 := .close 2 0xb091b031
private theorem box28022_12_gram23_checked : box28022_12_gram23.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram23_run (by decide +kernel)

private def box28022_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram22_right.bind (run row28022Orientation.signs 32 0xba515341a195a95354b1b6916184a964a653b05386915091b43063b963b465a46184b05395b165b1b6918691b0916091b45153415041a64091b5a05354b150b1b451))).map Grid.toRows)
private def box28022_12_gram24_run0 : Option (Grid 12) := box28022_12_gram24_run0Rows.map Grid.ofRows
private theorem box28022_12_gram24_run0_eq : (box28022_12_gram22_right.bind (run row28022Orientation.signs 32 0xba515341a195a95354b1b6916184a964a653b05386915091b43063b963b465a46184b05395b165b1b6918691b0916091b45153415041a64091b5a05354b150b1b451)) = box28022_12_gram24_run0 := by decide +kernel

private def box28022_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram24_run0.bind (run row28022Orientation.signs 1 0xba51))).map Grid.toRows)
private def box28022_12_gram24_run32 : Option (Grid 12) := box28022_12_gram24_run32Rows.map Grid.ofRows
private theorem box28022_12_gram24_run32_eq : (box28022_12_gram24_run0.bind (run row28022Orientation.signs 1 0xba51)) = box28022_12_gram24_run32 := by decide +kernel

private theorem box28022_12_gram24_run : box28022_12_gram22_right.bind (run row28022Orientation.signs 33 0xba515341a195a95354b1b6916184a964a653b05386915091b43063b963b465a46184b05395b165b1b6918691b0916091b45153415041a64091b5a05354b150b1b451) = box28022_12_gram24_run32 :=
  run_from_eq row28022Orientation.signs 32 1 0xba515341a195a95354b1b6916184a964a653b05386915091b43063b963b465a46184b05395b165b1b6918691b0916091b45153415041a64091b5a05354b150b1b451 box28022_12_gram24_run0_eq (box28022_12_gram24_run32_eq)

private def box28022_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram24_run32 0 0 3 11 (-83463907873266) false).map Grid.toRows)
private def box28022_12_gram24_left : Option (Grid 12) := box28022_12_gram24_leftRows.map Grid.ofRows
private theorem box28022_12_gram24_left_eq : splitChild? row28022Orientation.signs box28022_12_gram24_run32 0 0 3 11 (-83463907873266) false = box28022_12_gram24_left := by decide +kernel

private def box28022_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_12_gram24_run32 0 0 3 11 (-83463907873266) true).map Grid.toRows)
private def box28022_12_gram24_right : Option (Grid 12) := box28022_12_gram24_rightRows.map Grid.ofRows
private theorem box28022_12_gram24_right_eq : splitChild? row28022Orientation.signs box28022_12_gram24_run32 0 0 3 11 (-83463907873266) true = box28022_12_gram24_right := by decide +kernel

private def box28022_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram24_left.bind (run row28022Orientation.signs 32 0x6120218660a4a0628691a291926182612130321082a7a2872186a6b460b46184a864b053b6918691a291509192618261216082a7a1b5a19560b46184a864a9b3ba53b05395b1b6918691a291b0916091509192615341618484939083914354b186912160a1b5a195a6b460b4a964a9b398b394b3b493ba53))).map Grid.toRows)
private def box28022_12_gram25_run0 : Option (Grid 12) := box28022_12_gram25_run0Rows.map Grid.ofRows
private theorem box28022_12_gram25_run0_eq : (box28022_12_gram24_left.bind (run row28022Orientation.signs 32 0x6120218660a4a0628691a291926182612130321082a7a2872186a6b460b46184a864b053b6918691a291509192618261216082a7a1b5a19560b46184a864a9b3ba53b05395b1b6918691a291b0916091509192615341618484939083914354b186912160a1b5a195a6b460b4a964a9b398b394b3b493ba53)) = box28022_12_gram25_run0 := by decide +kernel

private def box28022_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram25_run0.bind (run row28022Orientation.signs 28 0x6120218660a4a0628691a291926182612130321082a7a2872186a6b460b46184a864b053b6918691a291509192618261216082a7a1b5a195))).map Grid.toRows)
private def box28022_12_gram25_run32 : Option (Grid 12) := box28022_12_gram25_run32Rows.map Grid.ofRows
private theorem box28022_12_gram25_run32_eq : (box28022_12_gram25_run0.bind (run row28022Orientation.signs 28 0x6120218660a4a0628691a291926182612130321082a7a2872186a6b460b46184a864b053b6918691a291509192618261216082a7a1b5a195)) = box28022_12_gram25_run32 := by decide +kernel

private theorem box28022_12_gram25_run : box28022_12_gram24_left.bind (run row28022Orientation.signs 60 0x6120218660a4a0628691a291926182612130321082a7a2872186a6b460b46184a864b053b6918691a291509192618261216082a7a1b5a19560b46184a864a9b3ba53b05395b1b6918691a291b0916091509192615341618484939083914354b186912160a1b5a195a6b460b4a964a9b398b394b3b493ba53) = box28022_12_gram25_run32 :=
  run_from_eq row28022Orientation.signs 32 28 0x6120218660a4a0628691a291926182612130321082a7a2872186a6b460b46184a864b053b6918691a291509192618261216082a7a1b5a19560b46184a864a9b3ba53b05395b1b6918691a291b0916091509192615341618484939083914354b186912160a1b5a195a6b460b4a964a9b398b394b3b493ba53 box28022_12_gram25_run0_eq (box28022_12_gram25_run32_eq)

def box28022_12_gram25 : Tree 12 := .close 60 0x6120218660a4a0628691a291926182612130321082a7a2872186a6b460b46184a864b053b6918691a291509192618261216082a7a1b5a19560b46184a864a9b3ba53b05395b1b6918691a291b0916091509192615341618484939083914354b186912160a1b5a195a6b460b4a964a9b398b394b3b493ba53
private theorem box28022_12_gram25_checked : box28022_12_gram25.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box28022_12_gram25_run (by decide +kernel)

private def box28022_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram24_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_12_gram26_run0 : Option (Grid 12) := box28022_12_gram26_run0Rows.map Grid.ofRows
private theorem box28022_12_gram26_run0_eq : (box28022_12_gram24_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_12_gram26_run0 := by decide +kernel

private theorem box28022_12_gram26_run : box28022_12_gram24_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_12_gram26_run0 :=
  box28022_12_gram26_run0_eq

def box28022_12_gram26 : Tree 12 := .close 1 0xb031
private theorem box28022_12_gram26_checked : box28022_12_gram26.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box28022_12_gram26_run (by decide +kernel)

def box28022_12_gram24 : Tree 12 := .split 33 0xba515341a195a95354b1b6916184a964a653b05386915091b43063b963b465a46184b05395b165b1b6918691b0916091b45153415041a64091b5a05354b150b1b451 3 11 (-83463907873266) box28022_12_gram25 box28022_12_gram26
private theorem box28022_12_gram24_checked : box28022_12_gram24.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box28022_12_gram24_run box28022_12_gram24_left_eq box28022_12_gram24_right_eq box28022_12_gram25_checked box28022_12_gram26_checked

def box28022_12_gram22 : Tree 12 := .split 7 0x54b0b053509198b395b3b493b083 1 11 (97933716698868) box28022_12_gram23 box28022_12_gram24
private theorem box28022_12_gram22_checked : box28022_12_gram22.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box28022_12_gram22_run box28022_12_gram22_left_eq box28022_12_gram22_right_eq box28022_12_gram23_checked box28022_12_gram24_checked

def box28022_12_gram14 : Tree 12 := .split 7 0x6591b481b451541095b150b1b091 3 11 (-94839057151027) box28022_12_gram15 box28022_12_gram22
private theorem box28022_12_gram14_checked : box28022_12_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box28022_12_gram14_run box28022_12_gram14_left_eq box28022_12_gram14_right_eq box28022_12_gram15_checked box28022_12_gram22_checked

private def box28022_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram13_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b4a964a953a65395b165b1b691b0916091a951a651b451b19563946184b49384935493904395b165b1b691869165919831943191b5b19595b1b051))).map Grid.toRows)
private def box28022_12_gram27_run0 : Option (Grid 12) := box28022_12_gram27_run0Rows.map Grid.ofRows
private theorem box28022_12_gram27_run0_eq : (box28022_12_gram13_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b4a964a953a65395b165b1b691b0916091a951a651b451b19563946184b49384935493904395b165b1b691869165919831943191b5b19595b1b051)) = box28022_12_gram27_run0 := by decide +kernel

private def box28022_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram27_run0.bind (run row28022Orientation.signs 6 0xa062a691a291a091a9619261))).map Grid.toRows)
private def box28022_12_gram27_run32 : Option (Grid 12) := box28022_12_gram27_run32Rows.map Grid.ofRows
private theorem box28022_12_gram27_run32_eq : (box28022_12_gram27_run0.bind (run row28022Orientation.signs 6 0xa062a691a291a091a9619261)) = box28022_12_gram27_run32 := by decide +kernel

private theorem box28022_12_gram27_run : box28022_12_gram13_right.bind (run row28022Orientation.signs 38 0xa062a691a291a091a96192612160a19560b4a964a953a65395b165b1b691b0916091a951a651b451b19563946184b49384935493904395b165b1b691869165919831943191b5b19595b1b051) = box28022_12_gram27_run32 :=
  run_from_eq row28022Orientation.signs 32 6 0xa062a691a291a091a96192612160a19560b4a964a953a65395b165b1b691b0916091a951a651b451b19563946184b49384935493904395b165b1b691869165919831943191b5b19595b1b051 box28022_12_gram27_run0_eq (box28022_12_gram27_run32_eq)

def box28022_12_gram27 : Tree 12 := .close 38 0xa062a691a291a091a96192612160a19560b4a964a953a65395b165b1b691b0916091a951a651b451b19563946184b49384935493904395b165b1b691869165919831943191b5b19595b1b051
private theorem box28022_12_gram27_checked : box28022_12_gram27.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box28022_12_gram27_run (by decide +kernel)

def box28022_12_gram13 : Tree 12 := .split 0 0x0 1 11 (110623912893575) box28022_12_gram14 box28022_12_gram27
private theorem box28022_12_gram13_checked : box28022_12_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box28022_12_gram13_run box28022_12_gram13_left_eq box28022_12_gram13_right_eq box28022_12_gram14_checked box28022_12_gram27_checked

private def box28022_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_12_gram12_right.bind (run row28022Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box28022_12_gram28_run0 : Option (Grid 12) := box28022_12_gram28_run0Rows.map Grid.ofRows
private theorem box28022_12_gram28_run0_eq : (box28022_12_gram12_right.bind (run row28022Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3)) = box28022_12_gram28_run0 := by decide +kernel

private theorem box28022_12_gram28_run : box28022_12_gram12_right.bind (run row28022Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3) = box28022_12_gram28_run0 :=
  box28022_12_gram28_run0_eq

def box28022_12_gram28 : Tree 12 := .close 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3
private theorem box28022_12_gram28_checked : box28022_12_gram28.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box28022_12_gram28_run (by decide +kernel)

def box28022_12_gram12 : Tree 12 := .split 2 0xb195b051 3 11 (-72088758595504) box28022_12_gram13 box28022_12_gram28
private theorem box28022_12_gram12_checked : box28022_12_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_12_gram12_run box28022_12_gram12_left_eq box28022_12_gram12_right_eq box28022_12_gram13_checked box28022_12_gram28_checked

def box28022_12_gram10 : Tree 12 := .split 0 0x0 1 11 (85243520504161) box28022_12_gram11 box28022_12_gram12
private theorem box28022_12_gram10_checked : box28022_12_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_12_gram10_run box28022_12_gram10_left_eq box28022_12_gram10_right_eq box28022_12_gram11_checked box28022_12_gram12_checked

def box28022_12_gram0 : Tree 12 := .split 6 0xa953a153a043869160918640 3 11 (-117589355706549) box28022_12_gram1 box28022_12_gram10
private theorem box28022_12_gram0_checked : box28022_12_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_12_start = true :=
  Tree.checkToFrom_split_eq box28022_12_gram0_run box28022_12_gram0_left_eq box28022_12_gram0_right_eq box28022_12_gram1_checked box28022_12_gram10_checked

def box28022_12 : CoherenceTree 12 := .box box28022_12_gram0

theorem box28022_12_checked : box28022_12.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box28022_12_gram0)
    box28022_12_start_eq box28022_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
