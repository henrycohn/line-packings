module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box23069_8_start : Option (Grid 12) := box23069_8_startRows.map Grid.ofRows
private theorem box23069_8_start_eq : (some (angleStart row23069Pattern row23069Cuts (208221114021707, 208590549928640))) = box23069_8_start := by decide +kernel

private def box23069_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_start.bind (run row23069Orientation.signs 17 0x2153213032102153213032102153a9602130321095b742a6a064b273a2738273a073))).map Grid.toRows)
private def box23069_8_gram0_run0 : Option (Grid 12) := box23069_8_gram0_run0Rows.map Grid.ofRows
private theorem box23069_8_gram0_run0_eq : (box23069_8_start.bind (run row23069Orientation.signs 17 0x2153213032102153213032102153a9602130321095b742a6a064b273a2738273a073)) = box23069_8_gram0_run0 := by decide +kernel

private theorem box23069_8_gram0_run : box23069_8_start.bind (run row23069Orientation.signs 17 0x2153213032102153213032102153a9602130321095b742a6a064b273a2738273a073) = box23069_8_gram0_run0 :=
  box23069_8_gram0_run0_eq

private def box23069_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram0_run0 0 0 8 9 (115751212583107) false).map Grid.toRows)
private def box23069_8_gram0_left : Option (Grid 12) := box23069_8_gram0_leftRows.map Grid.ofRows
private theorem box23069_8_gram0_left_eq : splitChild? row23069Orientation.signs box23069_8_gram0_run0 0 0 8 9 (115751212583107) false = box23069_8_gram0_left := by decide +kernel

private def box23069_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram0_run0 0 0 8 9 (115751212583107) true).map Grid.toRows)
private def box23069_8_gram0_right : Option (Grid 12) := box23069_8_gram0_rightRows.map Grid.ofRows
private theorem box23069_8_gram0_right_eq : splitChild? row23069Orientation.signs box23069_8_gram0_run0 0 0 8 9 (115751212583107) true = box23069_8_gram0_right := by decide +kernel

private def box23069_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram0_left.bind (run row23069Orientation.signs 18 0x321021537032213032102153213032102153213032102153213032108093215321303210))).map Grid.toRows)
private def box23069_8_gram1_run0 : Option (Grid 12) := box23069_8_gram1_run0Rows.map Grid.ofRows
private theorem box23069_8_gram1_run0_eq : (box23069_8_gram0_left.bind (run row23069Orientation.signs 18 0x321021537032213032102153213032102153213032102153213032108093215321303210)) = box23069_8_gram1_run0 := by decide +kernel

private theorem box23069_8_gram1_run : box23069_8_gram0_left.bind (run row23069Orientation.signs 18 0x321021537032213032102153213032102153213032102153213032108093215321303210) = box23069_8_gram1_run0 :=
  box23069_8_gram1_run0_eq

private def box23069_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram1_run0 0 0 9 10 (98197057581323) false).map Grid.toRows)
private def box23069_8_gram1_left : Option (Grid 12) := box23069_8_gram1_leftRows.map Grid.ofRows
private theorem box23069_8_gram1_left_eq : splitChild? row23069Orientation.signs box23069_8_gram1_run0 0 0 9 10 (98197057581323) false = box23069_8_gram1_left := by decide +kernel

private def box23069_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram1_run0 0 0 9 10 (98197057581323) true).map Grid.toRows)
private def box23069_8_gram1_right : Option (Grid 12) := box23069_8_gram1_rightRows.map Grid.ofRows
private theorem box23069_8_gram1_right_eq : splitChild? row23069Orientation.signs box23069_8_gram1_run0 0 0 9 10 (98197057581323) true = box23069_8_gram1_right := by decide +kernel

private def box23069_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram1_left.bind (run row23069Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23069_8_gram2_run0 : Option (Grid 12) := box23069_8_gram2_run0Rows.map Grid.ofRows
private theorem box23069_8_gram2_run0_eq : (box23069_8_gram1_left.bind (run row23069Orientation.signs 1 0x74a9)) = box23069_8_gram2_run0 := by decide +kernel

private theorem box23069_8_gram2_run : box23069_8_gram1_left.bind (run row23069Orientation.signs 1 0x74a9) = box23069_8_gram2_run0 :=
  box23069_8_gram2_run0_eq

private def box23069_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram2_run0 0 0 8 9 (73201915044437) false).map Grid.toRows)
private def box23069_8_gram2_left : Option (Grid 12) := box23069_8_gram2_leftRows.map Grid.ofRows
private theorem box23069_8_gram2_left_eq : splitChild? row23069Orientation.signs box23069_8_gram2_run0 0 0 8 9 (73201915044437) false = box23069_8_gram2_left := by decide +kernel

private def box23069_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram2_run0 0 0 8 9 (73201915044437) true).map Grid.toRows)
private def box23069_8_gram2_right : Option (Grid 12) := box23069_8_gram2_rightRows.map Grid.ofRows
private theorem box23069_8_gram2_right_eq : splitChild? row23069Orientation.signs box23069_8_gram2_run0 0 0 8 9 (73201915044437) true = box23069_8_gram2_right := by decide +kernel

private def box23069_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram2_left.bind (run row23069Orientation.signs 11 0x73212130712032107094217321535371719491849183))).map Grid.toRows)
private def box23069_8_gram3_run0 : Option (Grid 12) := box23069_8_gram3_run0Rows.map Grid.ofRows
private theorem box23069_8_gram3_run0_eq : (box23069_8_gram2_left.bind (run row23069Orientation.signs 11 0x73212130712032107094217321535371719491849183)) = box23069_8_gram3_run0 := by decide +kernel

private theorem box23069_8_gram3_run : box23069_8_gram2_left.bind (run row23069Orientation.signs 11 0x73212130712032107094217321535371719491849183) = box23069_8_gram3_run0 :=
  box23069_8_gram3_run0_eq

def box23069_8_gram3 : Tree 12 := .close 11 0x73212130712032107094217321535371719491849183
private theorem box23069_8_gram3_checked : box23069_8_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram3_run (by decide +kernel)

private theorem box23069_8_gram4_run : box23069_8_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_8_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_8_gram2_right

private def box23069_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram2_right 0 0 9 10 (62392609532890) false).map Grid.toRows)
private def box23069_8_gram4_left : Option (Grid 12) := box23069_8_gram4_leftRows.map Grid.ofRows
private theorem box23069_8_gram4_left_eq : splitChild? row23069Orientation.signs box23069_8_gram2_right 0 0 9 10 (62392609532890) false = box23069_8_gram4_left := by decide +kernel

private def box23069_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram2_right 0 0 9 10 (62392609532890) true).map Grid.toRows)
private def box23069_8_gram4_right : Option (Grid 12) := box23069_8_gram4_rightRows.map Grid.ofRows
private theorem box23069_8_gram4_right_eq : splitChild? row23069Orientation.signs box23069_8_gram2_right 0 0 9 10 (62392609532890) true = box23069_8_gram4_right := by decide +kernel

private def box23069_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_8_gram5_run0 : Option (Grid 12) := box23069_8_gram5_run0Rows.map Grid.ofRows
private theorem box23069_8_gram5_run0_eq : (box23069_8_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_8_gram5_run0 := by decide +kernel

private theorem box23069_8_gram5_run : box23069_8_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_8_gram5_run0 :=
  box23069_8_gram5_run0_eq

def box23069_8_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_8_gram5_checked : box23069_8_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram5_run (by decide +kernel)

private def box23069_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram4_right.bind (run row23069Orientation.signs 4 0x7120709474a992a7))).map Grid.toRows)
private def box23069_8_gram6_run0 : Option (Grid 12) := box23069_8_gram6_run0Rows.map Grid.ofRows
private theorem box23069_8_gram6_run0_eq : (box23069_8_gram4_right.bind (run row23069Orientation.signs 4 0x7120709474a992a7)) = box23069_8_gram6_run0 := by decide +kernel

private theorem box23069_8_gram6_run : box23069_8_gram4_right.bind (run row23069Orientation.signs 4 0x7120709474a992a7) = box23069_8_gram6_run0 :=
  box23069_8_gram6_run0_eq

private def box23069_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram6_run0 0 0 8 9 (94476563813772) false).map Grid.toRows)
private def box23069_8_gram6_left : Option (Grid 12) := box23069_8_gram6_leftRows.map Grid.ofRows
private theorem box23069_8_gram6_left_eq : splitChild? row23069Orientation.signs box23069_8_gram6_run0 0 0 8 9 (94476563813772) false = box23069_8_gram6_left := by decide +kernel

private def box23069_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram6_run0 0 0 8 9 (94476563813772) true).map Grid.toRows)
private def box23069_8_gram6_right : Option (Grid 12) := box23069_8_gram6_rightRows.map Grid.ofRows
private theorem box23069_8_gram6_right_eq : splitChild? row23069Orientation.signs box23069_8_gram6_run0 0 0 8 9 (94476563813772) true = box23069_8_gram6_right := by decide +kernel

private def box23069_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram6_left.bind (run row23069Orientation.signs 19 0x7194918481939173713232717321213032712130321021737132213032102173719491849183))).map Grid.toRows)
private def box23069_8_gram7_run0 : Option (Grid 12) := box23069_8_gram7_run0Rows.map Grid.ofRows
private theorem box23069_8_gram7_run0_eq : (box23069_8_gram6_left.bind (run row23069Orientation.signs 19 0x7194918481939173713232717321213032712130321021737132213032102173719491849183)) = box23069_8_gram7_run0 := by decide +kernel

private theorem box23069_8_gram7_run : box23069_8_gram6_left.bind (run row23069Orientation.signs 19 0x7194918481939173713232717321213032712130321021737132213032102173719491849183) = box23069_8_gram7_run0 :=
  box23069_8_gram7_run0_eq

def box23069_8_gram7 : Tree 12 := .close 19 0x7194918481939173713232717321213032712130321021737132213032102173719491849183
private theorem box23069_8_gram7_checked : box23069_8_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram7_run (by decide +kernel)

private def box23069_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram6_right.bind (run row23069Orientation.signs 1 0x9583))).map Grid.toRows)
private def box23069_8_gram8_run0 : Option (Grid 12) := box23069_8_gram8_run0Rows.map Grid.ofRows
private theorem box23069_8_gram8_run0_eq : (box23069_8_gram6_right.bind (run row23069Orientation.signs 1 0x9583)) = box23069_8_gram8_run0 := by decide +kernel

private theorem box23069_8_gram8_run : box23069_8_gram6_right.bind (run row23069Orientation.signs 1 0x9583) = box23069_8_gram8_run0 :=
  box23069_8_gram8_run0_eq

private def box23069_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram8_run0 0 0 9 10 (80294833557106) false).map Grid.toRows)
private def box23069_8_gram8_left : Option (Grid 12) := box23069_8_gram8_leftRows.map Grid.ofRows
private theorem box23069_8_gram8_left_eq : splitChild? row23069Orientation.signs box23069_8_gram8_run0 0 0 9 10 (80294833557106) false = box23069_8_gram8_left := by decide +kernel

private def box23069_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram8_run0 0 0 9 10 (80294833557106) true).map Grid.toRows)
private def box23069_8_gram8_right : Option (Grid 12) := box23069_8_gram8_rightRows.map Grid.ofRows
private theorem box23069_8_gram8_right_eq : splitChild? row23069Orientation.signs box23069_8_gram8_run0 0 0 9 10 (80294833557106) true = box23069_8_gram8_right := by decide +kernel

private def box23069_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram8_left.bind (run row23069Orientation.signs 3 0x76a474a9b9a8))).map Grid.toRows)
private def box23069_8_gram9_run0 : Option (Grid 12) := box23069_8_gram9_run0Rows.map Grid.ofRows
private theorem box23069_8_gram9_run0_eq : (box23069_8_gram8_left.bind (run row23069Orientation.signs 3 0x76a474a9b9a8)) = box23069_8_gram9_run0 := by decide +kernel

private theorem box23069_8_gram9_run : box23069_8_gram8_left.bind (run row23069Orientation.signs 3 0x76a474a9b9a8) = box23069_8_gram9_run0 :=
  box23069_8_gram9_run0_eq

private def box23069_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram9_run0 0 0 8 9 (105113888198439) false).map Grid.toRows)
private def box23069_8_gram9_left : Option (Grid 12) := box23069_8_gram9_leftRows.map Grid.ofRows
private theorem box23069_8_gram9_left_eq : splitChild? row23069Orientation.signs box23069_8_gram9_run0 0 0 8 9 (105113888198439) false = box23069_8_gram9_left := by decide +kernel

private def box23069_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram9_run0 0 0 8 9 (105113888198439) true).map Grid.toRows)
private def box23069_8_gram9_right : Option (Grid 12) := box23069_8_gram9_rightRows.map Grid.ofRows
private theorem box23069_8_gram9_right_eq : splitChild? row23069Orientation.signs box23069_8_gram9_run0 0 0 8 9 (105113888198439) true = box23069_8_gram9_right := by decide +kernel

private def box23069_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram9_left.bind (run row23069Orientation.signs 25 0x429792a692a4a27442312130321043a9429743a692a3a273217371322130321073a963a9a3982173a3b8b398719491849183))).map Grid.toRows)
private def box23069_8_gram10_run0 : Option (Grid 12) := box23069_8_gram10_run0Rows.map Grid.ofRows
private theorem box23069_8_gram10_run0_eq : (box23069_8_gram9_left.bind (run row23069Orientation.signs 25 0x429792a692a4a27442312130321043a9429743a692a3a273217371322130321073a963a9a3982173a3b8b398719491849183)) = box23069_8_gram10_run0 := by decide +kernel

private theorem box23069_8_gram10_run : box23069_8_gram9_left.bind (run row23069Orientation.signs 25 0x429792a692a4a27442312130321043a9429743a692a3a273217371322130321073a963a9a3982173a3b8b398719491849183) = box23069_8_gram10_run0 :=
  box23069_8_gram10_run0_eq

def box23069_8_gram10 : Tree 12 := .close 25 0x429792a692a4a27442312130321043a9429743a692a3a273217371322130321073a963a9a3982173a3b8b398719491849183
private theorem box23069_8_gram10_checked : box23069_8_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram10_run (by decide +kernel)

private def box23069_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram9_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583))).map Grid.toRows)
private def box23069_8_gram11_run0 : Option (Grid 12) := box23069_8_gram11_run0Rows.map Grid.ofRows
private theorem box23069_8_gram11_run0_eq : (box23069_8_gram9_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583)) = box23069_8_gram11_run0 := by decide +kernel

private theorem box23069_8_gram11_run : box23069_8_gram9_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583) = box23069_8_gram11_run0 :=
  box23069_8_gram11_run0_eq

private def box23069_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram11_run0 0 0 9 10 (71343721544998) false).map Grid.toRows)
private def box23069_8_gram11_left : Option (Grid 12) := box23069_8_gram11_leftRows.map Grid.ofRows
private theorem box23069_8_gram11_left_eq : splitChild? row23069Orientation.signs box23069_8_gram11_run0 0 0 9 10 (71343721544998) false = box23069_8_gram11_left := by decide +kernel

private def box23069_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram11_run0 0 0 9 10 (71343721544998) true).map Grid.toRows)
private def box23069_8_gram11_right : Option (Grid 12) := box23069_8_gram11_rightRows.map Grid.ofRows
private theorem box23069_8_gram11_right_eq : splitChild? row23069Orientation.signs box23069_8_gram11_run0 0 0 9 10 (71343721544998) true = box23069_8_gram11_right := by decide +kernel

private def box23069_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram11_left.bind (run row23069Orientation.signs 3 0xa49797a474a9))).map Grid.toRows)
private def box23069_8_gram12_run0 : Option (Grid 12) := box23069_8_gram12_run0Rows.map Grid.ofRows
private theorem box23069_8_gram12_run0_eq : (box23069_8_gram11_left.bind (run row23069Orientation.signs 3 0xa49797a474a9)) = box23069_8_gram12_run0 := by decide +kernel

private theorem box23069_8_gram12_run : box23069_8_gram11_left.bind (run row23069Orientation.signs 3 0xa49797a474a9) = box23069_8_gram12_run0 :=
  box23069_8_gram12_run0_eq

def box23069_8_gram12 : Tree 12 := .close 3 0xa49797a474a9
private theorem box23069_8_gram12_checked : box23069_8_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram12_run (by decide +kernel)

private def box23069_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram11_right.bind (run row23069Orientation.signs 19 0x97646472423143a9a3984297927543baa3b8b398b48795b6b375756287a976a9b4a9b9a892a7))).map Grid.toRows)
private def box23069_8_gram13_run0 : Option (Grid 12) := box23069_8_gram13_run0Rows.map Grid.ofRows
private theorem box23069_8_gram13_run0_eq : (box23069_8_gram11_right.bind (run row23069Orientation.signs 19 0x97646472423143a9a3984297927543baa3b8b398b48795b6b375756287a976a9b4a9b9a892a7)) = box23069_8_gram13_run0 := by decide +kernel

private theorem box23069_8_gram13_run : box23069_8_gram11_right.bind (run row23069Orientation.signs 19 0x97646472423143a9a3984297927543baa3b8b398b48795b6b375756287a976a9b4a9b9a892a7) = box23069_8_gram13_run0 :=
  box23069_8_gram13_run0_eq

def box23069_8_gram13 : Tree 12 := .close 19 0x97646472423143a9a3984297927543baa3b8b398b48795b6b375756287a976a9b4a9b9a892a7
private theorem box23069_8_gram13_checked : box23069_8_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram13_run (by decide +kernel)

def box23069_8_gram11 : Tree 12 := .split 5 0x65b2b253b398b9a89583 9 10 (71343721544998) box23069_8_gram12 box23069_8_gram13
private theorem box23069_8_gram11_checked : box23069_8_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram11_run box23069_8_gram11_left_eq box23069_8_gram11_right_eq box23069_8_gram12_checked box23069_8_gram13_checked

def box23069_8_gram9 : Tree 12 := .split 3 0x76a474a9b9a8 8 9 (105113888198439) box23069_8_gram10 box23069_8_gram11
private theorem box23069_8_gram9_checked : box23069_8_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram9_run box23069_8_gram9_left_eq box23069_8_gram9_right_eq box23069_8_gram10_checked box23069_8_gram11_checked

private def box23069_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram8_right.bind (run row23069Orientation.signs 3 0xb9a892a792a6))).map Grid.toRows)
private def box23069_8_gram14_run0 : Option (Grid 12) := box23069_8_gram14_run0Rows.map Grid.ofRows
private theorem box23069_8_gram14_run0_eq : (box23069_8_gram8_right.bind (run row23069Orientation.signs 3 0xb9a892a792a6)) = box23069_8_gram14_run0 := by decide +kernel

private theorem box23069_8_gram14_run : box23069_8_gram8_right.bind (run row23069Orientation.signs 3 0xb9a892a792a6) = box23069_8_gram14_run0 :=
  box23069_8_gram14_run0_eq

private def box23069_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram14_run0 0 0 8 9 (105113888198439) false).map Grid.toRows)
private def box23069_8_gram14_left : Option (Grid 12) := box23069_8_gram14_leftRows.map Grid.ofRows
private theorem box23069_8_gram14_left_eq : splitChild? row23069Orientation.signs box23069_8_gram14_run0 0 0 8 9 (105113888198439) false = box23069_8_gram14_left := by decide +kernel

private def box23069_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram14_run0 0 0 8 9 (105113888198439) true).map Grid.toRows)
private def box23069_8_gram14_right : Option (Grid 12) := box23069_8_gram14_rightRows.map Grid.ofRows
private theorem box23069_8_gram14_right_eq : splitChild? row23069Orientation.signs box23069_8_gram14_run0 0 0 8 9 (105113888198439) true = box23069_8_gram14_right := by decide +kernel

private def box23069_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram14_left.bind (run row23069Orientation.signs 8 0x825365b282b9b253b398b9a891849183))).map Grid.toRows)
private def box23069_8_gram15_run0 : Option (Grid 12) := box23069_8_gram15_run0Rows.map Grid.ofRows
private theorem box23069_8_gram15_run0_eq : (box23069_8_gram14_left.bind (run row23069Orientation.signs 8 0x825365b282b9b253b398b9a891849183)) = box23069_8_gram15_run0 := by decide +kernel

private theorem box23069_8_gram15_run : box23069_8_gram14_left.bind (run row23069Orientation.signs 8 0x825365b282b9b253b398b9a891849183) = box23069_8_gram15_run0 :=
  box23069_8_gram15_run0_eq

private def box23069_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram15_run0 0 0 9 10 (89245945569214) false).map Grid.toRows)
private def box23069_8_gram15_left : Option (Grid 12) := box23069_8_gram15_leftRows.map Grid.ofRows
private theorem box23069_8_gram15_left_eq : splitChild? row23069Orientation.signs box23069_8_gram15_run0 0 0 9 10 (89245945569214) false = box23069_8_gram15_left := by decide +kernel

private def box23069_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram15_run0 0 0 9 10 (89245945569214) true).map Grid.toRows)
private def box23069_8_gram15_right : Option (Grid 12) := box23069_8_gram15_rightRows.map Grid.ofRows
private theorem box23069_8_gram15_right_eq : splitChild? row23069Orientation.signs box23069_8_gram15_run0 0 0 9 10 (89245945569214) true = box23069_8_gram15_right := by decide +kernel

private def box23069_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram15_left.bind (run row23069Orientation.signs 17 0x70424231703140312130321073a943a9a39843a72173a3b8b3984297719474a9b9a8))).map Grid.toRows)
private def box23069_8_gram16_run0 : Option (Grid 12) := box23069_8_gram16_run0Rows.map Grid.ofRows
private theorem box23069_8_gram16_run0_eq : (box23069_8_gram15_left.bind (run row23069Orientation.signs 17 0x70424231703140312130321073a943a9a39843a72173a3b8b3984297719474a9b9a8)) = box23069_8_gram16_run0 := by decide +kernel

private theorem box23069_8_gram16_run : box23069_8_gram15_left.bind (run row23069Orientation.signs 17 0x70424231703140312130321073a943a9a39843a72173a3b8b3984297719474a9b9a8) = box23069_8_gram16_run0 :=
  box23069_8_gram16_run0_eq

def box23069_8_gram16 : Tree 12 := .close 17 0x70424231703140312130321073a943a9a39843a72173a3b8b3984297719474a9b9a8
private theorem box23069_8_gram16_checked : box23069_8_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram16_run (by decide +kernel)

private def box23069_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram15_right.bind (run row23069Orientation.signs 32 0x817587a47194918484938193918391434382756281424281827143212130321084ba76a9b48742872187829687957185719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6))).map Grid.toRows)
private def box23069_8_gram17_run0 : Option (Grid 12) := box23069_8_gram17_run0Rows.map Grid.ofRows
private theorem box23069_8_gram17_run0_eq : (box23069_8_gram15_right.bind (run row23069Orientation.signs 32 0x817587a47194918484938193918391434382756281424281827143212130321084ba76a9b48742872187829687957185719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6)) = box23069_8_gram17_run0 := by decide +kernel

private def box23069_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram17_run0.bind (run row23069Orientation.signs 6 0x817587a47194918484938193))).map Grid.toRows)
private def box23069_8_gram17_run32 : Option (Grid 12) := box23069_8_gram17_run32Rows.map Grid.ofRows
private theorem box23069_8_gram17_run32_eq : (box23069_8_gram17_run0.bind (run row23069Orientation.signs 6 0x817587a47194918484938193)) = box23069_8_gram17_run32 := by decide +kernel

private theorem box23069_8_gram17_run : box23069_8_gram15_right.bind (run row23069Orientation.signs 38 0x817587a47194918484938193918391434382756281424281827143212130321084ba76a9b48742872187829687957185719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6) = box23069_8_gram17_run32 :=
  run_from_eq row23069Orientation.signs 32 6 0x817587a47194918484938193918391434382756281424281827143212130321084ba76a9b48742872187829687957185719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6 box23069_8_gram17_run0_eq (box23069_8_gram17_run32_eq)

def box23069_8_gram17 : Tree 12 := .close 38 0x817587a47194918484938193918391434382756281424281827143212130321084ba76a9b48742872187829687957185719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6
private theorem box23069_8_gram17_checked : box23069_8_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram17_run (by decide +kernel)

def box23069_8_gram15 : Tree 12 := .split 8 0x825365b282b9b253b398b9a891849183 9 10 (89245945569214) box23069_8_gram16 box23069_8_gram17
private theorem box23069_8_gram15_checked : box23069_8_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram15_run box23069_8_gram15_left_eq box23069_8_gram15_right_eq box23069_8_gram16_checked box23069_8_gram17_checked

private def box23069_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram14_right.bind (run row23069Orientation.signs 16 0x95a7a5b3956292b6a385a5b3b25365b2b398b25387a9b9a8a598b398a3989583))).map Grid.toRows)
private def box23069_8_gram18_run0 : Option (Grid 12) := box23069_8_gram18_run0Rows.map Grid.ofRows
private theorem box23069_8_gram18_run0_eq : (box23069_8_gram14_right.bind (run row23069Orientation.signs 16 0x95a7a5b3956292b6a385a5b3b25365b2b398b25387a9b9a8a598b398a3989583)) = box23069_8_gram18_run0 := by decide +kernel

private theorem box23069_8_gram18_run : box23069_8_gram14_right.bind (run row23069Orientation.signs 16 0x95a7a5b3956292b6a385a5b3b25365b2b398b25387a9b9a8a598b398a3989583) = box23069_8_gram18_run0 :=
  box23069_8_gram18_run0_eq

private def box23069_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram18_run0 0 0 9 10 (89245945569214) false).map Grid.toRows)
private def box23069_8_gram18_left : Option (Grid 12) := box23069_8_gram18_leftRows.map Grid.ofRows
private theorem box23069_8_gram18_left_eq : splitChild? row23069Orientation.signs box23069_8_gram18_run0 0 0 9 10 (89245945569214) false = box23069_8_gram18_left := by decide +kernel

private def box23069_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram18_run0 0 0 9 10 (89245945569214) true).map Grid.toRows)
private def box23069_8_gram18_right : Option (Grid 12) := box23069_8_gram18_rightRows.map Grid.ofRows
private theorem box23069_8_gram18_right_eq : splitChild? row23069Orientation.signs box23069_8_gram18_run0 0 0 9 10 (89245945569214) true = box23069_8_gram18_right := by decide +kernel

private def box23069_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram18_left.bind (run row23069Orientation.signs 12 0x958385ba95a7a597a5b3756276a9a38576a474a964a9a597))).map Grid.toRows)
private def box23069_8_gram19_run0 : Option (Grid 12) := box23069_8_gram19_run0Rows.map Grid.ofRows
private theorem box23069_8_gram19_run0_eq : (box23069_8_gram18_left.bind (run row23069Orientation.signs 12 0x958385ba95a7a597a5b3756276a9a38576a474a964a9a597)) = box23069_8_gram19_run0 := by decide +kernel

private theorem box23069_8_gram19_run : box23069_8_gram18_left.bind (run row23069Orientation.signs 12 0x958385ba95a7a597a5b3756276a9a38576a474a964a9a597) = box23069_8_gram19_run0 :=
  box23069_8_gram19_run0_eq

def box23069_8_gram19 : Tree 12 := .close 12 0x958385ba95a7a597a5b3756276a9a38576a474a964a9a597
private theorem box23069_8_gram19_checked : box23069_8_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram19_run (by decide +kernel)

private def box23069_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram18_right.bind (run row23069Orientation.signs 17 0x857475625481764085ba84ba54baa5b987a976a9b4a974a964a9b9a895a7a597b487))).map Grid.toRows)
private def box23069_8_gram20_run0 : Option (Grid 12) := box23069_8_gram20_run0Rows.map Grid.ofRows
private theorem box23069_8_gram20_run0_eq : (box23069_8_gram18_right.bind (run row23069Orientation.signs 17 0x857475625481764085ba84ba54baa5b987a976a9b4a974a964a9b9a895a7a597b487)) = box23069_8_gram20_run0 := by decide +kernel

private theorem box23069_8_gram20_run : box23069_8_gram18_right.bind (run row23069Orientation.signs 17 0x857475625481764085ba84ba54baa5b987a976a9b4a974a964a9b9a895a7a597b487) = box23069_8_gram20_run0 :=
  box23069_8_gram20_run0_eq

def box23069_8_gram20 : Tree 12 := .close 17 0x857475625481764085ba84ba54baa5b987a976a9b4a974a964a9b9a895a7a597b487
private theorem box23069_8_gram20_checked : box23069_8_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram20_run (by decide +kernel)

def box23069_8_gram18 : Tree 12 := .split 16 0x95a7a5b3956292b6a385a5b3b25365b2b398b25387a9b9a8a598b398a3989583 9 10 (89245945569214) box23069_8_gram19 box23069_8_gram20
private theorem box23069_8_gram18_checked : box23069_8_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram18_run box23069_8_gram18_left_eq box23069_8_gram18_right_eq box23069_8_gram19_checked box23069_8_gram20_checked

def box23069_8_gram14 : Tree 12 := .split 3 0xb9a892a792a6 8 9 (105113888198439) box23069_8_gram15 box23069_8_gram18
private theorem box23069_8_gram14_checked : box23069_8_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram14_run box23069_8_gram14_left_eq box23069_8_gram14_right_eq box23069_8_gram15_checked box23069_8_gram18_checked

def box23069_8_gram8 : Tree 12 := .split 1 0x9583 9 10 (80294833557106) box23069_8_gram9 box23069_8_gram14
private theorem box23069_8_gram8_checked : box23069_8_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram8_run box23069_8_gram8_left_eq box23069_8_gram8_right_eq box23069_8_gram9_checked box23069_8_gram14_checked

def box23069_8_gram6 : Tree 12 := .split 4 0x7120709474a992a7 8 9 (94476563813772) box23069_8_gram7 box23069_8_gram8
private theorem box23069_8_gram6_checked : box23069_8_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram6_run box23069_8_gram6_left_eq box23069_8_gram6_right_eq box23069_8_gram7_checked box23069_8_gram8_checked

def box23069_8_gram4 : Tree 12 := .split 0 0x0 9 10 (62392609532890) box23069_8_gram5 box23069_8_gram6
private theorem box23069_8_gram4_checked : box23069_8_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram4_run box23069_8_gram4_left_eq box23069_8_gram4_right_eq box23069_8_gram5_checked box23069_8_gram6_checked

def box23069_8_gram2 : Tree 12 := .split 1 0x74a9 8 9 (73201915044437) box23069_8_gram3 box23069_8_gram4
private theorem box23069_8_gram2_checked : box23069_8_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram2_run box23069_8_gram2_left_eq box23069_8_gram2_right_eq box23069_8_gram3_checked box23069_8_gram4_checked

private def box23069_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram1_right.bind (run row23069Orientation.signs 32 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a6a385a094b9a3a573a273b253a072a532a960a32074a9b3a9a3b8b3a892a790a7b297a29792a6a27370a2a372a072a960a32092a7a29792a6a094))).map Grid.toRows)
private def box23069_8_gram21_run0 : Option (Grid 12) := box23069_8_gram21_run0Rows.map Grid.ofRows
private theorem box23069_8_gram21_run0_eq : (box23069_8_gram1_right.bind (run row23069Orientation.signs 32 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a6a385a094b9a3a573a273b253a072a532a960a32074a9b3a9a3b8b3a892a790a7b297a29792a6a27370a2a372a072a960a32092a7a29792a6a094)) = box23069_8_gram21_run0 := by decide +kernel

private def box23069_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram21_run0.bind (run row23069Orientation.signs 32 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7))).map Grid.toRows)
private def box23069_8_gram21_run32 : Option (Grid 12) := box23069_8_gram21_run32Rows.map Grid.ofRows
private theorem box23069_8_gram21_run32_eq : (box23069_8_gram21_run0.bind (run row23069Orientation.signs 32 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7)) = box23069_8_gram21_run32 := by decide +kernel

private def box23069_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram21_run32.bind (run row23069Orientation.signs 13 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a230))).map Grid.toRows)
private def box23069_8_gram21_run64 : Option (Grid 12) := box23069_8_gram21_run64Rows.map Grid.ofRows
private theorem box23069_8_gram21_run64_eq : (box23069_8_gram21_run32.bind (run row23069Orientation.signs 13 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a230)) = box23069_8_gram21_run64 := by decide +kernel

private theorem box23069_8_gram21_run : box23069_8_gram1_right.bind (run row23069Orientation.signs 77 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a6a385a094b9a3a573a273b253a072a532a960a32074a9b3a9a3b8b3a892a790a7b297a29792a6a27370a2a372a072a960a32092a7a29792a6a094) = box23069_8_gram21_run64 :=
  run_from_eq row23069Orientation.signs 32 45 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a6a385a094b9a3a573a273b253a072a532a960a32074a9b3a9a3b8b3a892a790a7b297a29792a6a27370a2a372a072a960a32092a7a29792a6a094 box23069_8_gram21_run0_eq (run_from_eq row23069Orientation.signs 32 13 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7 box23069_8_gram21_run32_eq (box23069_8_gram21_run64_eq))

def box23069_8_gram21 : Tree 12 := .close 77 0xb1a5a194a5b3b1939143a3824382a182a53282a142814321a2302130a320321053bab3a943a9a3b8b3a8a297429792a6a385a194a0942184a5b3b9a391a3a2738253a532428182a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a6a385a094b9a3a573a273b253a072a532a960a32074a9b3a9a3b8b3a892a790a7b297a29792a6a27370a2a372a072a960a32092a7a29792a6a094
private theorem box23069_8_gram21_checked : box23069_8_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram21_run (by decide +kernel)

def box23069_8_gram1 : Tree 12 := .split 18 0x321021537032213032102153213032102153213032102153213032108093215321303210 9 10 (98197057581323) box23069_8_gram2 box23069_8_gram21
private theorem box23069_8_gram1_checked : box23069_8_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram1_run box23069_8_gram1_left_eq box23069_8_gram1_right_eq box23069_8_gram2_checked box23069_8_gram21_checked

private def box23069_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram0_right.bind (run row23069Orientation.signs 17 0x21303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23069_8_gram22_run0 : Option (Grid 12) := box23069_8_gram22_run0Rows.map Grid.ofRows
private theorem box23069_8_gram22_run0_eq : (box23069_8_gram0_right.bind (run row23069Orientation.signs 17 0x21303210215321303210215321303210215321303210215321303210215321303210)) = box23069_8_gram22_run0 := by decide +kernel

private theorem box23069_8_gram22_run : box23069_8_gram0_right.bind (run row23069Orientation.signs 17 0x21303210215321303210215321303210215321303210215321303210215321303210) = box23069_8_gram22_run0 :=
  box23069_8_gram22_run0_eq

private def box23069_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram22_run0 0 0 9 10 (75402259697823) false).map Grid.toRows)
private def box23069_8_gram22_left : Option (Grid 12) := box23069_8_gram22_leftRows.map Grid.ofRows
private theorem box23069_8_gram22_left_eq : splitChild? row23069Orientation.signs box23069_8_gram22_run0 0 0 9 10 (75402259697823) false = box23069_8_gram22_left := by decide +kernel

private def box23069_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram22_run0 0 0 9 10 (75402259697823) true).map Grid.toRows)
private def box23069_8_gram22_right : Option (Grid 12) := box23069_8_gram22_rightRows.map Grid.ofRows
private theorem box23069_8_gram22_right_eq : splitChild? row23069Orientation.signs box23069_8_gram22_run0 0 0 9 10 (75402259697823) true = box23069_8_gram22_right := by decide +kernel

private def box23069_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram22_left.bind (run row23069Orientation.signs 2 0x958374a9))).map Grid.toRows)
private def box23069_8_gram23_run0 : Option (Grid 12) := box23069_8_gram23_run0Rows.map Grid.ofRows
private theorem box23069_8_gram23_run0_eq : (box23069_8_gram22_left.bind (run row23069Orientation.signs 2 0x958374a9)) = box23069_8_gram23_run0 := by decide +kernel

private theorem box23069_8_gram23_run : box23069_8_gram22_left.bind (run row23069Orientation.signs 2 0x958374a9) = box23069_8_gram23_run0 :=
  box23069_8_gram23_run0_eq

private def box23069_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram23_run0 0 0 8 9 (149877075236146) false).map Grid.toRows)
private def box23069_8_gram23_left : Option (Grid 12) := box23069_8_gram23_leftRows.map Grid.ofRows
private theorem box23069_8_gram23_left_eq : splitChild? row23069Orientation.signs box23069_8_gram23_run0 0 0 8 9 (149877075236146) false = box23069_8_gram23_left := by decide +kernel

private def box23069_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram23_run0 0 0 8 9 (149877075236146) true).map Grid.toRows)
private def box23069_8_gram23_right : Option (Grid 12) := box23069_8_gram23_rightRows.map Grid.ofRows
private theorem box23069_8_gram23_right_eq : splitChild? row23069Orientation.signs box23069_8_gram23_run0 0 0 8 9 (149877075236146) true = box23069_8_gram23_right := by decide +kernel

private def box23069_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram23_left.bind (run row23069Orientation.signs 10 0x76a4a97474a9a97474a9a97474a9a97474a9a974))).map Grid.toRows)
private def box23069_8_gram24_run0 : Option (Grid 12) := box23069_8_gram24_run0Rows.map Grid.ofRows
private theorem box23069_8_gram24_run0_eq : (box23069_8_gram23_left.bind (run row23069Orientation.signs 10 0x76a4a97474a9a97474a9a97474a9a97474a9a974)) = box23069_8_gram24_run0 := by decide +kernel

private theorem box23069_8_gram24_run : box23069_8_gram23_left.bind (run row23069Orientation.signs 10 0x76a4a97474a9a97474a9a97474a9a97474a9a974) = box23069_8_gram24_run0 :=
  box23069_8_gram24_run0_eq

private def box23069_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram24_run0 0 0 8 9 (132814143909626) false).map Grid.toRows)
private def box23069_8_gram24_left : Option (Grid 12) := box23069_8_gram24_leftRows.map Grid.ofRows
private theorem box23069_8_gram24_left_eq : splitChild? row23069Orientation.signs box23069_8_gram24_run0 0 0 8 9 (132814143909626) false = box23069_8_gram24_left := by decide +kernel

private def box23069_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram24_run0 0 0 8 9 (132814143909626) true).map Grid.toRows)
private def box23069_8_gram24_right : Option (Grid 12) := box23069_8_gram24_rightRows.map Grid.ofRows
private theorem box23069_8_gram24_right_eq : splitChild? row23069Orientation.signs box23069_8_gram24_run0 0 0 8 9 (132814143909626) true = box23069_8_gram24_right := by decide +kernel

private def box23069_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram24_left.bind (run row23069Orientation.signs 4 0x65b2b253b398b9a8))).map Grid.toRows)
private def box23069_8_gram25_run0 : Option (Grid 12) := box23069_8_gram25_run0Rows.map Grid.ofRows
private theorem box23069_8_gram25_run0_eq : (box23069_8_gram24_left.bind (run row23069Orientation.signs 4 0x65b2b253b398b9a8)) = box23069_8_gram25_run0 := by decide +kernel

private theorem box23069_8_gram25_run : box23069_8_gram24_left.bind (run row23069Orientation.signs 4 0x65b2b253b398b9a8) = box23069_8_gram25_run0 :=
  box23069_8_gram25_run0_eq

private def box23069_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram25_run0 0 0 9 10 (66477144804748) false).map Grid.toRows)
private def box23069_8_gram25_left : Option (Grid 12) := box23069_8_gram25_leftRows.map Grid.ofRows
private theorem box23069_8_gram25_left_eq : splitChild? row23069Orientation.signs box23069_8_gram25_run0 0 0 9 10 (66477144804748) false = box23069_8_gram25_left := by decide +kernel

private def box23069_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram25_run0 0 0 9 10 (66477144804748) true).map Grid.toRows)
private def box23069_8_gram25_right : Option (Grid 12) := box23069_8_gram25_rightRows.map Grid.ofRows
private theorem box23069_8_gram25_right_eq : splitChild? row23069Orientation.signs box23069_8_gram25_run0 0 0 9 10 (66477144804748) true = box23069_8_gram25_right := by decide +kernel

private def box23069_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram25_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_8_gram26_run0 : Option (Grid 12) := box23069_8_gram26_run0Rows.map Grid.ofRows
private theorem box23069_8_gram26_run0_eq : (box23069_8_gram25_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_8_gram26_run0 := by decide +kernel

private theorem box23069_8_gram26_run : box23069_8_gram25_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_8_gram26_run0 :=
  box23069_8_gram26_run0_eq

def box23069_8_gram26 : Tree 12 := .close 1 0xa794
private theorem box23069_8_gram26_checked : box23069_8_gram26.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram26_run (by decide +kernel)

private def box23069_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram25_right.bind (run row23069Orientation.signs 32 0xa59795a6a596a5b39583534185ba43a9a3b895a7a5976597548795a64395b37595a4a5b3756284ba73a9a3b8b398a5976597b4875487b3759562756287a976a9b4a9b9a8a59892a792a6))).map Grid.toRows)
private def box23069_8_gram27_run0 : Option (Grid 12) := box23069_8_gram27_run0Rows.map Grid.ofRows
private theorem box23069_8_gram27_run0_eq : (box23069_8_gram25_right.bind (run row23069Orientation.signs 32 0xa59795a6a596a5b39583534185ba43a9a3b895a7a5976597548795a64395b37595a4a5b3756284ba73a9a3b8b398a5976597b4875487b3759562756287a976a9b4a9b9a8a59892a792a6)) = box23069_8_gram27_run0 := by decide +kernel

private def box23069_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram27_run0.bind (run row23069Orientation.signs 5 0xa59795a6a596a5b39583))).map Grid.toRows)
private def box23069_8_gram27_run32 : Option (Grid 12) := box23069_8_gram27_run32Rows.map Grid.ofRows
private theorem box23069_8_gram27_run32_eq : (box23069_8_gram27_run0.bind (run row23069Orientation.signs 5 0xa59795a6a596a5b39583)) = box23069_8_gram27_run32 := by decide +kernel

private theorem box23069_8_gram27_run : box23069_8_gram25_right.bind (run row23069Orientation.signs 37 0xa59795a6a596a5b39583534185ba43a9a3b895a7a5976597548795a64395b37595a4a5b3756284ba73a9a3b8b398a5976597b4875487b3759562756287a976a9b4a9b9a8a59892a792a6) = box23069_8_gram27_run32 :=
  run_from_eq row23069Orientation.signs 32 5 0xa59795a6a596a5b39583534185ba43a9a3b895a7a5976597548795a64395b37595a4a5b3756284ba73a9a3b8b398a5976597b4875487b3759562756287a976a9b4a9b9a8a59892a792a6 box23069_8_gram27_run0_eq (box23069_8_gram27_run32_eq)

def box23069_8_gram27 : Tree 12 := .close 37 0xa59795a6a596a5b39583534185ba43a9a3b895a7a5976597548795a64395b37595a4a5b3756284ba73a9a3b8b398a5976597b4875487b3759562756287a976a9b4a9b9a8a59892a792a6
private theorem box23069_8_gram27_checked : box23069_8_gram27.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram27_run (by decide +kernel)

def box23069_8_gram25 : Tree 12 := .split 4 0x65b2b253b398b9a8 9 10 (66477144804748) box23069_8_gram26 box23069_8_gram27
private theorem box23069_8_gram25_checked : box23069_8_gram25.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram25_run box23069_8_gram25_left_eq box23069_8_gram25_right_eq box23069_8_gram26_checked box23069_8_gram27_checked

private def box23069_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram24_right.bind (run row23069Orientation.signs 18 0x70858053507270527581508187518051803170315021718571948193915387a991849583))).map Grid.toRows)
private def box23069_8_gram28_run0 : Option (Grid 12) := box23069_8_gram28_run0Rows.map Grid.ofRows
private theorem box23069_8_gram28_run0_eq : (box23069_8_gram24_right.bind (run row23069Orientation.signs 18 0x70858053507270527581508187518051803170315021718571948193915387a991849583)) = box23069_8_gram28_run0 := by decide +kernel

private theorem box23069_8_gram28_run : box23069_8_gram24_right.bind (run row23069Orientation.signs 18 0x70858053507270527581508187518051803170315021718571948193915387a991849583) = box23069_8_gram28_run0 :=
  box23069_8_gram28_run0_eq

def box23069_8_gram28 : Tree 12 := .close 18 0x70858053507270527581508187518051803170315021718571948193915387a991849583
private theorem box23069_8_gram28_checked : box23069_8_gram28.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram28_run (by decide +kernel)

def box23069_8_gram24 : Tree 12 := .split 10 0x76a4a97474a9a97474a9a97474a9a97474a9a974 8 9 (132814143909626) box23069_8_gram25 box23069_8_gram28
private theorem box23069_8_gram24_checked : box23069_8_gram24.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram24_run box23069_8_gram24_left_eq box23069_8_gram24_right_eq box23069_8_gram25_checked box23069_8_gram28_checked

private def box23069_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram23_right.bind (run row23069Orientation.signs 2 0xa098a974))).map Grid.toRows)
private def box23069_8_gram29_run0 : Option (Grid 12) := box23069_8_gram29_run0Rows.map Grid.ofRows
private theorem box23069_8_gram29_run0_eq : (box23069_8_gram23_right.bind (run row23069Orientation.signs 2 0xa098a974)) = box23069_8_gram29_run0 := by decide +kernel

private theorem box23069_8_gram29_run : box23069_8_gram23_right.bind (run row23069Orientation.signs 2 0xa098a974) = box23069_8_gram29_run0 :=
  box23069_8_gram29_run0_eq

def box23069_8_gram29 : Tree 12 := .close 2 0xa098a974
private theorem box23069_8_gram29_checked : box23069_8_gram29.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram29_run (by decide +kernel)

def box23069_8_gram23 : Tree 12 := .split 2 0x958374a9 8 9 (149877075236146) box23069_8_gram24 box23069_8_gram29
private theorem box23069_8_gram23_checked : box23069_8_gram23.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram23_run box23069_8_gram23_left_eq box23069_8_gram23_right_eq box23069_8_gram24_checked box23069_8_gram29_checked

private def box23069_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram22_right.bind (run row23069Orientation.signs 8 0x958398ba86a9a9b8b9a892a792a698a4))).map Grid.toRows)
private def box23069_8_gram30_run0 : Option (Grid 12) := box23069_8_gram30_run0Rows.map Grid.ofRows
private theorem box23069_8_gram30_run0_eq : (box23069_8_gram22_right.bind (run row23069Orientation.signs 8 0x958398ba86a9a9b8b9a892a792a698a4)) = box23069_8_gram30_run0 := by decide +kernel

private theorem box23069_8_gram30_run : box23069_8_gram22_right.bind (run row23069Orientation.signs 8 0x958398ba86a9a9b8b9a892a792a698a4) = box23069_8_gram30_run0 :=
  box23069_8_gram30_run0_eq

private def box23069_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram30_run0 0 0 8 9 (150040964231984) false).map Grid.toRows)
private def box23069_8_gram30_left : Option (Grid 12) := box23069_8_gram30_leftRows.map Grid.ofRows
private theorem box23069_8_gram30_left_eq : splitChild? row23069Orientation.signs box23069_8_gram30_run0 0 0 8 9 (150040964231984) false = box23069_8_gram30_left := by decide +kernel

private def box23069_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram30_run0 0 0 8 9 (150040964231984) true).map Grid.toRows)
private def box23069_8_gram30_right : Option (Grid 12) := box23069_8_gram30_rightRows.map Grid.ofRows
private theorem box23069_8_gram30_right_eq : splitChild? row23069Orientation.signs box23069_8_gram30_run0 0 0 8 9 (150040964231984) true = box23069_8_gram30_right := by decide +kernel

private def box23069_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram30_left.bind (run row23069Orientation.signs 13 0xa385a5b3a385a5b3a385a597956265b2b253a598b398b9a8a398))).map Grid.toRows)
private def box23069_8_gram31_run0 : Option (Grid 12) := box23069_8_gram31_run0Rows.map Grid.ofRows
private theorem box23069_8_gram31_run0_eq : (box23069_8_gram30_left.bind (run row23069Orientation.signs 13 0xa385a5b3a385a5b3a385a597956265b2b253a598b398b9a8a398)) = box23069_8_gram31_run0 := by decide +kernel

private theorem box23069_8_gram31_run : box23069_8_gram30_left.bind (run row23069Orientation.signs 13 0xa385a5b3a385a5b3a385a597956265b2b253a598b398b9a8a398) = box23069_8_gram31_run0 :=
  box23069_8_gram31_run0_eq

private def box23069_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram31_run0 0 0 8 9 (132896088407545) false).map Grid.toRows)
private def box23069_8_gram31_left : Option (Grid 12) := box23069_8_gram31_leftRows.map Grid.ofRows
private theorem box23069_8_gram31_left_eq : splitChild? row23069Orientation.signs box23069_8_gram31_run0 0 0 8 9 (132896088407545) false = box23069_8_gram31_left := by decide +kernel

private def box23069_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_8_gram31_run0 0 0 8 9 (132896088407545) true).map Grid.toRows)
private def box23069_8_gram31_right : Option (Grid 12) := box23069_8_gram31_rightRows.map Grid.ofRows
private theorem box23069_8_gram31_right_eq : splitChild? row23069Orientation.signs box23069_8_gram31_run0 0 0 8 9 (132896088407545) true = box23069_8_gram31_right := by decide +kernel

private def box23069_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram31_left.bind (run row23069Orientation.signs 32 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7a59742978296a385a5b3a2b3958385ba82b995a792a7a59792b695a6a385a5b3a2b3b25365b29562b39892b6a385a5b3b253428187a974a9a9b8b9a8b3988296))).map Grid.toRows)
private def box23069_8_gram32_run0 : Option (Grid 12) := box23069_8_gram32_run0Rows.map Grid.ofRows
private theorem box23069_8_gram32_run0_eq : (box23069_8_gram31_left.bind (run row23069Orientation.signs 32 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7a59742978296a385a5b3a2b3958385ba82b995a792a7a59792b695a6a385a5b3a2b3b25365b29562b39892b6a385a5b3b253428187a974a9a9b8b9a8b3988296)) = box23069_8_gram32_run0 := by decide +kernel

private def box23069_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram32_run0.bind (run row23069Orientation.signs 32 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7))).map Grid.toRows)
private def box23069_8_gram32_run32 : Option (Grid 12) := box23069_8_gram32_run32Rows.map Grid.ofRows
private theorem box23069_8_gram32_run32_eq : (box23069_8_gram32_run0.bind (run row23069Orientation.signs 32 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7)) = box23069_8_gram32_run32 := by decide +kernel

private def box23069_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram32_run32.bind (run row23069Orientation.signs 18 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597))).map Grid.toRows)
private def box23069_8_gram32_run64 : Option (Grid 12) := box23069_8_gram32_run64Rows.map Grid.ofRows
private theorem box23069_8_gram32_run64_eq : (box23069_8_gram32_run32.bind (run row23069Orientation.signs 18 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597)) = box23069_8_gram32_run64 := by decide +kernel

private theorem box23069_8_gram32_run : box23069_8_gram31_left.bind (run row23069Orientation.signs 82 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7a59742978296a385a5b3a2b3958385ba82b995a792a7a59792b695a6a385a5b3a2b3b25365b29562b39892b6a385a5b3b253428187a974a9a9b8b9a8b3988296) = box23069_8_gram32_run64 :=
  run_from_eq row23069Orientation.signs 32 50 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7a59742978296a385a5b3a2b3958385ba82b995a792a7a59792b695a6a385a5b3a2b3b25365b29562b39892b6a385a5b3b253428187a974a9a9b8b9a8b3988296 box23069_8_gram32_run0_eq (run_from_eq row23069Orientation.signs 32 18 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7 box23069_8_gram32_run32_eq (box23069_8_gram32_run64_eq))

def box23069_8_gram32 : Tree 12 := .close 82 0x548384a25462843282413241423143212130321085ba84ba53ba85a943a9a59842a7a597a297b487b4a587954395a985a3852184a5b3a2b395839283b25382535462548142812130321085ba85a995a7a5974297a3852184a5b39583825385ba95a792a7a59742978296a385a5b3a2b3958385ba82b995a792a7a59792b695a6a385a5b3a2b3b25365b29562b39892b6a385a5b3b253428187a974a9a9b8b9a8b3988296
private theorem box23069_8_gram32_checked : box23069_8_gram32.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box23069_8_gram32_run (by decide +kernel)

private def box23069_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram31_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_8_gram33_run0 : Option (Grid 12) := box23069_8_gram33_run0Rows.map Grid.ofRows
private theorem box23069_8_gram33_run0_eq : (box23069_8_gram31_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_8_gram33_run0 := by decide +kernel

private theorem box23069_8_gram33_run : box23069_8_gram31_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_8_gram33_run0 :=
  box23069_8_gram33_run0_eq

def box23069_8_gram33 : Tree 12 := .close 1 0xa098
private theorem box23069_8_gram33_checked : box23069_8_gram33.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram33_run (by decide +kernel)

def box23069_8_gram31 : Tree 12 := .split 13 0xa385a5b3a385a5b3a385a597956265b2b253a598b398b9a8a398 8 9 (132896088407545) box23069_8_gram32 box23069_8_gram33
private theorem box23069_8_gram31_checked : box23069_8_gram31.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box23069_8_gram31_run box23069_8_gram31_left_eq box23069_8_gram31_right_eq box23069_8_gram32_checked box23069_8_gram33_checked

private def box23069_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_8_gram30_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_8_gram34_run0 : Option (Grid 12) := box23069_8_gram34_run0Rows.map Grid.ofRows
private theorem box23069_8_gram34_run0_eq : (box23069_8_gram30_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_8_gram34_run0 := by decide +kernel

private theorem box23069_8_gram34_run : box23069_8_gram30_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_8_gram34_run0 :=
  box23069_8_gram34_run0_eq

def box23069_8_gram34 : Tree 12 := .close 1 0xa098
private theorem box23069_8_gram34_checked : box23069_8_gram34.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box23069_8_gram34_run (by decide +kernel)

def box23069_8_gram30 : Tree 12 := .split 8 0x958398ba86a9a9b8b9a892a792a698a4 8 9 (150040964231984) box23069_8_gram31 box23069_8_gram34
private theorem box23069_8_gram30_checked : box23069_8_gram30.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram30_run box23069_8_gram30_left_eq box23069_8_gram30_right_eq box23069_8_gram31_checked box23069_8_gram34_checked

def box23069_8_gram22 : Tree 12 := .split 17 0x21303210215321303210215321303210215321303210215321303210215321303210 9 10 (75402259697823) box23069_8_gram23 box23069_8_gram30
private theorem box23069_8_gram22_checked : box23069_8_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_8_gram22_run box23069_8_gram22_left_eq box23069_8_gram22_right_eq box23069_8_gram23_checked box23069_8_gram30_checked

def box23069_8_gram0 : Tree 12 := .split 17 0x2153213032102153213032102153a9602130321095b742a6a064b273a2738273a073 8 9 (115751212583107) box23069_8_gram1 box23069_8_gram22
private theorem box23069_8_gram0_checked : box23069_8_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_8_start = true :=
  Tree.checkToFrom_split_eq box23069_8_gram0_run box23069_8_gram0_left_eq box23069_8_gram0_right_eq box23069_8_gram1_checked box23069_8_gram22_checked

def box23069_8 : CoherenceTree 12 := .box box23069_8_gram0

theorem box23069_8_checked : box23069_8.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23069_8_gram0)
    box23069_8_start_eq box23069_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
