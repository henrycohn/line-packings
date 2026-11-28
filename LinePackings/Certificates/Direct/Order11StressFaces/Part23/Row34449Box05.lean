module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
private def box34449_5_start : Option (Grid 11) := box34449_5_startRows.map Grid.ofRows
private theorem box34449_5_start_eq : (some (angleStart row34449Pattern row34449Cuts (196367059260328, 196796924326324))) = box34449_5_start := by decide +kernel

private def box34449_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_start.bind (run row34449Orientation.signs 7 0x7032321021303210213060413270))).map Grid.toRows)
private def box34449_5_gram0_run0 : Option (Grid 11) := box34449_5_gram0_run0Rows.map Grid.ofRows
private theorem box34449_5_gram0_run0_eq : (box34449_5_start.bind (run row34449Orientation.signs 7 0x7032321021303210213060413270)) = box34449_5_gram0_run0 := by decide +kernel

private theorem box34449_5_gram0_run : box34449_5_start.bind (run row34449Orientation.signs 7 0x7032321021303210213060413270) = box34449_5_gram0_run0 :=
  box34449_5_gram0_run0_eq

private def box34449_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram0_run0 0 0 1 9 (94653691289030) false).map Grid.toRows)
private def box34449_5_gram0_left : Option (Grid 11) := box34449_5_gram0_leftRows.map Grid.ofRows
private theorem box34449_5_gram0_left_eq : splitChild? row34449Orientation.signs box34449_5_gram0_run0 0 0 1 9 (94653691289030) false = box34449_5_gram0_left := by decide +kernel

private def box34449_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram0_run0 0 0 1 9 (94653691289030) true).map Grid.toRows)
private def box34449_5_gram0_right : Option (Grid 11) := box34449_5_gram0_rightRows.map Grid.ofRows
private theorem box34449_5_gram0_right_eq : splitChild? row34449Orientation.signs box34449_5_gram0_run0 0 0 1 9 (94653691289030) true = box34449_5_gram0_right := by decide +kernel

private theorem box34449_5_gram1_run : box34449_5_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_5_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_5_gram0_left

private def box34449_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram0_left 0 0 3 9 (-94653691289030) false).map Grid.toRows)
private def box34449_5_gram1_left : Option (Grid 11) := box34449_5_gram1_leftRows.map Grid.ofRows
private theorem box34449_5_gram1_left_eq : splitChild? row34449Orientation.signs box34449_5_gram0_left 0 0 3 9 (-94653691289030) false = box34449_5_gram1_left := by decide +kernel

private def box34449_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram0_left 0 0 3 9 (-94653691289030) true).map Grid.toRows)
private def box34449_5_gram1_right : Option (Grid 11) := box34449_5_gram1_rightRows.map Grid.ofRows
private theorem box34449_5_gram1_right_eq : splitChild? row34449Orientation.signs box34449_5_gram0_left 0 0 3 9 (-94653691289030) true = box34449_5_gram1_right := by decide +kernel

private def box34449_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_5_gram2_run0 : Option (Grid 11) := box34449_5_gram2_run0Rows.map Grid.ofRows
private theorem box34449_5_gram2_run0_eq : (box34449_5_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_5_gram2_run0 := by decide +kernel

private theorem box34449_5_gram2_run : box34449_5_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_5_gram2_run0 :=
  box34449_5_gram2_run0_eq

private def box34449_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram2_run0 0 0 1 9 (43582074770383) false).map Grid.toRows)
private def box34449_5_gram2_left : Option (Grid 11) := box34449_5_gram2_leftRows.map Grid.ofRows
private theorem box34449_5_gram2_left_eq : splitChild? row34449Orientation.signs box34449_5_gram2_run0 0 0 1 9 (43582074770383) false = box34449_5_gram2_left := by decide +kernel

private def box34449_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram2_run0 0 0 1 9 (43582074770383) true).map Grid.toRows)
private def box34449_5_gram2_right : Option (Grid 11) := box34449_5_gram2_rightRows.map Grid.ofRows
private theorem box34449_5_gram2_right_eq : splitChild? row34449Orientation.signs box34449_5_gram2_run0 0 0 1 9 (43582074770383) true = box34449_5_gram2_right := by decide +kernel

private theorem box34449_5_gram3_run : box34449_5_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_5_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_5_gram2_left

private def box34449_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram2_left 0 0 3 9 (-145725307807677) false).map Grid.toRows)
private def box34449_5_gram3_left : Option (Grid 11) := box34449_5_gram3_leftRows.map Grid.ofRows
private theorem box34449_5_gram3_left_eq : splitChild? row34449Orientation.signs box34449_5_gram2_left 0 0 3 9 (-145725307807677) false = box34449_5_gram3_left := by decide +kernel

private def box34449_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram2_left 0 0 3 9 (-145725307807677) true).map Grid.toRows)
private def box34449_5_gram3_right : Option (Grid 11) := box34449_5_gram3_rightRows.map Grid.ofRows
private theorem box34449_5_gram3_right_eq : splitChild? row34449Orientation.signs box34449_5_gram2_left 0 0 3 9 (-145725307807677) true = box34449_5_gram3_right := by decide +kernel

private def box34449_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram3_left.bind (run row34449Orientation.signs 8 0x806484738073864363726072703287918491768132707398879394737143704373988793))).map Grid.toRows)
private def box34449_5_gram4_run0 : Option (Grid 11) := box34449_5_gram4_run0Rows.map Grid.ofRows
private theorem box34449_5_gram4_run0_eq : (box34449_5_gram3_left.bind (run row34449Orientation.signs 8 0x806484738073864363726072703287918491768132707398879394737143704373988793)) = box34449_5_gram4_run0 := by decide +kernel

private def box34449_5_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram4_run0.bind (run row34449Orientation.signs 8 0x8064847380738643637260727032879184917681))).map Grid.toRows)
private def box34449_5_gram4_run8 : Option (Grid 11) := box34449_5_gram4_run8Rows.map Grid.ofRows
private theorem box34449_5_gram4_run8_eq : (box34449_5_gram4_run0.bind (run row34449Orientation.signs 8 0x8064847380738643637260727032879184917681)) = box34449_5_gram4_run8 := by decide +kernel

private def box34449_5_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram4_run8.bind (run row34449Orientation.signs 2 0x80648473))).map Grid.toRows)
private def box34449_5_gram4_run16 : Option (Grid 11) := box34449_5_gram4_run16Rows.map Grid.ofRows
private theorem box34449_5_gram4_run16_eq : (box34449_5_gram4_run8.bind (run row34449Orientation.signs 2 0x80648473)) = box34449_5_gram4_run16 := by decide +kernel

private theorem box34449_5_gram4_run : box34449_5_gram3_left.bind (run row34449Orientation.signs 18 0x806484738073864363726072703287918491768132707398879394737143704373988793) = box34449_5_gram4_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x806484738073864363726072703287918491768132707398879394737143704373988793 box34449_5_gram4_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x8064847380738643637260727032879184917681 box34449_5_gram4_run8_eq (box34449_5_gram4_run16_eq))

def box34449_5_gram4 : Tree 11 := .close 18 0x806484738073864363726072703287918491768132707398879394737143704373988793
private theorem box34449_5_gram4_checked : box34449_5_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram4_run (by decide +kernel)

private def box34449_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram3_right.bind (run row34449Orientation.signs 4 0x7194879390439431))).map Grid.toRows)
private def box34449_5_gram5_run0 : Option (Grid 11) := box34449_5_gram5_run0Rows.map Grid.ofRows
private theorem box34449_5_gram5_run0_eq : (box34449_5_gram3_right.bind (run row34449Orientation.signs 4 0x7194879390439431)) = box34449_5_gram5_run0 := by decide +kernel

private theorem box34449_5_gram5_run : box34449_5_gram3_right.bind (run row34449Orientation.signs 4 0x7194879390439431) = box34449_5_gram5_run0 :=
  box34449_5_gram5_run0_eq

private def box34449_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram5_run0 0 0 1 9 (18046266511059) false).map Grid.toRows)
private def box34449_5_gram5_left : Option (Grid 11) := box34449_5_gram5_leftRows.map Grid.ofRows
private theorem box34449_5_gram5_left_eq : splitChild? row34449Orientation.signs box34449_5_gram5_run0 0 0 1 9 (18046266511059) false = box34449_5_gram5_left := by decide +kernel

private def box34449_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram5_run0 0 0 1 9 (18046266511059) true).map Grid.toRows)
private def box34449_5_gram5_right : Option (Grid 11) := box34449_5_gram5_rightRows.map Grid.ofRows
private theorem box34449_5_gram5_right_eq : splitChild? row34449Orientation.signs box34449_5_gram5_run0 0 0 1 9 (18046266511059) true = box34449_5_gram5_right := by decide +kernel

private def box34449_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram5_left.bind (run row34449Orientation.signs 8 0x7064607270627691703171949681965196419431))).map Grid.toRows)
private def box34449_5_gram6_run0 : Option (Grid 11) := box34449_5_gram6_run0Rows.map Grid.ofRows
private theorem box34449_5_gram6_run0_eq : (box34449_5_gram5_left.bind (run row34449Orientation.signs 8 0x7064607270627691703171949681965196419431)) = box34449_5_gram6_run0 := by decide +kernel

private def box34449_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram6_run0.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_5_gram6_run8 : Option (Grid 11) := box34449_5_gram6_run8Rows.map Grid.ofRows
private theorem box34449_5_gram6_run8_eq : (box34449_5_gram6_run0.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_5_gram6_run8 := by decide +kernel

private theorem box34449_5_gram6_run : box34449_5_gram5_left.bind (run row34449Orientation.signs 10 0x7064607270627691703171949681965196419431) = box34449_5_gram6_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x7064607270627691703171949681965196419431 box34449_5_gram6_run0_eq (box34449_5_gram6_run8_eq)

def box34449_5_gram6 : Tree 11 := .close 10 0x7064607270627691703171949681965196419431
private theorem box34449_5_gram6_checked : box34449_5_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram6_run (by decide +kernel)

private def box34449_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram5_right.bind (run row34449Orientation.signs 8 0x7064607270627691714060747064607270627691968196747064607286917681967487917681964071947093879194319031))).map Grid.toRows)
private def box34449_5_gram7_run0 : Option (Grid 11) := box34449_5_gram7_run0Rows.map Grid.ofRows
private theorem box34449_5_gram7_run0_eq : (box34449_5_gram5_right.bind (run row34449Orientation.signs 8 0x7064607270627691714060747064607270627691968196747064607286917681967487917681964071947093879194319031)) = box34449_5_gram7_run0 := by decide +kernel

private def box34449_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram7_run0.bind (run row34449Orientation.signs 8 0x70646072706276917140607470646072706276919681967470646072869176819674))).map Grid.toRows)
private def box34449_5_gram7_run8 : Option (Grid 11) := box34449_5_gram7_run8Rows.map Grid.ofRows
private theorem box34449_5_gram7_run8_eq : (box34449_5_gram7_run0.bind (run row34449Orientation.signs 8 0x70646072706276917140607470646072706276919681967470646072869176819674)) = box34449_5_gram7_run8 := by decide +kernel

private def box34449_5_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram7_run8.bind (run row34449Orientation.signs 8 0x706460727062769171406074706460727062))).map Grid.toRows)
private def box34449_5_gram7_run16 : Option (Grid 11) := box34449_5_gram7_run16Rows.map Grid.ofRows
private theorem box34449_5_gram7_run16_eq : (box34449_5_gram7_run8.bind (run row34449Orientation.signs 8 0x706460727062769171406074706460727062)) = box34449_5_gram7_run16 := by decide +kernel

private def box34449_5_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram7_run16.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_5_gram7_run24 : Option (Grid 11) := box34449_5_gram7_run24Rows.map Grid.ofRows
private theorem box34449_5_gram7_run24_eq : (box34449_5_gram7_run16.bind (run row34449Orientation.signs 1 0x7064)) = box34449_5_gram7_run24 := by decide +kernel

private theorem box34449_5_gram7_run : box34449_5_gram5_right.bind (run row34449Orientation.signs 25 0x7064607270627691714060747064607270627691968196747064607286917681967487917681964071947093879194319031) = box34449_5_gram7_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x7064607270627691714060747064607270627691968196747064607286917681967487917681964071947093879194319031 box34449_5_gram7_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x70646072706276917140607470646072706276919681967470646072869176819674 box34449_5_gram7_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x706460727062769171406074706460727062 box34449_5_gram7_run16_eq (box34449_5_gram7_run24_eq)))

def box34449_5_gram7 : Tree 11 := .close 25 0x7064607270627691714060747064607270627691968196747064607286917681967487917681964071947093879194319031
private theorem box34449_5_gram7_checked : box34449_5_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram7_run (by decide +kernel)

def box34449_5_gram5 : Tree 11 := .split 4 0x7194879390439431 1 9 (18046266511059) box34449_5_gram6 box34449_5_gram7
private theorem box34449_5_gram5_checked : box34449_5_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram5_run box34449_5_gram5_left_eq box34449_5_gram5_right_eq box34449_5_gram6_checked box34449_5_gram7_checked

def box34449_5_gram3 : Tree 11 := .split 0 0x0 3 9 (-145725307807677) box34449_5_gram4 box34449_5_gram5
private theorem box34449_5_gram3_checked : box34449_5_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram3_run box34449_5_gram3_left_eq box34449_5_gram3_right_eq box34449_5_gram4_checked box34449_5_gram5_checked

private def box34449_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_5_gram8_run0 : Option (Grid 11) := box34449_5_gram8_run0Rows.map Grid.ofRows
private theorem box34449_5_gram8_run0_eq : (box34449_5_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_5_gram8_run0 := by decide +kernel

private theorem box34449_5_gram8_run : box34449_5_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_5_gram8_run0 :=
  box34449_5_gram8_run0_eq

private def box34449_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram8_run0 0 0 3 9 (-138815494621903) false).map Grid.toRows)
private def box34449_5_gram8_left : Option (Grid 11) := box34449_5_gram8_leftRows.map Grid.ofRows
private theorem box34449_5_gram8_left_eq : splitChild? row34449Orientation.signs box34449_5_gram8_run0 0 0 3 9 (-138815494621903) false = box34449_5_gram8_left := by decide +kernel

private def box34449_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram8_run0 0 0 3 9 (-138815494621903) true).map Grid.toRows)
private def box34449_5_gram8_right : Option (Grid 11) := box34449_5_gram8_rightRows.map Grid.ofRows
private theorem box34449_5_gram8_right_eq : splitChild? row34449Orientation.signs box34449_5_gram8_run0 0 0 3 9 (-138815494621903) true = box34449_5_gram8_right := by decide +kernel

private def box34449_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram8_left.bind (run row34449Orientation.signs 8 0x52a652a3a2735273a753654363727591549176813270a398938787939473714370437398a79587937593a953))).map Grid.toRows)
private def box34449_5_gram9_run0 : Option (Grid 11) := box34449_5_gram9_run0Rows.map Grid.ofRows
private theorem box34449_5_gram9_run0_eq : (box34449_5_gram8_left.bind (run row34449Orientation.signs 8 0x52a652a3a2735273a753654363727591549176813270a398938787939473714370437398a79587937593a953)) = box34449_5_gram9_run0 := by decide +kernel

private def box34449_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram9_run0.bind (run row34449Orientation.signs 8 0x52a652a3a2735273a753654363727591549176813270a39893878793))).map Grid.toRows)
private def box34449_5_gram9_run8 : Option (Grid 11) := box34449_5_gram9_run8Rows.map Grid.ofRows
private theorem box34449_5_gram9_run8_eq : (box34449_5_gram9_run0.bind (run row34449Orientation.signs 8 0x52a652a3a2735273a753654363727591549176813270a39893878793)) = box34449_5_gram9_run8 := by decide +kernel

private def box34449_5_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram9_run8.bind (run row34449Orientation.signs 6 0x52a652a3a2735273a7536543))).map Grid.toRows)
private def box34449_5_gram9_run16 : Option (Grid 11) := box34449_5_gram9_run16Rows.map Grid.ofRows
private theorem box34449_5_gram9_run16_eq : (box34449_5_gram9_run8.bind (run row34449Orientation.signs 6 0x52a652a3a2735273a7536543)) = box34449_5_gram9_run16 := by decide +kernel

private theorem box34449_5_gram9_run : box34449_5_gram8_left.bind (run row34449Orientation.signs 22 0x52a652a3a2735273a753654363727591549176813270a398938787939473714370437398a79587937593a953) = box34449_5_gram9_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x52a652a3a2735273a753654363727591549176813270a398938787939473714370437398a79587937593a953 box34449_5_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x52a652a3a2735273a753654363727591549176813270a39893878793 box34449_5_gram9_run8_eq (box34449_5_gram9_run16_eq))

def box34449_5_gram9 : Tree 11 := .close 22 0x52a652a3a2735273a753654363727591549176813270a398938787939473714370437398a79587937593a953
private theorem box34449_5_gram9_checked : box34449_5_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram9_run (by decide +kernel)

private def box34449_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram8_right.bind (run row34449Orientation.signs 4 0x8573a95376818793))).map Grid.toRows)
private def box34449_5_gram10_run0 : Option (Grid 11) := box34449_5_gram10_run0Rows.map Grid.ofRows
private theorem box34449_5_gram10_run0_eq : (box34449_5_gram8_right.bind (run row34449Orientation.signs 4 0x8573a95376818793)) = box34449_5_gram10_run0 := by decide +kernel

private theorem box34449_5_gram10_run : box34449_5_gram8_right.bind (run row34449Orientation.signs 4 0x8573a95376818793) = box34449_5_gram10_run0 :=
  box34449_5_gram10_run0_eq

private def box34449_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram10_run0 0 0 1 9 (69117883029706) false).map Grid.toRows)
private def box34449_5_gram10_left : Option (Grid 11) := box34449_5_gram10_leftRows.map Grid.ofRows
private theorem box34449_5_gram10_left_eq : splitChild? row34449Orientation.signs box34449_5_gram10_run0 0 0 1 9 (69117883029706) false = box34449_5_gram10_left := by decide +kernel

private def box34449_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram10_run0 0 0 1 9 (69117883029706) true).map Grid.toRows)
private def box34449_5_gram10_right : Option (Grid 11) := box34449_5_gram10_rightRows.map Grid.ofRows
private theorem box34449_5_gram10_right_eq : splitChild? row34449Orientation.signs box34449_5_gram10_run0 0 0 1 9 (69117883029706) true = box34449_5_gram10_right := by decide +kernel

private def box34449_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram10_left.bind (run row34449Orientation.signs 8 0x968196a8869196a5a9859674859190419431))).map Grid.toRows)
private def box34449_5_gram11_run0 : Option (Grid 11) := box34449_5_gram11_run0Rows.map Grid.ofRows
private theorem box34449_5_gram11_run0_eq : (box34449_5_gram10_left.bind (run row34449Orientation.signs 8 0x968196a8869196a5a9859674859190419431)) = box34449_5_gram11_run0 := by decide +kernel

private def box34449_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram11_run0.bind (run row34449Orientation.signs 1 0x9681))).map Grid.toRows)
private def box34449_5_gram11_run8 : Option (Grid 11) := box34449_5_gram11_run8Rows.map Grid.ofRows
private theorem box34449_5_gram11_run8_eq : (box34449_5_gram11_run0.bind (run row34449Orientation.signs 1 0x9681)) = box34449_5_gram11_run8 := by decide +kernel

private theorem box34449_5_gram11_run : box34449_5_gram10_left.bind (run row34449Orientation.signs 9 0x968196a8869196a5a9859674859190419431) = box34449_5_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x968196a8869196a5a9859674859190419431 box34449_5_gram11_run0_eq (box34449_5_gram11_run8_eq)

private def box34449_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram11_run8 0 0 3 9 (-116734592955467) false).map Grid.toRows)
private def box34449_5_gram11_left : Option (Grid 11) := box34449_5_gram11_leftRows.map Grid.ofRows
private theorem box34449_5_gram11_left_eq : splitChild? row34449Orientation.signs box34449_5_gram11_run8 0 0 3 9 (-116734592955467) false = box34449_5_gram11_left := by decide +kernel

private def box34449_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram11_run8 0 0 3 9 (-116734592955467) true).map Grid.toRows)
private def box34449_5_gram11_right : Option (Grid 11) := box34449_5_gram11_rightRows.map Grid.ofRows
private theorem box34449_5_gram11_right_eq : splitChild? row34449Orientation.signs box34449_5_gram11_run8 0 0 3 9 (-116734592955467) true = box34449_5_gram11_right := by decide +kernel

private def box34449_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram11_left.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a8967480937093907360727062869160817640967480937093907360727062768187937093608173987194809394319031))).map Grid.toRows)
private def box34449_5_gram12_run0 : Option (Grid 11) := box34449_5_gram12_run0Rows.map Grid.ofRows
private theorem box34449_5_gram12_run0_eq : (box34449_5_gram11_left.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a8967480937093907360727062869160817640967480937093907360727062768187937093608173987194809394319031)) = box34449_5_gram12_run0 := by decide +kernel

private def box34449_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram12_run0.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a89674809370939073607270628691608176409674809370939073607270627681))).map Grid.toRows)
private def box34449_5_gram12_run8 : Option (Grid 11) := box34449_5_gram12_run8Rows.map Grid.ofRows
private theorem box34449_5_gram12_run8_eq : (box34449_5_gram12_run0.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a89674809370939073607270628691608176409674809370939073607270627681)) = box34449_5_gram12_run8 := by decide +kernel

private def box34449_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram12_run8.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a896748093709390736072706286916081))).map Grid.toRows)
private def box34449_5_gram12_run16 : Option (Grid 11) := box34449_5_gram12_run16Rows.map Grid.ofRows
private theorem box34449_5_gram12_run16_eq : (box34449_5_gram12_run8.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a896748093709390736072706286916081)) = box34449_5_gram12_run16 := by decide +kernel

private def box34449_5_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram12_run16.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a8))).map Grid.toRows)
private def box34449_5_gram12_run24 : Option (Grid 11) := box34449_5_gram12_run24Rows.map Grid.ofRows
private theorem box34449_5_gram12_run24_eq : (box34449_5_gram12_run16.bind (run row34449Orientation.signs 8 0x708686a5807360727062659160819640764065a8)) = box34449_5_gram12_run24 := by decide +kernel

private def box34449_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram12_run24.bind (run row34449Orientation.signs 2 0x708686a5))).map Grid.toRows)
private def box34449_5_gram12_run32 : Option (Grid 11) := box34449_5_gram12_run32Rows.map Grid.ofRows
private theorem box34449_5_gram12_run32_eq : (box34449_5_gram12_run24.bind (run row34449Orientation.signs 2 0x708686a5)) = box34449_5_gram12_run32 := by decide +kernel

private theorem box34449_5_gram12_run : box34449_5_gram11_left.bind (run row34449Orientation.signs 34 0x708686a5807360727062659160819640764065a8967480937093907360727062869160817640967480937093907360727062768187937093608173987194809394319031) = box34449_5_gram12_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x708686a5807360727062659160819640764065a8967480937093907360727062869160817640967480937093907360727062768187937093608173987194809394319031 box34449_5_gram12_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x708686a5807360727062659160819640764065a89674809370939073607270628691608176409674809370939073607270627681 box34449_5_gram12_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x708686a5807360727062659160819640764065a896748093709390736072706286916081 box34449_5_gram12_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x708686a5807360727062659160819640764065a8 box34449_5_gram12_run24_eq (box34449_5_gram12_run32_eq))))

def box34449_5_gram12 : Tree 11 := .close 34 0x708686a5807360727062659160819640764065a8967480937093907360727062869160817640967480937093907360727062768187937093608173987194809394319031
private theorem box34449_5_gram12_checked : box34449_5_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram12_run (by decide +kernel)

private def box34449_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram11_right.bind (run row34449Orientation.signs 8 0x706460727062769171949674709394319031))).map Grid.toRows)
private def box34449_5_gram13_run0 : Option (Grid 11) := box34449_5_gram13_run0Rows.map Grid.ofRows
private theorem box34449_5_gram13_run0_eq : (box34449_5_gram11_right.bind (run row34449Orientation.signs 8 0x706460727062769171949674709394319031)) = box34449_5_gram13_run0 := by decide +kernel

private def box34449_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram13_run0.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_5_gram13_run8 : Option (Grid 11) := box34449_5_gram13_run8Rows.map Grid.ofRows
private theorem box34449_5_gram13_run8_eq : (box34449_5_gram13_run0.bind (run row34449Orientation.signs 1 0x7064)) = box34449_5_gram13_run8 := by decide +kernel

private theorem box34449_5_gram13_run : box34449_5_gram11_right.bind (run row34449Orientation.signs 9 0x706460727062769171949674709394319031) = box34449_5_gram13_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x706460727062769171949674709394319031 box34449_5_gram13_run0_eq (box34449_5_gram13_run8_eq)

def box34449_5_gram13 : Tree 11 := .close 9 0x706460727062769171949674709394319031
private theorem box34449_5_gram13_checked : box34449_5_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram13_run (by decide +kernel)

def box34449_5_gram11 : Tree 11 := .split 9 0x968196a8869196a5a9859674859190419431 3 9 (-116734592955467) box34449_5_gram12 box34449_5_gram13
private theorem box34449_5_gram11_checked : box34449_5_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram11_run box34449_5_gram11_left_eq box34449_5_gram11_right_eq box34449_5_gram12_checked box34449_5_gram13_checked

private def box34449_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram10_right.bind (run row34449Orientation.signs 6 0x8195a9858591549190419431))).map Grid.toRows)
private def box34449_5_gram14_run0 : Option (Grid 11) := box34449_5_gram14_run0Rows.map Grid.ofRows
private theorem box34449_5_gram14_run0_eq : (box34449_5_gram10_right.bind (run row34449Orientation.signs 6 0x8195a9858591549190419431)) = box34449_5_gram14_run0 := by decide +kernel

private theorem box34449_5_gram14_run : box34449_5_gram10_right.bind (run row34449Orientation.signs 6 0x8195a9858591549190419431) = box34449_5_gram14_run0 :=
  box34449_5_gram14_run0_eq

private def box34449_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram14_run0 0 0 3 9 (-116734592955467) false).map Grid.toRows)
private def box34449_5_gram14_left : Option (Grid 11) := box34449_5_gram14_leftRows.map Grid.ofRows
private theorem box34449_5_gram14_left_eq : splitChild? row34449Orientation.signs box34449_5_gram14_run0 0 0 3 9 (-116734592955467) false = box34449_5_gram14_left := by decide +kernel

private def box34449_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram14_run0 0 0 3 9 (-116734592955467) true).map Grid.toRows)
private def box34449_5_gram14_right : Option (Grid 11) := box34449_5_gram14_rightRows.map Grid.ofRows
private theorem box34449_5_gram14_right_eq : splitChild? row34449Orientation.signs box34449_5_gram14_run0 0 0 3 9 (-116734592955467) true = box34449_5_gram14_right := by decide +kernel

private def box34449_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram14_left.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798a3987398a09887938093a95390419431))).map Grid.toRows)
private def box34449_5_gram15_run0 : Option (Grid 11) := box34449_5_gram15_run0Rows.map Grid.ofRows
private theorem box34449_5_gram15_run0_eq : (box34449_5_gram14_left.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798a3987398a09887938093a95390419431)) = box34449_5_gram15_run0 := by decide +kernel

private def box34449_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram15_run0.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798))).map Grid.toRows)
private def box34449_5_gram15_run8 : Option (Grid 11) := box34449_5_gram15_run8Rows.map Grid.ofRows
private theorem box34449_5_gram15_run8_eq : (box34449_5_gram15_run0.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798)) = box34449_5_gram15_run8 := by decide +kernel

private def box34449_5_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram15_run8.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a4537062549160818670947084703270764071408073607270627681))).map Grid.toRows)
private def box34449_5_gram15_run16 : Option (Grid 11) := box34449_5_gram15_run16Rows.map Grid.ofRows
private theorem box34449_5_gram15_run16_eq : (box34449_5_gram15_run8.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a4537062549160818670947084703270764071408073607270627681)) = box34449_5_gram15_run16 := by decide +kernel

private def box34449_5_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram15_run16.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470))).map Grid.toRows)
private def box34449_5_gram15_run24 : Option (Grid 11) := box34449_5_gram15_run24Rows.map Grid.ofRows
private theorem box34449_5_gram15_run24_eq : (box34449_5_gram15_run16.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470)) = box34449_5_gram15_run24 := by decide +kernel

private def box34449_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram15_run24.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a7648273))).map Grid.toRows)
private def box34449_5_gram15_run32 : Option (Grid 11) := box34449_5_gram15_run32Rows.map Grid.ofRows
private theorem box34449_5_gram15_run32_eq : (box34449_5_gram15_run24.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a7648273)) = box34449_5_gram15_run32 := by decide +kernel

private def box34449_5_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram15_run32.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a210))).map Grid.toRows)
private def box34449_5_gram15_run40 : Option (Grid 11) := box34449_5_gram15_run40Rows.map Grid.ofRows
private theorem box34449_5_gram15_run40_eq : (box34449_5_gram15_run32.bind (run row34449Orientation.signs 8 0xa753a762a281a2618261216086407640a210)) = box34449_5_gram15_run40 := by decide +kernel

private def box34449_5_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram15_run40.bind (run row34449Orientation.signs 1 0xa753))).map Grid.toRows)
private def box34449_5_gram15_run48 : Option (Grid 11) := box34449_5_gram15_run48Rows.map Grid.ofRows
private theorem box34449_5_gram15_run48_eq : (box34449_5_gram15_run40.bind (run row34449Orientation.signs 1 0xa753)) = box34449_5_gram15_run48 := by decide +kernel

private theorem box34449_5_gram15_run : box34449_5_gram14_left.bind (run row34449Orientation.signs 49 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798a3987398a09887938093a95390419431) = box34449_5_gram15_run48 :=
  run_from_eq row34449Orientation.signs 8 41 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798a3987398a09887938093a95390419431 box34449_5_gram15_run0_eq (run_from_eq row34449Orientation.signs 8 33 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798 box34449_5_gram15_run8_eq (run_from_eq row34449Orientation.signs 8 25 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a4537062549160818670947084703270764071408073607270627681 box34449_5_gram15_run16_eq (run_from_eq row34449Orientation.signs 8 17 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470 box34449_5_gram15_run24_eq (run_from_eq row34449Orientation.signs 8 9 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a7648273 box34449_5_gram15_run32_eq (run_from_eq row34449Orientation.signs 8 1 0xa753a762a281a2618261216086407640a210 box34449_5_gram15_run40_eq (box34449_5_gram15_run48_eq))))))

def box34449_5_gram15 : Tree 11 := .close 49 0xa753a762a281a2618261216086407640a21076a8a387a087a16565746174a76482738073a753a45370625491608186709470847032707640714080736072706276817180879375937043706276816081a798a3987398a09887938093a95390419431
private theorem box34449_5_gram15_checked : box34449_5_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram15_run (by decide +kernel)

private def box34449_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram14_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608186a56591968196a865a8869196a596746574768171958793759380937093a95394319031))).map Grid.toRows)
private def box34449_5_gram16_run0 : Option (Grid 11) := box34449_5_gram16_run0Rows.map Grid.ofRows
private theorem box34449_5_gram16_run0_eq : (box34449_5_gram14_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608186a56591968196a865a8869196a596746574768171958793759380937093a95394319031)) = box34449_5_gram16_run0 := by decide +kernel

private def box34449_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram16_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608186a56591968196a865a8869196a5967465747681))).map Grid.toRows)
private def box34449_5_gram16_run8 : Option (Grid 11) := box34449_5_gram16_run8Rows.map Grid.ofRows
private theorem box34449_5_gram16_run8_eq : (box34449_5_gram16_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608186a56591968196a865a8869196a5967465747681)) = box34449_5_gram16_run8 := by decide +kernel

private def box34449_5_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram16_run8.bind (run row34449Orientation.signs 8 0x70646072706276919681608186a56591))).map Grid.toRows)
private def box34449_5_gram16_run16 : Option (Grid 11) := box34449_5_gram16_run16Rows.map Grid.ofRows
private theorem box34449_5_gram16_run16_eq : (box34449_5_gram16_run8.bind (run row34449Orientation.signs 8 0x70646072706276919681608186a56591)) = box34449_5_gram16_run16 := by decide +kernel

private theorem box34449_5_gram16_run : box34449_5_gram14_right.bind (run row34449Orientation.signs 24 0x70646072706276919681608186a56591968196a865a8869196a596746574768171958793759380937093a95394319031) = box34449_5_gram16_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x70646072706276919681608186a56591968196a865a8869196a596746574768171958793759380937093a95394319031 box34449_5_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x70646072706276919681608186a56591968196a865a8869196a5967465747681 box34449_5_gram16_run8_eq (box34449_5_gram16_run16_eq))

def box34449_5_gram16 : Tree 11 := .close 24 0x70646072706276919681608186a56591968196a865a8869196a596746574768171958793759380937093a95394319031
private theorem box34449_5_gram16_checked : box34449_5_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram16_run (by decide +kernel)

def box34449_5_gram14 : Tree 11 := .split 6 0x8195a9858591549190419431 3 9 (-116734592955467) box34449_5_gram15 box34449_5_gram16
private theorem box34449_5_gram14_checked : box34449_5_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram14_run box34449_5_gram14_left_eq box34449_5_gram14_right_eq box34449_5_gram15_checked box34449_5_gram16_checked

def box34449_5_gram10 : Tree 11 := .split 4 0x8573a95376818793 1 9 (69117883029706) box34449_5_gram11 box34449_5_gram14
private theorem box34449_5_gram10_checked : box34449_5_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram10_run box34449_5_gram10_left_eq box34449_5_gram10_right_eq box34449_5_gram11_checked box34449_5_gram14_checked

def box34449_5_gram8 : Tree 11 := .split 1 0x9341 3 9 (-138815494621903) box34449_5_gram9 box34449_5_gram10
private theorem box34449_5_gram8_checked : box34449_5_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram8_run box34449_5_gram8_left_eq box34449_5_gram8_right_eq box34449_5_gram9_checked box34449_5_gram10_checked

def box34449_5_gram2 : Tree 11 := .split 1 0x9083 1 9 (43582074770383) box34449_5_gram3 box34449_5_gram8
private theorem box34449_5_gram2_checked : box34449_5_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram2_run box34449_5_gram2_left_eq box34449_5_gram2_right_eq box34449_5_gram3_checked box34449_5_gram8_checked

private def box34449_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram1_right.bind (run row34449Orientation.signs 4 0x7195759392739073))).map Grid.toRows)
private def box34449_5_gram17_run0 : Option (Grid 11) := box34449_5_gram17_run0Rows.map Grid.ofRows
private theorem box34449_5_gram17_run0_eq : (box34449_5_gram1_right.bind (run row34449Orientation.signs 4 0x7195759392739073)) = box34449_5_gram17_run0 := by decide +kernel

private theorem box34449_5_gram17_run : box34449_5_gram1_right.bind (run row34449Orientation.signs 4 0x7195759392739073) = box34449_5_gram17_run0 :=
  box34449_5_gram17_run0_eq

private def box34449_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram17_run0 0 0 1 9 (43582074770383) false).map Grid.toRows)
private def box34449_5_gram17_left : Option (Grid 11) := box34449_5_gram17_leftRows.map Grid.ofRows
private theorem box34449_5_gram17_left_eq : splitChild? row34449Orientation.signs box34449_5_gram17_run0 0 0 1 9 (43582074770383) false = box34449_5_gram17_left := by decide +kernel

private def box34449_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram17_run0 0 0 1 9 (43582074770383) true).map Grid.toRows)
private def box34449_5_gram17_right : Option (Grid 11) := box34449_5_gram17_rightRows.map Grid.ofRows
private theorem box34449_5_gram17_right_eq : splitChild? row34449Orientation.signs box34449_5_gram17_run0 0 0 1 9 (43582074770383) true = box34449_5_gram17_right := by decide +kernel

private def box34449_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram17_left.bind (run row34449Orientation.signs 8 0x3091937190319321213032102196719596747653904365919681938196419431))).map Grid.toRows)
private def box34449_5_gram18_run0 : Option (Grid 11) := box34449_5_gram18_run0Rows.map Grid.ofRows
private theorem box34449_5_gram18_run0_eq : (box34449_5_gram17_left.bind (run row34449Orientation.signs 8 0x3091937190319321213032102196719596747653904365919681938196419431)) = box34449_5_gram18_run0 := by decide +kernel

private def box34449_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram18_run0.bind (run row34449Orientation.signs 8 0x30919371903193212130321021967195))).map Grid.toRows)
private def box34449_5_gram18_run8 : Option (Grid 11) := box34449_5_gram18_run8Rows.map Grid.ofRows
private theorem box34449_5_gram18_run8_eq : (box34449_5_gram18_run0.bind (run row34449Orientation.signs 8 0x30919371903193212130321021967195)) = box34449_5_gram18_run8 := by decide +kernel

private theorem box34449_5_gram18_run : box34449_5_gram17_left.bind (run row34449Orientation.signs 16 0x3091937190319321213032102196719596747653904365919681938196419431) = box34449_5_gram18_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x3091937190319321213032102196719596747653904365919681938196419431 box34449_5_gram18_run0_eq (box34449_5_gram18_run8_eq)

def box34449_5_gram18 : Tree 11 := .close 16 0x3091937190319321213032102196719596747653904365919681938196419431
private theorem box34449_5_gram18_checked : box34449_5_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram18_run (by decide +kernel)

private def box34449_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram17_right.bind (run row34449Orientation.signs 4 0x9051504354919431))).map Grid.toRows)
private def box34449_5_gram19_run0 : Option (Grid 11) := box34449_5_gram19_run0Rows.map Grid.ofRows
private theorem box34449_5_gram19_run0_eq : (box34449_5_gram17_right.bind (run row34449Orientation.signs 4 0x9051504354919431)) = box34449_5_gram19_run0 := by decide +kernel

private theorem box34449_5_gram19_run : box34449_5_gram17_right.bind (run row34449Orientation.signs 4 0x9051504354919431) = box34449_5_gram19_run0 :=
  box34449_5_gram19_run0_eq

private def box34449_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram19_run0 0 0 3 9 (-43582074770383) false).map Grid.toRows)
private def box34449_5_gram19_left : Option (Grid 11) := box34449_5_gram19_leftRows.map Grid.ofRows
private theorem box34449_5_gram19_left_eq : splitChild? row34449Orientation.signs box34449_5_gram19_run0 0 0 3 9 (-43582074770383) false = box34449_5_gram19_left := by decide +kernel

private def box34449_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram19_run0 0 0 3 9 (-43582074770383) true).map Grid.toRows)
private def box34449_5_gram19_right : Option (Grid 11) := box34449_5_gram19_rightRows.map Grid.ofRows
private theorem box34449_5_gram19_right_eq : splitChild? row34449Orientation.signs box34449_5_gram19_run0 0 0 3 9 (-43582074770383) true = box34449_5_gram19_right := by decide +kernel

private def box34449_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram19_left.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683507360436072703286913290964063406310967470649273907360727032768186713290709385738791903187939043))).map Grid.toRows)
private def box34449_5_gram20_run0 : Option (Grid 11) := box34449_5_gram20_run0Rows.map Grid.ofRows
private theorem box34449_5_gram20_run0_eq : (box34449_5_gram19_left.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683507360436072703286913290964063406310967470649273907360727032768186713290709385738791903187939043)) = box34449_5_gram20_run0 := by decide +kernel

private def box34449_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram20_run0.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a8706496835073604360727032869132909640634063109674706492739073607270327681))).map Grid.toRows)
private def box34449_5_gram20_run8 : Option (Grid 11) := box34449_5_gram20_run8Rows.map Grid.ofRows
private theorem box34449_5_gram20_run8_eq : (box34449_5_gram20_run0.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a8706496835073604360727032869132909640634063109674706492739073607270327681)) = box34449_5_gram20_run8 := by decide +kernel

private def box34449_5_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram20_run8.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a87064968350736043607270328691329096406340))).map Grid.toRows)
private def box34449_5_gram20_run16 : Option (Grid 11) := box34449_5_gram20_run16Rows.map Grid.ofRows
private theorem box34449_5_gram20_run16_eq : (box34449_5_gram20_run8.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a87064968350736043607270328691329096406340)) = box34449_5_gram20_run16 := by decide +kernel

private def box34449_5_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram20_run16.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683))).map Grid.toRows)
private def box34449_5_gram20_run24 : Option (Grid 11) := box34449_5_gram20_run24Rows.map Grid.ofRows
private theorem box34449_5_gram20_run24_eq : (box34449_5_gram20_run16.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683)) = box34449_5_gram20_run24 := by decide +kernel

private def box34449_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram20_run24.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a573647064657360728691))).map Grid.toRows)
private def box34449_5_gram20_run32 : Option (Grid 11) := box34449_5_gram20_run32Rows.map Grid.ofRows
private theorem box34449_5_gram20_run32_eq : (box34449_5_gram20_run24.bind (run row34449Orientation.signs 8 0x765175415460764071406140713065a885a686a573647064657360728691)) = box34449_5_gram20_run32 := by decide +kernel

private def box34449_5_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram20_run32.bind (run row34449Orientation.signs 7 0x7651754154607640714061407130))).map Grid.toRows)
private def box34449_5_gram20_run40 : Option (Grid 11) := box34449_5_gram20_run40Rows.map Grid.ofRows
private theorem box34449_5_gram20_run40_eq : (box34449_5_gram20_run32.bind (run row34449Orientation.signs 7 0x7651754154607640714061407130)) = box34449_5_gram20_run40 := by decide +kernel

private theorem box34449_5_gram20_run : box34449_5_gram19_left.bind (run row34449Orientation.signs 47 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683507360436072703286913290964063406310967470649273907360727032768186713290709385738791903187939043) = box34449_5_gram20_run40 :=
  run_from_eq row34449Orientation.signs 8 39 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683507360436072703286913290964063406310967470649273907360727032768186713290709385738791903187939043 box34449_5_gram20_run0_eq (run_from_eq row34449Orientation.signs 8 31 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a8706496835073604360727032869132909640634063109674706492739073607270327681 box34449_5_gram20_run8_eq (run_from_eq row34449Orientation.signs 8 23 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a87064968350736043607270328691329096406340 box34449_5_gram20_run16_eq (run_from_eq row34449Orientation.signs 8 15 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683 box34449_5_gram20_run24_eq (run_from_eq row34449Orientation.signs 8 7 0x765175415460764071406140713065a885a686a573647064657360728691 box34449_5_gram20_run32_eq (box34449_5_gram20_run40_eq)))))

def box34449_5_gram20 : Tree 11 := .close 47 0x765175415460764071406140713065a885a686a5736470646573607286917691968196718671764065a870649683507360436072703286913290964063406310967470649273907360727032768186713290709385738791903187939043
private theorem box34449_5_gram20_checked : box34449_5_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram20_run (by decide +kernel)

private def box34449_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram19_right.bind (run row34449Orientation.signs 5 0x90747093907394319031))).map Grid.toRows)
private def box34449_5_gram21_run0 : Option (Grid 11) := box34449_5_gram21_run0Rows.map Grid.ofRows
private theorem box34449_5_gram21_run0_eq : (box34449_5_gram19_right.bind (run row34449Orientation.signs 5 0x90747093907394319031)) = box34449_5_gram21_run0 := by decide +kernel

private theorem box34449_5_gram21_run : box34449_5_gram19_right.bind (run row34449Orientation.signs 5 0x90747093907394319031) = box34449_5_gram21_run0 :=
  box34449_5_gram21_run0_eq

def box34449_5_gram21 : Tree 11 := .close 5 0x90747093907394319031
private theorem box34449_5_gram21_checked : box34449_5_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram21_run (by decide +kernel)

def box34449_5_gram19 : Tree 11 := .split 4 0x9051504354919431 3 9 (-43582074770383) box34449_5_gram20 box34449_5_gram21
private theorem box34449_5_gram19_checked : box34449_5_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram19_run box34449_5_gram19_left_eq box34449_5_gram19_right_eq box34449_5_gram20_checked box34449_5_gram21_checked

def box34449_5_gram17 : Tree 11 := .split 4 0x7195759392739073 1 9 (43582074770383) box34449_5_gram18 box34449_5_gram19
private theorem box34449_5_gram17_checked : box34449_5_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram17_run box34449_5_gram17_left_eq box34449_5_gram17_right_eq box34449_5_gram18_checked box34449_5_gram19_checked

def box34449_5_gram1 : Tree 11 := .split 0 0x0 3 9 (-94653691289030) box34449_5_gram2 box34449_5_gram17
private theorem box34449_5_gram1_checked : box34449_5_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram1_run box34449_5_gram1_left_eq box34449_5_gram1_right_eq box34449_5_gram2_checked box34449_5_gram17_checked

private theorem box34449_5_gram22_run : box34449_5_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_5_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_5_gram0_right

private def box34449_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram0_right 0 0 3 9 (-80499644079308) false).map Grid.toRows)
private def box34449_5_gram22_left : Option (Grid 11) := box34449_5_gram22_leftRows.map Grid.ofRows
private theorem box34449_5_gram22_left_eq : splitChild? row34449Orientation.signs box34449_5_gram0_right 0 0 3 9 (-80499644079308) false = box34449_5_gram22_left := by decide +kernel

private def box34449_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram0_right 0 0 3 9 (-80499644079308) true).map Grid.toRows)
private def box34449_5_gram22_right : Option (Grid 11) := box34449_5_gram22_rightRows.map Grid.ofRows
private theorem box34449_5_gram22_right_eq : splitChild? row34449Orientation.signs box34449_5_gram0_right 0 0 3 9 (-80499644079308) true = box34449_5_gram22_right := by decide +kernel

private theorem box34449_5_gram23_run : box34449_5_gram22_left.bind (run row34449Orientation.signs 0 0x0) = box34449_5_gram22_left :=
  run_from_zero row34449Orientation.signs 0 box34449_5_gram22_left

private def box34449_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram22_left 0 0 1 9 (139229232855319) false).map Grid.toRows)
private def box34449_5_gram23_left : Option (Grid 11) := box34449_5_gram23_leftRows.map Grid.ofRows
private theorem box34449_5_gram23_left_eq : splitChild? row34449Orientation.signs box34449_5_gram22_left 0 0 1 9 (139229232855319) false = box34449_5_gram23_left := by decide +kernel

private def box34449_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram22_left 0 0 1 9 (139229232855319) true).map Grid.toRows)
private def box34449_5_gram23_right : Option (Grid 11) := box34449_5_gram23_rightRows.map Grid.ofRows
private theorem box34449_5_gram23_right_eq : splitChild? row34449Orientation.signs box34449_5_gram22_left 0 0 1 9 (139229232855319) true = box34449_5_gram23_right := by decide +kernel

private def box34449_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram23_left.bind (run row34449Orientation.signs 6 0xa19550435491a98193419431))).map Grid.toRows)
private def box34449_5_gram24_run0 : Option (Grid 11) := box34449_5_gram24_run0Rows.map Grid.ofRows
private theorem box34449_5_gram24_run0_eq : (box34449_5_gram23_left.bind (run row34449Orientation.signs 6 0xa19550435491a98193419431)) = box34449_5_gram24_run0 := by decide +kernel

private theorem box34449_5_gram24_run : box34449_5_gram23_left.bind (run row34449Orientation.signs 6 0xa19550435491a98193419431) = box34449_5_gram24_run0 :=
  box34449_5_gram24_run0_eq

private def box34449_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram24_run0 0 0 3 9 (-116129483766759) false).map Grid.toRows)
private def box34449_5_gram24_left : Option (Grid 11) := box34449_5_gram24_leftRows.map Grid.ofRows
private theorem box34449_5_gram24_left_eq : splitChild? row34449Orientation.signs box34449_5_gram24_run0 0 0 3 9 (-116129483766759) false = box34449_5_gram24_left := by decide +kernel

private def box34449_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram24_run0 0 0 3 9 (-116129483766759) true).map Grid.toRows)
private def box34449_5_gram24_right : Option (Grid 11) := box34449_5_gram24_rightRows.map Grid.ofRows
private theorem box34449_5_gram24_right_eq : splitChild? row34449Orientation.signs box34449_5_gram24_run0 0 0 3 9 (-116129483766759) true = box34449_5_gram24_right := by decide +kernel

private def box34449_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram24_left.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430a3987398719380939083927390419431))).map Grid.toRows)
private def box34449_5_gram25_run0 : Option (Grid 11) := box34449_5_gram25_run0Rows.map Grid.ofRows
private theorem box34449_5_gram25_run0_eq : (box34449_5_gram24_left.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430a3987398719380939083927390419431)) = box34449_5_gram25_run0 := by decide +kernel

private def box34449_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram25_run0.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430))).map Grid.toRows)
private def box34449_5_gram25_run8 : Option (Grid 11) := box34449_5_gram25_run8Rows.map Grid.ofRows
private theorem box34449_5_gram25_run8_eq : (box34449_5_gram25_run0.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430)) = box34449_5_gram25_run8 := by decide +kernel

private def box34449_5_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram25_run8.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130))).map Grid.toRows)
private def box34449_5_gram25_run16 : Option (Grid 11) := box34449_5_gram25_run16Rows.map Grid.ofRows
private theorem box34449_5_gram25_run16_eq : (box34449_5_gram25_run8.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130)) = box34449_5_gram25_run16 := by decide +kernel

private def box34449_5_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram25_run16.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a4538043607270627591549176816081879084908043))).map Grid.toRows)
private def box34449_5_gram25_run24 : Option (Grid 11) := box34449_5_gram25_run24Rows.map Grid.ofRows
private theorem box34449_5_gram25_run24_eq : (box34449_5_gram25_run16.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a4538043607270627591549176816081879084908043)) = box34449_5_gram25_run24 := by decide +kernel

private def box34449_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram25_run24.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a45380436072))).map Grid.toRows)
private def box34449_5_gram25_run32 : Option (Grid 11) := box34449_5_gram25_run32Rows.map Grid.ofRows
private theorem box34449_5_gram25_run32_eq : (box34449_5_gram25_run24.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a45380436072)) = box34449_5_gram25_run32 := by decide +kernel

private def box34449_5_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram25_run32.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398))).map Grid.toRows)
private def box34449_5_gram25_run40 : Option (Grid 11) := box34449_5_gram25_run40Rows.map Grid.ofRows
private theorem box34449_5_gram25_run40_eq : (box34449_5_gram25_run32.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398)) = box34449_5_gram25_run40 := by decide +kernel

private def box34449_5_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram25_run40.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a2618790))).map Grid.toRows)
private def box34449_5_gram25_run48 : Option (Grid 11) := box34449_5_gram25_run48Rows.map Grid.ofRows
private theorem box34449_5_gram25_run48_eq : (box34449_5_gram25_run40.bind (run row34449Orientation.signs 8 0xa281a2612180824082a642a6a27382738073a753a453a2618790)) = box34449_5_gram25_run48 := by decide +kernel

private def box34449_5_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram25_run48.bind (run row34449Orientation.signs 5 0xa281a2612180824082a6))).map Grid.toRows)
private def box34449_5_gram25_run56 : Option (Grid 11) := box34449_5_gram25_run56Rows.map Grid.ofRows
private theorem box34449_5_gram25_run56_eq : (box34449_5_gram25_run48.bind (run row34449Orientation.signs 5 0xa281a2612180824082a6)) = box34449_5_gram25_run56 := by decide +kernel

private theorem box34449_5_gram25_run : box34449_5_gram24_left.bind (run row34449Orientation.signs 61 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430a3987398719380939083927390419431) = box34449_5_gram25_run56 :=
  run_from_eq row34449Orientation.signs 8 53 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430a3987398719380939083927390419431 box34449_5_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 45 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430 box34449_5_gram25_run8_eq (run_from_eq row34449Orientation.signs 8 37 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130 box34449_5_gram25_run16_eq (run_from_eq row34449Orientation.signs 8 29 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a4538043607270627591549176816081879084908043 box34449_5_gram25_run24_eq (run_from_eq row34449Orientation.signs 8 21 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a45380436072 box34449_5_gram25_run32_eq (run_from_eq row34449Orientation.signs 8 13 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398 box34449_5_gram25_run40_eq (run_from_eq row34449Orientation.signs 8 5 0xa281a2612180824082a642a6a27382738073a753a453a2618790 box34449_5_gram25_run48_eq (box34449_5_gram25_run56_eq)))))))

def box34449_5_gram25 : Tree 11 := .close 61 0xa281a2612180824082a642a6a27382738073a753a453a26187908490429086709470927032702160a398a195a7647593a783a953a453804360727062759154917681608187908490804370627681608190418790849094309130a398a953804370439041704184909430a3987398719380939083927390419431
private theorem box34449_5_gram25_checked : box34449_5_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram25_run (by decide +kernel)

private def box34449_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram24_right.bind (run row34449Orientation.signs 4 0x8573827376818793))).map Grid.toRows)
private def box34449_5_gram26_run0 : Option (Grid 11) := box34449_5_gram26_run0Rows.map Grid.ofRows
private theorem box34449_5_gram26_run0_eq : (box34449_5_gram24_right.bind (run row34449Orientation.signs 4 0x8573827376818793)) = box34449_5_gram26_run0 := by decide +kernel

private theorem box34449_5_gram26_run : box34449_5_gram24_right.bind (run row34449Orientation.signs 4 0x8573827376818793) = box34449_5_gram26_run0 :=
  box34449_5_gram26_run0_eq

private def box34449_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram26_run0 0 0 1 9 (116941462072174) false).map Grid.toRows)
private def box34449_5_gram26_left : Option (Grid 11) := box34449_5_gram26_leftRows.map Grid.ofRows
private theorem box34449_5_gram26_left_eq : splitChild? row34449Orientation.signs box34449_5_gram26_run0 0 0 1 9 (116941462072174) false = box34449_5_gram26_left := by decide +kernel

private def box34449_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram26_run0 0 0 1 9 (116941462072174) true).map Grid.toRows)
private def box34449_5_gram26_right : Option (Grid 11) := box34449_5_gram26_rightRows.map Grid.ofRows
private theorem box34449_5_gram26_right_eq : splitChild? row34449Orientation.signs box34449_5_gram26_run0 0 0 1 9 (116941462072174) true = box34449_5_gram26_right := by decide +kernel

private def box34449_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram26_left.bind (run row34449Orientation.signs 5 0x90515041819554919431))).map Grid.toRows)
private def box34449_5_gram27_run0 : Option (Grid 11) := box34449_5_gram27_run0Rows.map Grid.ofRows
private theorem box34449_5_gram27_run0_eq : (box34449_5_gram26_left.bind (run row34449Orientation.signs 5 0x90515041819554919431)) = box34449_5_gram27_run0 := by decide +kernel

private theorem box34449_5_gram27_run : box34449_5_gram26_left.bind (run row34449Orientation.signs 5 0x90515041819554919431) = box34449_5_gram27_run0 :=
  box34449_5_gram27_run0_eq

private def box34449_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram27_run0 0 0 3 9 (-98314563923034) false).map Grid.toRows)
private def box34449_5_gram27_left : Option (Grid 11) := box34449_5_gram27_leftRows.map Grid.ofRows
private theorem box34449_5_gram27_left_eq : splitChild? row34449Orientation.signs box34449_5_gram27_run0 0 0 3 9 (-98314563923034) false = box34449_5_gram27_left := by decide +kernel

private def box34449_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram27_run0 0 0 3 9 (-98314563923034) true).map Grid.toRows)
private def box34449_5_gram27_right : Option (Grid 11) := box34449_5_gram27_rightRows.map Grid.ofRows
private theorem box34449_5_gram27_right_eq : splitChild? row34449Orientation.signs box34449_5_gram27_run0 0 0 3 9 (-98314563923034) true = box34449_5_gram27_right := by decide +kernel

private def box34449_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram27_left.bind (run row34449Orientation.signs 8 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a953706276816081a398539887938093549190419431))).map Grid.toRows)
private def box34449_5_gram28_run0 : Option (Grid 11) := box34449_5_gram28_run0Rows.map Grid.ofRows
private theorem box34449_5_gram28_run0_eq : (box34449_5_gram27_left.bind (run row34449Orientation.signs 8 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a953706276816081a398539887938093549190419431)) = box34449_5_gram28_run0 := by decide +kernel

private def box34449_5_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram28_run0.bind (run row34449Orientation.signs 8 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a95370627681))).map Grid.toRows)
private def box34449_5_gram28_run8 : Option (Grid 11) := box34449_5_gram28_run8Rows.map Grid.ofRows
private theorem box34449_5_gram28_run8_eq : (box34449_5_gram28_run0.bind (run row34449Orientation.signs 8 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a95370627681)) = box34449_5_gram28_run8 := by decide +kernel

private def box34449_5_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram28_run8.bind (run row34449Orientation.signs 8 0x8790876076406074907380736072706286a17681608170417140713086a5))).map Grid.toRows)
private def box34449_5_gram28_run16 : Option (Grid 11) := box34449_5_gram28_run16Rows.map Grid.ofRows
private theorem box34449_5_gram28_run16_eq : (box34449_5_gram28_run8.bind (run row34449Orientation.signs 8 0x8790876076406074907380736072706286a17681608170417140713086a5)) = box34449_5_gram28_run16 := by decide +kernel

private def box34449_5_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram28_run16.bind (run row34449Orientation.signs 7 0x8790876076406074907380736072))).map Grid.toRows)
private def box34449_5_gram28_run24 : Option (Grid 11) := box34449_5_gram28_run24Rows.map Grid.ofRows
private theorem box34449_5_gram28_run24_eq : (box34449_5_gram28_run16.bind (run row34449Orientation.signs 7 0x8790876076406074907380736072)) = box34449_5_gram28_run24 := by decide +kernel

private theorem box34449_5_gram28_run : box34449_5_gram27_left.bind (run row34449Orientation.signs 31 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a953706276816081a398539887938093549190419431) = box34449_5_gram28_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a953706276816081a398539887938093549190419431 box34449_5_gram28_run0_eq (run_from_eq row34449Orientation.signs 8 15 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a95370627681 box34449_5_gram28_run8_eq (run_from_eq row34449Orientation.signs 8 7 0x8790876076406074907380736072706286a17681608170417140713086a5 box34449_5_gram28_run16_eq (box34449_5_gram28_run24_eq)))

def box34449_5_gram28 : Tree 11 := .close 31 0x8790876076406074907380736072706286a17681608170417140713086a5a1956574859375938073a953706276816081a398539887938093549190419431
private theorem box34449_5_gram28_checked : box34449_5_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram28_run (by decide +kernel)

private def box34449_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram27_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571956574879385937593809370939031))).map Grid.toRows)
private def box34449_5_gram29_run0 : Option (Grid 11) := box34449_5_gram29_run0Rows.map Grid.ofRows
private theorem box34449_5_gram29_run0_eq : (box34449_5_gram27_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571956574879385937593809370939031)) = box34449_5_gram29_run0 := by decide +kernel

private def box34449_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram29_run0.bind (run row34449Orientation.signs 6 0x7064607270627681608186a5))).map Grid.toRows)
private def box34449_5_gram29_run8 : Option (Grid 11) := box34449_5_gram29_run8Rows.map Grid.ofRows
private theorem box34449_5_gram29_run8_eq : (box34449_5_gram29_run0.bind (run row34449Orientation.signs 6 0x7064607270627681608186a5)) = box34449_5_gram29_run8 := by decide +kernel

private theorem box34449_5_gram29_run : box34449_5_gram27_right.bind (run row34449Orientation.signs 14 0x7064607270627681608186a571956574879385937593809370939031) = box34449_5_gram29_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x7064607270627681608186a571956574879385937593809370939031 box34449_5_gram29_run0_eq (box34449_5_gram29_run8_eq)

def box34449_5_gram29 : Tree 11 := .close 14 0x7064607270627681608186a571956574879385937593809370939031
private theorem box34449_5_gram29_checked : box34449_5_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram29_run (by decide +kernel)

def box34449_5_gram27 : Tree 11 := .split 5 0x90515041819554919431 3 9 (-98314563923034) box34449_5_gram28 box34449_5_gram29
private theorem box34449_5_gram27_checked : box34449_5_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram27_run box34449_5_gram27_left_eq box34449_5_gram27_right_eq box34449_5_gram28_checked box34449_5_gram29_checked

private def box34449_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram26_right.bind (run row34449Orientation.signs 8 0x6120608721868093706286a1608190515041a19580935491a981905190419431))).map Grid.toRows)
private def box34449_5_gram30_run0 : Option (Grid 11) := box34449_5_gram30_run0Rows.map Grid.ofRows
private theorem box34449_5_gram30_run0_eq : (box34449_5_gram26_right.bind (run row34449Orientation.signs 8 0x6120608721868093706286a1608190515041a19580935491a981905190419431)) = box34449_5_gram30_run0 := by decide +kernel

private def box34449_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram30_run0.bind (run row34449Orientation.signs 8 0x6120608721868093706286a160819051))).map Grid.toRows)
private def box34449_5_gram30_run8 : Option (Grid 11) := box34449_5_gram30_run8Rows.map Grid.ofRows
private theorem box34449_5_gram30_run8_eq : (box34449_5_gram30_run0.bind (run row34449Orientation.signs 8 0x6120608721868093706286a160819051)) = box34449_5_gram30_run8 := by decide +kernel

private theorem box34449_5_gram30_run : box34449_5_gram26_right.bind (run row34449Orientation.signs 16 0x6120608721868093706286a1608190515041a19580935491a981905190419431) = box34449_5_gram30_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x6120608721868093706286a1608190515041a19580935491a981905190419431 box34449_5_gram30_run0_eq (box34449_5_gram30_run8_eq)

def box34449_5_gram30 : Tree 11 := .close 16 0x6120608721868093706286a1608190515041a19580935491a981905190419431
private theorem box34449_5_gram30_checked : box34449_5_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram30_run (by decide +kernel)

def box34449_5_gram26 : Tree 11 := .split 4 0x8573827376818793 1 9 (116941462072174) box34449_5_gram27 box34449_5_gram30
private theorem box34449_5_gram26_checked : box34449_5_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram26_run box34449_5_gram26_left_eq box34449_5_gram26_right_eq box34449_5_gram27_checked box34449_5_gram30_checked

def box34449_5_gram24 : Tree 11 := .split 6 0xa19550435491a98193419431 3 9 (-116129483766759) box34449_5_gram25 box34449_5_gram26
private theorem box34449_5_gram24_checked : box34449_5_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram24_run box34449_5_gram24_left_eq box34449_5_gram24_right_eq box34449_5_gram25_checked box34449_5_gram26_checked

private def box34449_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram23_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_5_gram31_run0 : Option (Grid 11) := box34449_5_gram31_run0Rows.map Grid.ofRows
private theorem box34449_5_gram31_run0_eq : (box34449_5_gram23_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_5_gram31_run0 := by decide +kernel

private theorem box34449_5_gram31_run : box34449_5_gram23_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_5_gram31_run0 :=
  box34449_5_gram31_run0_eq

def box34449_5_gram31 : Tree 11 := .close 1 0x9031
private theorem box34449_5_gram31_checked : box34449_5_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram31_run (by decide +kernel)

def box34449_5_gram23 : Tree 11 := .split 0 0x0 1 9 (139229232855319) box34449_5_gram24 box34449_5_gram31
private theorem box34449_5_gram23_checked : box34449_5_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram23_run box34449_5_gram23_left_eq box34449_5_gram23_right_eq box34449_5_gram24_checked box34449_5_gram31_checked

private def box34449_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram22_right.bind (run row34449Orientation.signs 4 0x5073529775939273))).map Grid.toRows)
private def box34449_5_gram32_run0 : Option (Grid 11) := box34449_5_gram32_run0Rows.map Grid.ofRows
private theorem box34449_5_gram32_run0_eq : (box34449_5_gram22_right.bind (run row34449Orientation.signs 4 0x5073529775939273)) = box34449_5_gram32_run0 := by decide +kernel

private theorem box34449_5_gram32_run : box34449_5_gram22_right.bind (run row34449Orientation.signs 4 0x5073529775939273) = box34449_5_gram32_run0 :=
  box34449_5_gram32_run0_eq

private def box34449_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram32_run0 0 0 1 9 (145725307807677) false).map Grid.toRows)
private def box34449_5_gram32_left : Option (Grid 11) := box34449_5_gram32_leftRows.map Grid.ofRows
private theorem box34449_5_gram32_left_eq : splitChild? row34449Orientation.signs box34449_5_gram32_run0 0 0 1 9 (145725307807677) false = box34449_5_gram32_left := by decide +kernel

private def box34449_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram32_run0 0 0 1 9 (145725307807677) true).map Grid.toRows)
private def box34449_5_gram32_right : Option (Grid 11) := box34449_5_gram32_rightRows.map Grid.ofRows
private theorem box34449_5_gram32_right_eq : splitChild? row34449Orientation.signs box34449_5_gram32_run0 0 0 1 9 (145725307807677) true = box34449_5_gram32_right := by decide +kernel

private def box34449_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram32_left.bind (run row34449Orientation.signs 3 0xa195a9819051))).map Grid.toRows)
private def box34449_5_gram33_run0 : Option (Grid 11) := box34449_5_gram33_run0Rows.map Grid.ofRows
private theorem box34449_5_gram33_run0_eq : (box34449_5_gram32_left.bind (run row34449Orientation.signs 3 0xa195a9819051)) = box34449_5_gram33_run0 := by decide +kernel

private theorem box34449_5_gram33_run : box34449_5_gram32_left.bind (run row34449Orientation.signs 3 0xa195a9819051) = box34449_5_gram33_run0 :=
  box34449_5_gram33_run0_eq

private def box34449_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram33_run0 0 0 3 9 (-36505051165522) false).map Grid.toRows)
private def box34449_5_gram33_left : Option (Grid 11) := box34449_5_gram33_leftRows.map Grid.ofRows
private theorem box34449_5_gram33_left_eq : splitChild? row34449Orientation.signs box34449_5_gram33_run0 0 0 3 9 (-36505051165522) false = box34449_5_gram33_left := by decide +kernel

private def box34449_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram33_run0 0 0 3 9 (-36505051165522) true).map Grid.toRows)
private def box34449_5_gram33_right : Option (Grid 11) := box34449_5_gram33_rightRows.map Grid.ofRows
private theorem box34449_5_gram33_right_eq : splitChild? row34449Orientation.signs box34449_5_gram33_run0 0 0 3 9 (-36505051165522) true = box34449_5_gram33_right := by decide +kernel

private def box34449_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram33_left.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_5_gram34_run0 : Option (Grid 11) := box34449_5_gram34_run0Rows.map Grid.ofRows
private theorem box34449_5_gram34_run0_eq : (box34449_5_gram33_left.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_5_gram34_run0 := by decide +kernel

private theorem box34449_5_gram34_run : box34449_5_gram33_left.bind (run row34449Orientation.signs 2 0x85738793) = box34449_5_gram34_run0 :=
  box34449_5_gram34_run0_eq

private def box34449_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram34_run0 0 0 1 9 (120189499548353) false).map Grid.toRows)
private def box34449_5_gram34_left : Option (Grid 11) := box34449_5_gram34_leftRows.map Grid.ofRows
private theorem box34449_5_gram34_left_eq : splitChild? row34449Orientation.signs box34449_5_gram34_run0 0 0 1 9 (120189499548353) false = box34449_5_gram34_left := by decide +kernel

private def box34449_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram34_run0 0 0 1 9 (120189499548353) true).map Grid.toRows)
private def box34449_5_gram34_right : Option (Grid 11) := box34449_5_gram34_rightRows.map Grid.ofRows
private theorem box34449_5_gram34_right_eq : splitChild? row34449Orientation.signs box34449_5_gram34_run0 0 0 1 9 (120189499548353) true = box34449_5_gram34_right := by decide +kernel

private def box34449_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram34_left.bind (run row34449Orientation.signs 8 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a98592738273907370328591a98186713290819571959031))).map Grid.toRows)
private def box34449_5_gram35_run0 : Option (Grid 11) := box34449_5_gram35_run0Rows.map Grid.ofRows
private theorem box34449_5_gram35_run0_eq : (box34449_5_gram34_left.bind (run row34449Orientation.signs 8 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a98592738273907370328591a98186713290819571959031)) = box34449_5_gram35_run0 := by decide +kernel

private def box34449_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram35_run0.bind (run row34449Orientation.signs 8 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a985927382739073))).map Grid.toRows)
private def box34449_5_gram35_run8 : Option (Grid 11) := box34449_5_gram35_run8Rows.map Grid.ofRows
private theorem box34449_5_gram35_run8_eq : (box34449_5_gram35_run0.bind (run row34449Orientation.signs 8 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a985927382739073)) = box34449_5_gram35_run8 := by decide +kernel

private def box34449_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram35_run8.bind (run row34449Orientation.signs 8 0x816286a1862182a5a1955273a2918291a261a92121309273))).map Grid.toRows)
private def box34449_5_gram35_run16 : Option (Grid 11) := box34449_5_gram35_run16Rows.map Grid.ofRows
private theorem box34449_5_gram35_run16_eq : (box34449_5_gram35_run8.bind (run row34449Orientation.signs 8 0x816286a1862182a5a1955273a2918291a261a92121309273)) = box34449_5_gram35_run16 := by decide +kernel

private def box34449_5_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram35_run16.bind (run row34449Orientation.signs 4 0x816286a1862182a5))).map Grid.toRows)
private def box34449_5_gram35_run24 : Option (Grid 11) := box34449_5_gram35_run24Rows.map Grid.ofRows
private theorem box34449_5_gram35_run24_eq : (box34449_5_gram35_run16.bind (run row34449Orientation.signs 4 0x816286a1862182a5)) = box34449_5_gram35_run24 := by decide +kernel

private theorem box34449_5_gram35_run : box34449_5_gram34_left.bind (run row34449Orientation.signs 28 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a98592738273907370328591a98186713290819571959031) = box34449_5_gram35_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a98592738273907370328591a98186713290819571959031 box34449_5_gram35_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a985927382739073 box34449_5_gram35_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x816286a1862182a5a1955273a2918291a261a92121309273 box34449_5_gram35_run16_eq (box34449_5_gram35_run24_eq)))

def box34449_5_gram35 : Tree 11 := .close 28 0x816286a1862182a5a1955273a2918291a261a92121309273a26132902130a195a98592738273907370328591a98186713290819571959031
private theorem box34449_5_gram35_checked : box34449_5_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram35_run (by decide +kernel)

private def box34449_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram34_right.bind (run row34449Orientation.signs 8 0x8072873282612130321082a621868093827386a1a2619051904150413270a19570545491a98194519431))).map Grid.toRows)
private def box34449_5_gram36_run0 : Option (Grid 11) := box34449_5_gram36_run0Rows.map Grid.ofRows
private theorem box34449_5_gram36_run0_eq : (box34449_5_gram34_right.bind (run row34449Orientation.signs 8 0x8072873282612130321082a621868093827386a1a2619051904150413270a19570545491a98194519431)) = box34449_5_gram36_run0 := by decide +kernel

private def box34449_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram36_run0.bind (run row34449Orientation.signs 8 0x8072873282612130321082a621868093827386a1a26190519041))).map Grid.toRows)
private def box34449_5_gram36_run8 : Option (Grid 11) := box34449_5_gram36_run8Rows.map Grid.ofRows
private theorem box34449_5_gram36_run8_eq : (box34449_5_gram36_run0.bind (run row34449Orientation.signs 8 0x8072873282612130321082a621868093827386a1a26190519041)) = box34449_5_gram36_run8 := by decide +kernel

private def box34449_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram36_run8.bind (run row34449Orientation.signs 5 0x80728732826121303210))).map Grid.toRows)
private def box34449_5_gram36_run16 : Option (Grid 11) := box34449_5_gram36_run16Rows.map Grid.ofRows
private theorem box34449_5_gram36_run16_eq : (box34449_5_gram36_run8.bind (run row34449Orientation.signs 5 0x80728732826121303210)) = box34449_5_gram36_run16 := by decide +kernel

private theorem box34449_5_gram36_run : box34449_5_gram34_right.bind (run row34449Orientation.signs 21 0x8072873282612130321082a621868093827386a1a2619051904150413270a19570545491a98194519431) = box34449_5_gram36_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x8072873282612130321082a621868093827386a1a2619051904150413270a19570545491a98194519431 box34449_5_gram36_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x8072873282612130321082a621868093827386a1a26190519041 box34449_5_gram36_run8_eq (box34449_5_gram36_run16_eq))

def box34449_5_gram36 : Tree 11 := .close 21 0x8072873282612130321082a621868093827386a1a2619051904150413270a19570545491a98194519431
private theorem box34449_5_gram36_checked : box34449_5_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram36_run (by decide +kernel)

def box34449_5_gram34 : Tree 11 := .split 2 0x85738793 1 9 (120189499548353) box34449_5_gram35 box34449_5_gram36
private theorem box34449_5_gram34_checked : box34449_5_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram34_run box34449_5_gram34_left_eq box34449_5_gram34_right_eq box34449_5_gram35_checked box34449_5_gram36_checked

private def box34449_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram33_right.bind (run row34449Orientation.signs 8 0x947294319231423191302130321090742193709392739073703232909273907394319031))).map Grid.toRows)
private def box34449_5_gram37_run0 : Option (Grid 11) := box34449_5_gram37_run0Rows.map Grid.ofRows
private theorem box34449_5_gram37_run0_eq : (box34449_5_gram33_right.bind (run row34449Orientation.signs 8 0x947294319231423191302130321090742193709392739073703232909273907394319031)) = box34449_5_gram37_run0 := by decide +kernel

private def box34449_5_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram37_run0.bind (run row34449Orientation.signs 8 0x9472943192314231913021303210907421937093))).map Grid.toRows)
private def box34449_5_gram37_run8 : Option (Grid 11) := box34449_5_gram37_run8Rows.map Grid.ofRows
private theorem box34449_5_gram37_run8_eq : (box34449_5_gram37_run0.bind (run row34449Orientation.signs 8 0x9472943192314231913021303210907421937093)) = box34449_5_gram37_run8 := by decide +kernel

private def box34449_5_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram37_run8.bind (run row34449Orientation.signs 2 0x94729431))).map Grid.toRows)
private def box34449_5_gram37_run16 : Option (Grid 11) := box34449_5_gram37_run16Rows.map Grid.ofRows
private theorem box34449_5_gram37_run16_eq : (box34449_5_gram37_run8.bind (run row34449Orientation.signs 2 0x94729431)) = box34449_5_gram37_run16 := by decide +kernel

private theorem box34449_5_gram37_run : box34449_5_gram33_right.bind (run row34449Orientation.signs 18 0x947294319231423191302130321090742193709392739073703232909273907394319031) = box34449_5_gram37_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x947294319231423191302130321090742193709392739073703232909273907394319031 box34449_5_gram37_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x9472943192314231913021303210907421937093 box34449_5_gram37_run8_eq (box34449_5_gram37_run16_eq))

def box34449_5_gram37 : Tree 11 := .close 18 0x947294319231423191302130321090742193709392739073703232909273907394319031
private theorem box34449_5_gram37_checked : box34449_5_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram37_run (by decide +kernel)

def box34449_5_gram33 : Tree 11 := .split 3 0xa195a9819051 3 9 (-36505051165522) box34449_5_gram34 box34449_5_gram37
private theorem box34449_5_gram33_checked : box34449_5_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box34449_5_gram33_run box34449_5_gram33_left_eq box34449_5_gram33_right_eq box34449_5_gram34_checked box34449_5_gram37_checked

private def box34449_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram32_right.bind (run row34449Orientation.signs 4 0xa1955491a9819451))).map Grid.toRows)
private def box34449_5_gram38_run0 : Option (Grid 11) := box34449_5_gram38_run0Rows.map Grid.ofRows
private theorem box34449_5_gram38_run0_eq : (box34449_5_gram32_right.bind (run row34449Orientation.signs 4 0xa1955491a9819451)) = box34449_5_gram38_run0 := by decide +kernel

private theorem box34449_5_gram38_run : box34449_5_gram32_right.bind (run row34449Orientation.signs 4 0xa1955491a9819451) = box34449_5_gram38_run0 :=
  box34449_5_gram38_run0_eq

private def box34449_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram38_run0 0 0 3 9 (-36505051165522) false).map Grid.toRows)
private def box34449_5_gram38_left : Option (Grid 11) := box34449_5_gram38_leftRows.map Grid.ofRows
private theorem box34449_5_gram38_left_eq : splitChild? row34449Orientation.signs box34449_5_gram38_run0 0 0 3 9 (-36505051165522) false = box34449_5_gram38_left := by decide +kernel

private def box34449_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_5_gram38_run0 0 0 3 9 (-36505051165522) true).map Grid.toRows)
private def box34449_5_gram38_right : Option (Grid 11) := box34449_5_gram38_rightRows.map Grid.ofRows
private theorem box34449_5_gram38_right_eq : splitChild? row34449Orientation.signs box34449_5_gram38_run0 0 0 3 9 (-36505051165522) true = box34449_5_gram38_right := by decide +kernel

private def box34449_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram38_left.bind (run row34449Orientation.signs 8 0x607276816081705487938093904386a1549190419431))).map Grid.toRows)
private def box34449_5_gram39_run0 : Option (Grid 11) := box34449_5_gram39_run0Rows.map Grid.ofRows
private theorem box34449_5_gram39_run0_eq : (box34449_5_gram38_left.bind (run row34449Orientation.signs 8 0x607276816081705487938093904386a1549190419431)) = box34449_5_gram39_run0 := by decide +kernel

private def box34449_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram39_run0.bind (run row34449Orientation.signs 3 0x607276816081))).map Grid.toRows)
private def box34449_5_gram39_run8 : Option (Grid 11) := box34449_5_gram39_run8Rows.map Grid.ofRows
private theorem box34449_5_gram39_run8_eq : (box34449_5_gram39_run0.bind (run row34449Orientation.signs 3 0x607276816081)) = box34449_5_gram39_run8 := by decide +kernel

private theorem box34449_5_gram39_run : box34449_5_gram38_left.bind (run row34449Orientation.signs 11 0x607276816081705487938093904386a1549190419431) = box34449_5_gram39_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x607276816081705487938093904386a1549190419431 box34449_5_gram39_run0_eq (box34449_5_gram39_run8_eq)

def box34449_5_gram39 : Tree 11 := .close 11 0x607276816081705487938093904386a1549190419431
private theorem box34449_5_gram39_checked : box34449_5_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box34449_5_gram39_run (by decide +kernel)

private def box34449_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram38_right.bind (run row34449Orientation.signs 8 0x706460727062768176407140706460727681715470548793759386a1))).map Grid.toRows)
private def box34449_5_gram40_run0 : Option (Grid 11) := box34449_5_gram40_run0Rows.map Grid.ofRows
private theorem box34449_5_gram40_run0_eq : (box34449_5_gram38_right.bind (run row34449Orientation.signs 8 0x706460727062768176407140706460727681715470548793759386a1)) = box34449_5_gram40_run0 := by decide +kernel

private def box34449_5_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_5_gram40_run0.bind (run row34449Orientation.signs 6 0x706460727062768176407140))).map Grid.toRows)
private def box34449_5_gram40_run8 : Option (Grid 11) := box34449_5_gram40_run8Rows.map Grid.ofRows
private theorem box34449_5_gram40_run8_eq : (box34449_5_gram40_run0.bind (run row34449Orientation.signs 6 0x706460727062768176407140)) = box34449_5_gram40_run8 := by decide +kernel

private theorem box34449_5_gram40_run : box34449_5_gram38_right.bind (run row34449Orientation.signs 14 0x706460727062768176407140706460727681715470548793759386a1) = box34449_5_gram40_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x706460727062768176407140706460727681715470548793759386a1 box34449_5_gram40_run0_eq (box34449_5_gram40_run8_eq)

def box34449_5_gram40 : Tree 11 := .close 14 0x706460727062768176407140706460727681715470548793759386a1
private theorem box34449_5_gram40_checked : box34449_5_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box34449_5_gram40_run (by decide +kernel)

def box34449_5_gram38 : Tree 11 := .split 4 0xa1955491a9819451 3 9 (-36505051165522) box34449_5_gram39 box34449_5_gram40
private theorem box34449_5_gram38_checked : box34449_5_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram38_run box34449_5_gram38_left_eq box34449_5_gram38_right_eq box34449_5_gram39_checked box34449_5_gram40_checked

def box34449_5_gram32 : Tree 11 := .split 4 0x5073529775939273 1 9 (145725307807677) box34449_5_gram33 box34449_5_gram38
private theorem box34449_5_gram32_checked : box34449_5_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram32_run box34449_5_gram32_left_eq box34449_5_gram32_right_eq box34449_5_gram33_checked box34449_5_gram38_checked

def box34449_5_gram22 : Tree 11 := .split 0 0x0 3 9 (-80499644079308) box34449_5_gram23 box34449_5_gram32
private theorem box34449_5_gram22_checked : box34449_5_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_5_gram22_run box34449_5_gram22_left_eq box34449_5_gram22_right_eq box34449_5_gram23_checked box34449_5_gram32_checked

def box34449_5_gram0 : Tree 11 := .split 7 0x7032321021303210213060413270 1 9 (94653691289030) box34449_5_gram1 box34449_5_gram22
private theorem box34449_5_gram0_checked : box34449_5_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_5_start = true :=
  Tree.checkToFrom_split_eq box34449_5_gram0_run box34449_5_gram0_left_eq box34449_5_gram0_right_eq box34449_5_gram1_checked box34449_5_gram22_checked

def box34449_5 : CoherenceTree 11 := .box box34449_5_gram0

theorem box34449_5_checked : box34449_5.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box34449_5_gram0)
    box34449_5_start_eq box34449_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
