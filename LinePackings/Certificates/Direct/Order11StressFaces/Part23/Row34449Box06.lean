module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
private def box34449_6_start : Option (Grid 11) := box34449_6_startRows.map Grid.ofRows
private theorem box34449_6_start_eq : (some (angleStart row34449Pattern row34449Cuts (196796924326324, 197226789392319))) = box34449_6_start := by decide +kernel

private def box34449_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_start.bind (run row34449Orientation.signs 8 0x703232102130321021303210604121303210))).map Grid.toRows)
private def box34449_6_gram0_run0 : Option (Grid 11) := box34449_6_gram0_run0Rows.map Grid.ofRows
private theorem box34449_6_gram0_run0_eq : (box34449_6_start.bind (run row34449Orientation.signs 8 0x703232102130321021303210604121303210)) = box34449_6_gram0_run0 := by decide +kernel

private def box34449_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram0_run0.bind (run row34449Orientation.signs 1 0x7032))).map Grid.toRows)
private def box34449_6_gram0_run8 : Option (Grid 11) := box34449_6_gram0_run8Rows.map Grid.ofRows
private theorem box34449_6_gram0_run8_eq : (box34449_6_gram0_run0.bind (run row34449Orientation.signs 1 0x7032)) = box34449_6_gram0_run8 := by decide +kernel

private theorem box34449_6_gram0_run : box34449_6_start.bind (run row34449Orientation.signs 9 0x703232102130321021303210604121303210) = box34449_6_gram0_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x703232102130321021303210604121303210 box34449_6_gram0_run0_eq (box34449_6_gram0_run8_eq)

private def box34449_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram0_run8 0 0 1 9 (95469058943211) false).map Grid.toRows)
private def box34449_6_gram0_left : Option (Grid 11) := box34449_6_gram0_leftRows.map Grid.ofRows
private theorem box34449_6_gram0_left_eq : splitChild? row34449Orientation.signs box34449_6_gram0_run8 0 0 1 9 (95469058943211) false = box34449_6_gram0_left := by decide +kernel

private def box34449_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram0_run8 0 0 1 9 (95469058943211) true).map Grid.toRows)
private def box34449_6_gram0_right : Option (Grid 11) := box34449_6_gram0_rightRows.map Grid.ofRows
private theorem box34449_6_gram0_right_eq : splitChild? row34449Orientation.signs box34449_6_gram0_run8 0 0 1 9 (95469058943211) true = box34449_6_gram0_right := by decide +kernel

private theorem box34449_6_gram1_run : box34449_6_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_6_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_6_gram0_left

private def box34449_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram0_left 0 0 3 9 (-95469058943212) false).map Grid.toRows)
private def box34449_6_gram1_left : Option (Grid 11) := box34449_6_gram1_leftRows.map Grid.ofRows
private theorem box34449_6_gram1_left_eq : splitChild? row34449Orientation.signs box34449_6_gram0_left 0 0 3 9 (-95469058943212) false = box34449_6_gram1_left := by decide +kernel

private def box34449_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram0_left 0 0 3 9 (-95469058943212) true).map Grid.toRows)
private def box34449_6_gram1_right : Option (Grid 11) := box34449_6_gram1_rightRows.map Grid.ofRows
private theorem box34449_6_gram1_right_eq : splitChild? row34449Orientation.signs box34449_6_gram0_left 0 0 3 9 (-95469058943212) true = box34449_6_gram1_right := by decide +kernel

private def box34449_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_6_gram2_run0 : Option (Grid 11) := box34449_6_gram2_run0Rows.map Grid.ofRows
private theorem box34449_6_gram2_run0_eq : (box34449_6_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_6_gram2_run0 := by decide +kernel

private theorem box34449_6_gram2_run : box34449_6_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_6_gram2_run0 :=
  box34449_6_gram2_run0_eq

private def box34449_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram2_run0 0 0 1 9 (44590193718657) false).map Grid.toRows)
private def box34449_6_gram2_left : Option (Grid 11) := box34449_6_gram2_leftRows.map Grid.ofRows
private theorem box34449_6_gram2_left_eq : splitChild? row34449Orientation.signs box34449_6_gram2_run0 0 0 1 9 (44590193718657) false = box34449_6_gram2_left := by decide +kernel

private def box34449_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram2_run0 0 0 1 9 (44590193718657) true).map Grid.toRows)
private def box34449_6_gram2_right : Option (Grid 11) := box34449_6_gram2_rightRows.map Grid.ofRows
private theorem box34449_6_gram2_right_eq : splitChild? row34449Orientation.signs box34449_6_gram2_run0 0 0 1 9 (44590193718657) true = box34449_6_gram2_right := by decide +kernel

private theorem box34449_6_gram3_run : box34449_6_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_6_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_6_gram2_left

private def box34449_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram2_left 0 0 3 9 (-146347924167766) false).map Grid.toRows)
private def box34449_6_gram3_left : Option (Grid 11) := box34449_6_gram3_leftRows.map Grid.ofRows
private theorem box34449_6_gram3_left_eq : splitChild? row34449Orientation.signs box34449_6_gram2_left 0 0 3 9 (-146347924167766) false = box34449_6_gram3_left := by decide +kernel

private def box34449_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram2_left 0 0 3 9 (-146347924167766) true).map Grid.toRows)
private def box34449_6_gram3_right : Option (Grid 11) := box34449_6_gram3_rightRows.map Grid.ofRows
private theorem box34449_6_gram3_right_eq : splitChild? row34449Orientation.signs box34449_6_gram2_left 0 0 3 9 (-146347924167766) true = box34449_6_gram3_right := by decide +kernel

private def box34449_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram3_left.bind (run row34449Orientation.signs 8 0x8064847380738643637260728791849176813270714087939473704373988793))).map Grid.toRows)
private def box34449_6_gram4_run0 : Option (Grid 11) := box34449_6_gram4_run0Rows.map Grid.ofRows
private theorem box34449_6_gram4_run0_eq : (box34449_6_gram3_left.bind (run row34449Orientation.signs 8 0x8064847380738643637260728791849176813270714087939473704373988793)) = box34449_6_gram4_run0 := by decide +kernel

private def box34449_6_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram4_run0.bind (run row34449Orientation.signs 8 0x80648473807386436372607287918491))).map Grid.toRows)
private def box34449_6_gram4_run8 : Option (Grid 11) := box34449_6_gram4_run8Rows.map Grid.ofRows
private theorem box34449_6_gram4_run8_eq : (box34449_6_gram4_run0.bind (run row34449Orientation.signs 8 0x80648473807386436372607287918491)) = box34449_6_gram4_run8 := by decide +kernel

private theorem box34449_6_gram4_run : box34449_6_gram3_left.bind (run row34449Orientation.signs 16 0x8064847380738643637260728791849176813270714087939473704373988793) = box34449_6_gram4_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x8064847380738643637260728791849176813270714087939473704373988793 box34449_6_gram4_run0_eq (box34449_6_gram4_run8_eq)

def box34449_6_gram4 : Tree 11 := .close 16 0x8064847380738643637260728791849176813270714087939473704373988793
private theorem box34449_6_gram4_checked : box34449_6_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram4_run (by decide +kernel)

private theorem box34449_6_gram5_run : box34449_6_gram3_right.bind (run row34449Orientation.signs 0 0x0) = box34449_6_gram3_right :=
  run_from_zero row34449Orientation.signs 0 box34449_6_gram3_right

private def box34449_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram3_right 0 0 3 9 (-120908491555489) false).map Grid.toRows)
private def box34449_6_gram5_left : Option (Grid 11) := box34449_6_gram5_leftRows.map Grid.ofRows
private theorem box34449_6_gram5_left_eq : splitChild? row34449Orientation.signs box34449_6_gram3_right 0 0 3 9 (-120908491555489) false = box34449_6_gram5_left := by decide +kernel

private def box34449_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram3_right 0 0 3 9 (-120908491555489) true).map Grid.toRows)
private def box34449_6_gram5_right : Option (Grid 11) := box34449_6_gram5_rightRows.map Grid.ofRows
private theorem box34449_6_gram5_right_eq : splitChild? row34449Orientation.signs box34449_6_gram3_right 0 0 3 9 (-120908491555489) true = box34449_6_gram5_right := by decide +kernel

private def box34449_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram5_left.bind (run row34449Orientation.signs 8 0x609770649073967260727062968176816081964076407140861070649273807360727032768160813270879380937093907390317398719490439431))).map Grid.toRows)
private def box34449_6_gram6_run0 : Option (Grid 11) := box34449_6_gram6_run0Rows.map Grid.ofRows
private theorem box34449_6_gram6_run0_eq : (box34449_6_gram5_left.bind (run row34449Orientation.signs 8 0x609770649073967260727062968176816081964076407140861070649273807360727032768160813270879380937093907390317398719490439431)) = box34449_6_gram6_run0 := by decide +kernel

private def box34449_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram6_run0.bind (run row34449Orientation.signs 8 0x6097706490739672607270629681768160819640764071408610706492738073607270327681608132708793))).map Grid.toRows)
private def box34449_6_gram6_run8 : Option (Grid 11) := box34449_6_gram6_run8Rows.map Grid.ofRows
private theorem box34449_6_gram6_run8_eq : (box34449_6_gram6_run0.bind (run row34449Orientation.signs 8 0x6097706490739672607270629681768160819640764071408610706492738073607270327681608132708793)) = box34449_6_gram6_run8 := by decide +kernel

private def box34449_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram6_run8.bind (run row34449Orientation.signs 8 0x60977064907396726072706296817681608196407640714086107064))).map Grid.toRows)
private def box34449_6_gram6_run16 : Option (Grid 11) := box34449_6_gram6_run16Rows.map Grid.ofRows
private theorem box34449_6_gram6_run16_eq : (box34449_6_gram6_run8.bind (run row34449Orientation.signs 8 0x60977064907396726072706296817681608196407640714086107064)) = box34449_6_gram6_run16 := by decide +kernel

private def box34449_6_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram6_run16.bind (run row34449Orientation.signs 6 0x609770649073967260727062))).map Grid.toRows)
private def box34449_6_gram6_run24 : Option (Grid 11) := box34449_6_gram6_run24Rows.map Grid.ofRows
private theorem box34449_6_gram6_run24_eq : (box34449_6_gram6_run16.bind (run row34449Orientation.signs 6 0x609770649073967260727062)) = box34449_6_gram6_run24 := by decide +kernel

private theorem box34449_6_gram6_run : box34449_6_gram5_left.bind (run row34449Orientation.signs 30 0x609770649073967260727062968176816081964076407140861070649273807360727032768160813270879380937093907390317398719490439431) = box34449_6_gram6_run24 :=
  run_from_eq row34449Orientation.signs 8 22 0x609770649073967260727062968176816081964076407140861070649273807360727032768160813270879380937093907390317398719490439431 box34449_6_gram6_run0_eq (run_from_eq row34449Orientation.signs 8 14 0x6097706490739672607270629681768160819640764071408610706492738073607270327681608132708793 box34449_6_gram6_run8_eq (run_from_eq row34449Orientation.signs 8 6 0x60977064907396726072706296817681608196407640714086107064 box34449_6_gram6_run16_eq (box34449_6_gram6_run24_eq)))

def box34449_6_gram6 : Tree 11 := .close 30 0x609770649073967260727062968176816081964076407140861070649273807360727032768160813270879380937093907390317398719490439431
private theorem box34449_6_gram6_checked : box34449_6_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram6_run (by decide +kernel)

private def box34449_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram5_right.bind (run row34449Orientation.signs 8 0x2140213042103210429721969674927396817681867132709640923071948793709394319031))).map Grid.toRows)
private def box34449_6_gram7_run0 : Option (Grid 11) := box34449_6_gram7_run0Rows.map Grid.ofRows
private theorem box34449_6_gram7_run0_eq : (box34449_6_gram5_right.bind (run row34449Orientation.signs 8 0x2140213042103210429721969674927396817681867132709640923071948793709394319031)) = box34449_6_gram7_run0 := by decide +kernel

private def box34449_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram7_run0.bind (run row34449Orientation.signs 8 0x21402130421032104297219696749273968176818671))).map Grid.toRows)
private def box34449_6_gram7_run8 : Option (Grid 11) := box34449_6_gram7_run8Rows.map Grid.ofRows
private theorem box34449_6_gram7_run8_eq : (box34449_6_gram7_run0.bind (run row34449Orientation.signs 8 0x21402130421032104297219696749273968176818671)) = box34449_6_gram7_run8 := by decide +kernel

private def box34449_6_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram7_run8.bind (run row34449Orientation.signs 3 0x214021304210))).map Grid.toRows)
private def box34449_6_gram7_run16 : Option (Grid 11) := box34449_6_gram7_run16Rows.map Grid.ofRows
private theorem box34449_6_gram7_run16_eq : (box34449_6_gram7_run8.bind (run row34449Orientation.signs 3 0x214021304210)) = box34449_6_gram7_run16 := by decide +kernel

private theorem box34449_6_gram7_run : box34449_6_gram5_right.bind (run row34449Orientation.signs 19 0x2140213042103210429721969674927396817681867132709640923071948793709394319031) = box34449_6_gram7_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x2140213042103210429721969674927396817681867132709640923071948793709394319031 box34449_6_gram7_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x21402130421032104297219696749273968176818671 box34449_6_gram7_run8_eq (box34449_6_gram7_run16_eq))

def box34449_6_gram7 : Tree 11 := .close 19 0x2140213042103210429721969674927396817681867132709640923071948793709394319031
private theorem box34449_6_gram7_checked : box34449_6_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram7_run (by decide +kernel)

def box34449_6_gram5 : Tree 11 := .split 0 0x0 3 9 (-120908491555489) box34449_6_gram6 box34449_6_gram7
private theorem box34449_6_gram5_checked : box34449_6_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram5_run box34449_6_gram5_left_eq box34449_6_gram5_right_eq box34449_6_gram6_checked box34449_6_gram7_checked

def box34449_6_gram3 : Tree 11 := .split 0 0x0 3 9 (-146347924167766) box34449_6_gram4 box34449_6_gram5
private theorem box34449_6_gram3_checked : box34449_6_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram3_run box34449_6_gram3_left_eq box34449_6_gram3_right_eq box34449_6_gram4_checked box34449_6_gram5_checked

private def box34449_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_6_gram8_run0 : Option (Grid 11) := box34449_6_gram8_run0Rows.map Grid.ofRows
private theorem box34449_6_gram8_run0_eq : (box34449_6_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_6_gram8_run0 := by decide +kernel

private theorem box34449_6_gram8_run : box34449_6_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_6_gram8_run0 :=
  box34449_6_gram8_run0_eq

private def box34449_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram8_run0 0 0 3 9 (-138494558069064) false).map Grid.toRows)
private def box34449_6_gram8_left : Option (Grid 11) := box34449_6_gram8_leftRows.map Grid.ofRows
private theorem box34449_6_gram8_left_eq : splitChild? row34449Orientation.signs box34449_6_gram8_run0 0 0 3 9 (-138494558069064) false = box34449_6_gram8_left := by decide +kernel

private def box34449_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram8_run0 0 0 3 9 (-138494558069064) true).map Grid.toRows)
private def box34449_6_gram8_right : Option (Grid 11) := box34449_6_gram8_rightRows.map Grid.ofRows
private theorem box34449_6_gram8_right_eq : splitChild? row34449Orientation.signs box34449_6_gram8_run0 0 0 3 9 (-138494558069064) true = box34449_6_gram8_right := by decide +kernel

private def box34449_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram8_left.bind (run row34449Orientation.signs 8 0x8064809384739073864363726072706284917681608132707140938787938093947390737043739890419431))).map Grid.toRows)
private def box34449_6_gram9_run0 : Option (Grid 11) := box34449_6_gram9_run0Rows.map Grid.ofRows
private theorem box34449_6_gram9_run0_eq : (box34449_6_gram8_left.bind (run row34449Orientation.signs 8 0x8064809384739073864363726072706284917681608132707140938787938093947390737043739890419431)) = box34449_6_gram9_run0 := by decide +kernel

private def box34449_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram9_run0.bind (run row34449Orientation.signs 8 0x80648093847390738643637260727062849176816081327071409387))).map Grid.toRows)
private def box34449_6_gram9_run8 : Option (Grid 11) := box34449_6_gram9_run8Rows.map Grid.ofRows
private theorem box34449_6_gram9_run8_eq : (box34449_6_gram9_run0.bind (run row34449Orientation.signs 8 0x80648093847390738643637260727062849176816081327071409387)) = box34449_6_gram9_run8 := by decide +kernel

private def box34449_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram9_run8.bind (run row34449Orientation.signs 6 0x806480938473907386436372))).map Grid.toRows)
private def box34449_6_gram9_run16 : Option (Grid 11) := box34449_6_gram9_run16Rows.map Grid.ofRows
private theorem box34449_6_gram9_run16_eq : (box34449_6_gram9_run8.bind (run row34449Orientation.signs 6 0x806480938473907386436372)) = box34449_6_gram9_run16 := by decide +kernel

private theorem box34449_6_gram9_run : box34449_6_gram8_left.bind (run row34449Orientation.signs 22 0x8064809384739073864363726072706284917681608132707140938787938093947390737043739890419431) = box34449_6_gram9_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x8064809384739073864363726072706284917681608132707140938787938093947390737043739890419431 box34449_6_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x80648093847390738643637260727062849176816081327071409387 box34449_6_gram9_run8_eq (box34449_6_gram9_run16_eq))

def box34449_6_gram9 : Tree 11 := .close 22 0x8064809384739073864363726072706284917681608132707140938787938093947390737043739890419431
private theorem box34449_6_gram9_checked : box34449_6_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram9_run (by decide +kernel)

private def box34449_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_6_gram10_run0 : Option (Grid 11) := box34449_6_gram10_run0Rows.map Grid.ofRows
private theorem box34449_6_gram10_run0_eq : (box34449_6_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_6_gram10_run0 := by decide +kernel

private theorem box34449_6_gram10_run : box34449_6_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_6_gram10_run0 :=
  box34449_6_gram10_run0_eq

private def box34449_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram10_run0 0 0 1 9 (70029626330934) false).map Grid.toRows)
private def box34449_6_gram10_left : Option (Grid 11) := box34449_6_gram10_leftRows.map Grid.ofRows
private theorem box34449_6_gram10_left_eq : splitChild? row34449Orientation.signs box34449_6_gram10_run0 0 0 1 9 (70029626330934) false = box34449_6_gram10_left := by decide +kernel

private def box34449_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram10_run0 0 0 1 9 (70029626330934) true).map Grid.toRows)
private def box34449_6_gram10_right : Option (Grid 11) := box34449_6_gram10_rightRows.map Grid.ofRows
private theorem box34449_6_gram10_right_eq : splitChild? row34449Orientation.signs box34449_6_gram10_run0 0 0 1 9 (70029626330934) true = box34449_6_gram10_right := by decide +kernel

private def box34449_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram10_left.bind (run row34449Orientation.signs 7 0x869196a5a9859674859190419431))).map Grid.toRows)
private def box34449_6_gram11_run0 : Option (Grid 11) := box34449_6_gram11_run0Rows.map Grid.ofRows
private theorem box34449_6_gram11_run0_eq : (box34449_6_gram10_left.bind (run row34449Orientation.signs 7 0x869196a5a9859674859190419431)) = box34449_6_gram11_run0 := by decide +kernel

private theorem box34449_6_gram11_run : box34449_6_gram10_left.bind (run row34449Orientation.signs 7 0x869196a5a9859674859190419431) = box34449_6_gram11_run0 :=
  box34449_6_gram11_run0_eq

private def box34449_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram11_run0 0 0 3 9 (-116981808506138) false).map Grid.toRows)
private def box34449_6_gram11_left : Option (Grid 11) := box34449_6_gram11_leftRows.map Grid.ofRows
private theorem box34449_6_gram11_left_eq : splitChild? row34449Orientation.signs box34449_6_gram11_run0 0 0 3 9 (-116981808506138) false = box34449_6_gram11_left := by decide +kernel

private def box34449_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram11_run0 0 0 3 9 (-116981808506138) true).map Grid.toRows)
private def box34449_6_gram11_right : Option (Grid 11) := box34449_6_gram11_rightRows.map Grid.ofRows
private theorem box34449_6_gram11_right_eq : splitChild? row34449Orientation.signs box34449_6_gram11_run0 0 0 3 9 (-116981808506138) true = box34449_6_gram11_right := by decide +kernel

private def box34449_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram11_left.bind (run row34449Orientation.signs 8 0x65a886919674768187937093968196a8739871947193a95394319031))).map Grid.toRows)
private def box34449_6_gram12_run0 : Option (Grid 11) := box34449_6_gram12_run0Rows.map Grid.ofRows
private theorem box34449_6_gram12_run0_eq : (box34449_6_gram11_left.bind (run row34449Orientation.signs 8 0x65a886919674768187937093968196a8739871947193a95394319031)) = box34449_6_gram12_run0 := by decide +kernel

private def box34449_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram12_run0.bind (run row34449Orientation.signs 6 0x65a886919674768187937093))).map Grid.toRows)
private def box34449_6_gram12_run8 : Option (Grid 11) := box34449_6_gram12_run8Rows.map Grid.ofRows
private theorem box34449_6_gram12_run8_eq : (box34449_6_gram12_run0.bind (run row34449Orientation.signs 6 0x65a886919674768187937093)) = box34449_6_gram12_run8 := by decide +kernel

private theorem box34449_6_gram12_run : box34449_6_gram11_left.bind (run row34449Orientation.signs 14 0x65a886919674768187937093968196a8739871947193a95394319031) = box34449_6_gram12_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x65a886919674768187937093968196a8739871947193a95394319031 box34449_6_gram12_run0_eq (box34449_6_gram12_run8_eq)

private def box34449_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram12_run8 0 0 1 9 (57309910024795) false).map Grid.toRows)
private def box34449_6_gram12_left : Option (Grid 11) := box34449_6_gram12_leftRows.map Grid.ofRows
private theorem box34449_6_gram12_left_eq : splitChild? row34449Orientation.signs box34449_6_gram12_run8 0 0 1 9 (57309910024795) false = box34449_6_gram12_left := by decide +kernel

private def box34449_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram12_run8 0 0 1 9 (57309910024795) true).map Grid.toRows)
private def box34449_6_gram12_right : Option (Grid 11) := box34449_6_gram12_rightRows.map Grid.ofRows
private theorem box34449_6_gram12_right_eq : splitChild? row34449Orientation.signs box34449_6_gram12_run8 0 0 1 9 (57309910024795) true = box34449_6_gram12_right := by decide +kernel

private def box34449_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram12_left.bind (run row34449Orientation.signs 8 0x706276919681608186a571947094657475938093709360725491539194319031))).map Grid.toRows)
private def box34449_6_gram13_run0 : Option (Grid 11) := box34449_6_gram13_run0Rows.map Grid.ofRows
private theorem box34449_6_gram13_run0_eq : (box34449_6_gram12_left.bind (run row34449Orientation.signs 8 0x706276919681608186a571947094657475938093709360725491539194319031)) = box34449_6_gram13_run0 := by decide +kernel

private def box34449_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram13_run0.bind (run row34449Orientation.signs 8 0x706276919681608186a5719470946574))).map Grid.toRows)
private def box34449_6_gram13_run8 : Option (Grid 11) := box34449_6_gram13_run8Rows.map Grid.ofRows
private theorem box34449_6_gram13_run8_eq : (box34449_6_gram13_run0.bind (run row34449Orientation.signs 8 0x706276919681608186a5719470946574)) = box34449_6_gram13_run8 := by decide +kernel

private theorem box34449_6_gram13_run : box34449_6_gram12_left.bind (run row34449Orientation.signs 16 0x706276919681608186a571947094657475938093709360725491539194319031) = box34449_6_gram13_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x706276919681608186a571947094657475938093709360725491539194319031 box34449_6_gram13_run0_eq (box34449_6_gram13_run8_eq)

def box34449_6_gram13 : Tree 11 := .close 16 0x706276919681608186a571947094657475938093709360725491539194319031
private theorem box34449_6_gram13_checked : box34449_6_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram13_run (by decide +kernel)

private def box34449_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram12_right.bind (run row34449Orientation.signs 8 0x7064607270627691968160817180964086a581957194967465747593809370936072769185915491539190419431))).map Grid.toRows)
private def box34449_6_gram14_run0 : Option (Grid 11) := box34449_6_gram14_run0Rows.map Grid.ofRows
private theorem box34449_6_gram14_run0_eq : (box34449_6_gram12_right.bind (run row34449Orientation.signs 8 0x7064607270627691968160817180964086a581957194967465747593809370936072769185915491539190419431)) = box34449_6_gram14_run0 := by decide +kernel

private def box34449_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram14_run0.bind (run row34449Orientation.signs 8 0x7064607270627691968160817180964086a5819571949674657475938093))).map Grid.toRows)
private def box34449_6_gram14_run8 : Option (Grid 11) := box34449_6_gram14_run8Rows.map Grid.ofRows
private theorem box34449_6_gram14_run8_eq : (box34449_6_gram14_run0.bind (run row34449Orientation.signs 8 0x7064607270627691968160817180964086a5819571949674657475938093)) = box34449_6_gram14_run8 := by decide +kernel

private def box34449_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram14_run8.bind (run row34449Orientation.signs 7 0x7064607270627691968160817180))).map Grid.toRows)
private def box34449_6_gram14_run16 : Option (Grid 11) := box34449_6_gram14_run16Rows.map Grid.ofRows
private theorem box34449_6_gram14_run16_eq : (box34449_6_gram14_run8.bind (run row34449Orientation.signs 7 0x7064607270627691968160817180)) = box34449_6_gram14_run16 := by decide +kernel

private theorem box34449_6_gram14_run : box34449_6_gram12_right.bind (run row34449Orientation.signs 23 0x7064607270627691968160817180964086a581957194967465747593809370936072769185915491539190419431) = box34449_6_gram14_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x7064607270627691968160817180964086a581957194967465747593809370936072769185915491539190419431 box34449_6_gram14_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x7064607270627691968160817180964086a5819571949674657475938093 box34449_6_gram14_run8_eq (box34449_6_gram14_run16_eq))

def box34449_6_gram14 : Tree 11 := .close 23 0x7064607270627691968160817180964086a581957194967465747593809370936072769185915491539190419431
private theorem box34449_6_gram14_checked : box34449_6_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram14_run (by decide +kernel)

def box34449_6_gram12 : Tree 11 := .split 14 0x65a886919674768187937093968196a8739871947193a95394319031 1 9 (57309910024795) box34449_6_gram13 box34449_6_gram14
private theorem box34449_6_gram12_checked : box34449_6_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram12_run box34449_6_gram12_left_eq box34449_6_gram12_right_eq box34449_6_gram13_checked box34449_6_gram14_checked

private def box34449_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram11_right.bind (run row34449Orientation.signs 8 0x6074607276919681867171949674709394319031))).map Grid.toRows)
private def box34449_6_gram15_run0 : Option (Grid 11) := box34449_6_gram15_run0Rows.map Grid.ofRows
private theorem box34449_6_gram15_run0_eq : (box34449_6_gram11_right.bind (run row34449Orientation.signs 8 0x6074607276919681867171949674709394319031)) = box34449_6_gram15_run0 := by decide +kernel

private def box34449_6_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram15_run0.bind (run row34449Orientation.signs 2 0x60746072))).map Grid.toRows)
private def box34449_6_gram15_run8 : Option (Grid 11) := box34449_6_gram15_run8Rows.map Grid.ofRows
private theorem box34449_6_gram15_run8_eq : (box34449_6_gram15_run0.bind (run row34449Orientation.signs 2 0x60746072)) = box34449_6_gram15_run8 := by decide +kernel

private theorem box34449_6_gram15_run : box34449_6_gram11_right.bind (run row34449Orientation.signs 10 0x6074607276919681867171949674709394319031) = box34449_6_gram15_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x6074607276919681867171949674709394319031 box34449_6_gram15_run0_eq (box34449_6_gram15_run8_eq)

def box34449_6_gram15 : Tree 11 := .close 10 0x6074607276919681867171949674709394319031
private theorem box34449_6_gram15_checked : box34449_6_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram15_run (by decide +kernel)

def box34449_6_gram11 : Tree 11 := .split 7 0x869196a5a9859674859190419431 3 9 (-116981808506138) box34449_6_gram12 box34449_6_gram15
private theorem box34449_6_gram11_checked : box34449_6_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram11_run box34449_6_gram11_left_eq box34449_6_gram11_right_eq box34449_6_gram12_checked box34449_6_gram15_checked

private def box34449_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram10_right.bind (run row34449Orientation.signs 1 0x8591))).map Grid.toRows)
private def box34449_6_gram16_run0 : Option (Grid 11) := box34449_6_gram16_run0Rows.map Grid.ofRows
private theorem box34449_6_gram16_run0_eq : (box34449_6_gram10_right.bind (run row34449Orientation.signs 1 0x8591)) = box34449_6_gram16_run0 := by decide +kernel

private theorem box34449_6_gram16_run : box34449_6_gram10_right.bind (run row34449Orientation.signs 1 0x8591) = box34449_6_gram16_run0 :=
  box34449_6_gram16_run0_eq

private def box34449_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram16_run0 0 0 3 9 (-116981808506138) false).map Grid.toRows)
private def box34449_6_gram16_left : Option (Grid 11) := box34449_6_gram16_leftRows.map Grid.ofRows
private theorem box34449_6_gram16_left_eq : splitChild? row34449Orientation.signs box34449_6_gram16_run0 0 0 3 9 (-116981808506138) false = box34449_6_gram16_left := by decide +kernel

private def box34449_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram16_run0 0 0 3 9 (-116981808506138) true).map Grid.toRows)
private def box34449_6_gram16_right : Option (Grid 11) := box34449_6_gram16_rightRows.map Grid.ofRows
private theorem box34449_6_gram16_right_eq : splitChild? row34449Orientation.signs box34449_6_gram16_run0 0 0 3 9 (-116981808506138) true = box34449_6_gram16_right := by decide +kernel

private def box34449_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram16_left.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a95370436081a79873988793809390419431))).map Grid.toRows)
private def box34449_6_gram17_run0 : Option (Grid 11) := box34449_6_gram17_run0Rows.map Grid.ofRows
private theorem box34449_6_gram17_run0_eq : (box34449_6_gram16_left.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a95370436081a79873988793809390419431)) = box34449_6_gram17_run0 := by decide +kernel

private def box34449_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram17_run0.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a953))).map Grid.toRows)
private def box34449_6_gram17_run8 : Option (Grid 11) := box34449_6_gram17_run8Rows.map Grid.ofRows
private theorem box34449_6_gram17_run8_eq : (box34449_6_gram17_run0.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a953)) = box34449_6_gram17_run8 := by decide +kernel

private def box34449_6_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram17_run8.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073))).map Grid.toRows)
private def box34449_6_gram17_run16 : Option (Grid 11) := box34449_6_gram17_run16Rows.map Grid.ofRows
private theorem box34449_6_gram17_run16_eq : (box34449_6_gram17_run8.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073)) = box34449_6_gram17_run16 := by decide +kernel

private def box34449_6_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram17_run16.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062))).map Grid.toRows)
private def box34449_6_gram17_run24 : Option (Grid 11) := box34449_6_gram17_run24Rows.map Grid.ofRows
private theorem box34449_6_gram17_run24_eq : (box34449_6_gram17_run16.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062)) = box34449_6_gram17_run24 := by decide +kernel

private def box34449_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram17_run24.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670))).map Grid.toRows)
private def box34449_6_gram17_run32 : Option (Grid 11) := box34449_6_gram17_run32Rows.map Grid.ofRows
private theorem box34449_6_gram17_run32_eq : (box34449_6_gram17_run24.bind (run row34449Orientation.signs 8 0x708686a57064807360727062659196519670)) = box34449_6_gram17_run32 := by decide +kernel

private def box34449_6_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram17_run32.bind (run row34449Orientation.signs 1 0x7086))).map Grid.toRows)
private def box34449_6_gram17_run40 : Option (Grid 11) := box34449_6_gram17_run40Rows.map Grid.ofRows
private theorem box34449_6_gram17_run40_eq : (box34449_6_gram17_run32.bind (run row34449Orientation.signs 1 0x7086)) = box34449_6_gram17_run40 := by decide +kernel

private theorem box34449_6_gram17_run : box34449_6_gram16_left.bind (run row34449Orientation.signs 41 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a95370436081a79873988793809390419431) = box34449_6_gram17_run40 :=
  run_from_eq row34449Orientation.signs 8 33 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a95370436081a79873988793809390419431 box34449_6_gram17_run0_eq (run_from_eq row34449Orientation.signs 8 25 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a953 box34449_6_gram17_run8_eq (run_from_eq row34449Orientation.signs 8 17 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073 box34449_6_gram17_run16_eq (run_from_eq row34449Orientation.signs 8 9 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062 box34449_6_gram17_run24_eq (run_from_eq row34449Orientation.signs 8 1 0x708686a57064807360727062659196519670 box34449_6_gram17_run32_eq (box34449_6_gram17_run40_eq)))))

def box34449_6_gram17 : Tree 11 := .close 41 0x708686a57064807360727062659196519670764076a865a89674a764a753a4537062549160819041867094707640a3988073a953607270627681a39887937593a95370436081a79873988793809390419431
private theorem box34449_6_gram17_checked : box34449_6_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram17_run (by decide +kernel)

private def box34449_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram16_right.bind (run row34449Orientation.signs 2 0x76818793))).map Grid.toRows)
private def box34449_6_gram18_run0 : Option (Grid 11) := box34449_6_gram18_run0Rows.map Grid.ofRows
private theorem box34449_6_gram18_run0_eq : (box34449_6_gram16_right.bind (run row34449Orientation.signs 2 0x76818793)) = box34449_6_gram18_run0 := by decide +kernel

private theorem box34449_6_gram18_run : box34449_6_gram16_right.bind (run row34449Orientation.signs 2 0x76818793) = box34449_6_gram18_run0 :=
  box34449_6_gram18_run0_eq

private def box34449_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram18_run0 0 0 1 9 (82749342637072) false).map Grid.toRows)
private def box34449_6_gram18_left : Option (Grid 11) := box34449_6_gram18_leftRows.map Grid.ofRows
private theorem box34449_6_gram18_left_eq : splitChild? row34449Orientation.signs box34449_6_gram18_run0 0 0 1 9 (82749342637072) false = box34449_6_gram18_left := by decide +kernel

private def box34449_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram18_run0 0 0 1 9 (82749342637072) true).map Grid.toRows)
private def box34449_6_gram18_right : Option (Grid 11) := box34449_6_gram18_rightRows.map Grid.ofRows
private theorem box34449_6_gram18_right_eq : splitChild? row34449Orientation.signs box34449_6_gram18_run0 0 0 1 9 (82749342637072) true = box34449_6_gram18_right := by decide +kernel

private def box34449_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram18_left.bind (run row34449Orientation.signs 8 0x70627681708160818031819571948193809394319031))).map Grid.toRows)
private def box34449_6_gram19_run0 : Option (Grid 11) := box34449_6_gram19_run0Rows.map Grid.ofRows
private theorem box34449_6_gram19_run0_eq : (box34449_6_gram18_left.bind (run row34449Orientation.signs 8 0x70627681708160818031819571948193809394319031)) = box34449_6_gram19_run0 := by decide +kernel

private def box34449_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram19_run0.bind (run row34449Orientation.signs 3 0x706276817081))).map Grid.toRows)
private def box34449_6_gram19_run8 : Option (Grid 11) := box34449_6_gram19_run8Rows.map Grid.ofRows
private theorem box34449_6_gram19_run8_eq : (box34449_6_gram19_run0.bind (run row34449Orientation.signs 3 0x706276817081)) = box34449_6_gram19_run8 := by decide +kernel

private theorem box34449_6_gram19_run : box34449_6_gram18_left.bind (run row34449Orientation.signs 11 0x70627681708160818031819571948193809394319031) = box34449_6_gram19_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x70627681708160818031819571948193809394319031 box34449_6_gram19_run0_eq (box34449_6_gram19_run8_eq)

def box34449_6_gram19 : Tree 11 := .close 11 0x70627681708160818031819571948193809394319031
private theorem box34449_6_gram19_checked : box34449_6_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram19_run (by decide +kernel)

private def box34449_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram18_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a57194657475938093709385915491539190419431))).map Grid.toRows)
private def box34449_6_gram20_run0 : Option (Grid 11) := box34449_6_gram20_run0Rows.map Grid.ofRows
private theorem box34449_6_gram20_run0_eq : (box34449_6_gram18_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a57194657475938093709385915491539190419431)) = box34449_6_gram20_run0 := by decide +kernel

private def box34449_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram20_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571946574))).map Grid.toRows)
private def box34449_6_gram20_run8 : Option (Grid 11) := box34449_6_gram20_run8Rows.map Grid.ofRows
private theorem box34449_6_gram20_run8_eq : (box34449_6_gram20_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571946574)) = box34449_6_gram20_run8 := by decide +kernel

private theorem box34449_6_gram20_run : box34449_6_gram18_right.bind (run row34449Orientation.signs 16 0x7064607270627681608186a57194657475938093709385915491539190419431) = box34449_6_gram20_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x7064607270627681608186a57194657475938093709385915491539190419431 box34449_6_gram20_run0_eq (box34449_6_gram20_run8_eq)

def box34449_6_gram20 : Tree 11 := .close 16 0x7064607270627681608186a57194657475938093709385915491539190419431
private theorem box34449_6_gram20_checked : box34449_6_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram20_run (by decide +kernel)

def box34449_6_gram18 : Tree 11 := .split 2 0x76818793 1 9 (82749342637072) box34449_6_gram19 box34449_6_gram20
private theorem box34449_6_gram18_checked : box34449_6_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram18_run box34449_6_gram18_left_eq box34449_6_gram18_right_eq box34449_6_gram19_checked box34449_6_gram20_checked

def box34449_6_gram16 : Tree 11 := .split 1 0x8591 3 9 (-116981808506138) box34449_6_gram17 box34449_6_gram18
private theorem box34449_6_gram16_checked : box34449_6_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram16_run box34449_6_gram16_left_eq box34449_6_gram16_right_eq box34449_6_gram17_checked box34449_6_gram18_checked

def box34449_6_gram10 : Tree 11 := .split 3 0x857376818793 1 9 (70029626330934) box34449_6_gram11 box34449_6_gram16
private theorem box34449_6_gram10_checked : box34449_6_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram10_run box34449_6_gram10_left_eq box34449_6_gram10_right_eq box34449_6_gram11_checked box34449_6_gram16_checked

def box34449_6_gram8 : Tree 11 := .split 1 0x9341 3 9 (-138494558069064) box34449_6_gram9 box34449_6_gram10
private theorem box34449_6_gram8_checked : box34449_6_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram8_run box34449_6_gram8_left_eq box34449_6_gram8_right_eq box34449_6_gram9_checked box34449_6_gram10_checked

def box34449_6_gram2 : Tree 11 := .split 1 0x9083 1 9 (44590193718657) box34449_6_gram3 box34449_6_gram8
private theorem box34449_6_gram2_checked : box34449_6_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram2_run box34449_6_gram2_left_eq box34449_6_gram2_right_eq box34449_6_gram3_checked box34449_6_gram8_checked

private def box34449_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram1_right.bind (run row34449Orientation.signs 4 0x7195759392739073))).map Grid.toRows)
private def box34449_6_gram21_run0 : Option (Grid 11) := box34449_6_gram21_run0Rows.map Grid.ofRows
private theorem box34449_6_gram21_run0_eq : (box34449_6_gram1_right.bind (run row34449Orientation.signs 4 0x7195759392739073)) = box34449_6_gram21_run0 := by decide +kernel

private theorem box34449_6_gram21_run : box34449_6_gram1_right.bind (run row34449Orientation.signs 4 0x7195759392739073) = box34449_6_gram21_run0 :=
  box34449_6_gram21_run0_eq

private def box34449_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram21_run0 0 0 3 9 (-44590193718658) false).map Grid.toRows)
private def box34449_6_gram21_left : Option (Grid 11) := box34449_6_gram21_leftRows.map Grid.ofRows
private theorem box34449_6_gram21_left_eq : splitChild? row34449Orientation.signs box34449_6_gram21_run0 0 0 3 9 (-44590193718658) false = box34449_6_gram21_left := by decide +kernel

private def box34449_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram21_run0 0 0 3 9 (-44590193718658) true).map Grid.toRows)
private def box34449_6_gram21_right : Option (Grid 11) := box34449_6_gram21_rightRows.map Grid.ofRows
private theorem box34449_6_gram21_right_eq : splitChild? row34449Orientation.signs box34449_6_gram21_run0 0 0 3 9 (-44590193718658) true = box34449_6_gram21_right := by decide +kernel

private def box34449_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram21_left.bind (run row34449Orientation.signs 2 0x76818793))).map Grid.toRows)
private def box34449_6_gram22_run0 : Option (Grid 11) := box34449_6_gram22_run0Rows.map Grid.ofRows
private theorem box34449_6_gram22_run0_eq : (box34449_6_gram21_left.bind (run row34449Orientation.signs 2 0x76818793)) = box34449_6_gram22_run0 := by decide +kernel

private theorem box34449_6_gram22_run : box34449_6_gram21_left.bind (run row34449Orientation.signs 2 0x76818793) = box34449_6_gram22_run0 :=
  box34449_6_gram22_run0_eq

private def box34449_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram22_run0 0 0 1 9 (44590193718657) false).map Grid.toRows)
private def box34449_6_gram22_left : Option (Grid 11) := box34449_6_gram22_leftRows.map Grid.ofRows
private theorem box34449_6_gram22_left_eq : splitChild? row34449Orientation.signs box34449_6_gram22_run0 0 0 1 9 (44590193718657) false = box34449_6_gram22_left := by decide +kernel

private def box34449_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram22_run0 0 0 1 9 (44590193718657) true).map Grid.toRows)
private def box34449_6_gram22_right : Option (Grid 11) := box34449_6_gram22_rightRows.map Grid.ofRows
private theorem box34449_6_gram22_right_eq : splitChild? row34449Orientation.signs box34449_6_gram22_run0 0 0 1 9 (44590193718657) true = box34449_6_gram22_right := by decide +kernel

private def box34449_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram22_left.bind (run row34449Orientation.signs 8 0x973232919271926121303210219671959674968196419431))).map Grid.toRows)
private def box34449_6_gram23_run0 : Option (Grid 11) := box34449_6_gram23_run0Rows.map Grid.ofRows
private theorem box34449_6_gram23_run0_eq : (box34449_6_gram22_left.bind (run row34449Orientation.signs 8 0x973232919271926121303210219671959674968196419431)) = box34449_6_gram23_run0 := by decide +kernel

private def box34449_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram23_run0.bind (run row34449Orientation.signs 4 0x9732329192719261))).map Grid.toRows)
private def box34449_6_gram23_run8 : Option (Grid 11) := box34449_6_gram23_run8Rows.map Grid.ofRows
private theorem box34449_6_gram23_run8_eq : (box34449_6_gram23_run0.bind (run row34449Orientation.signs 4 0x9732329192719261)) = box34449_6_gram23_run8 := by decide +kernel

private theorem box34449_6_gram23_run : box34449_6_gram22_left.bind (run row34449Orientation.signs 12 0x973232919271926121303210219671959674968196419431) = box34449_6_gram23_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x973232919271926121303210219671959674968196419431 box34449_6_gram23_run0_eq (box34449_6_gram23_run8_eq)

def box34449_6_gram23 : Tree 11 := .close 12 0x973232919271926121303210219671959674968196419431
private theorem box34449_6_gram23_checked : box34449_6_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram23_run (by decide +kernel)

private def box34449_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram22_right.bind (run row34449Orientation.signs 7 0x9674768186718573904387919431))).map Grid.toRows)
private def box34449_6_gram24_run0 : Option (Grid 11) := box34449_6_gram24_run0Rows.map Grid.ofRows
private theorem box34449_6_gram24_run0_eq : (box34449_6_gram22_right.bind (run row34449Orientation.signs 7 0x9674768186718573904387919431)) = box34449_6_gram24_run0 := by decide +kernel

private theorem box34449_6_gram24_run : box34449_6_gram22_right.bind (run row34449Orientation.signs 7 0x9674768186718573904387919431) = box34449_6_gram24_run0 :=
  box34449_6_gram24_run0_eq

private def box34449_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram24_run0 0 0 1 9 (70029626330934) false).map Grid.toRows)
private def box34449_6_gram24_left : Option (Grid 11) := box34449_6_gram24_leftRows.map Grid.ofRows
private theorem box34449_6_gram24_left_eq : splitChild? row34449Orientation.signs box34449_6_gram24_run0 0 0 1 9 (70029626330934) false = box34449_6_gram24_left := by decide +kernel

private def box34449_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram24_run0 0 0 1 9 (70029626330934) true).map Grid.toRows)
private def box34449_6_gram24_right : Option (Grid 11) := box34449_6_gram24_rightRows.map Grid.ofRows
private theorem box34449_6_gram24_right_eq : splitChild? row34449Orientation.signs box34449_6_gram24_run0 0 0 1 9 (70029626330934) true = box34449_6_gram24_right := by decide +kernel

private def box34449_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram24_left.bind (run row34449Orientation.signs 8 0x7064607270627691719496746074709376919681964194319031))).map Grid.toRows)
private def box34449_6_gram25_run0 : Option (Grid 11) := box34449_6_gram25_run0Rows.map Grid.ofRows
private theorem box34449_6_gram25_run0_eq : (box34449_6_gram24_left.bind (run row34449Orientation.signs 8 0x7064607270627691719496746074709376919681964194319031)) = box34449_6_gram25_run0 := by decide +kernel

private def box34449_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram25_run0.bind (run row34449Orientation.signs 5 0x70646072706276917194))).map Grid.toRows)
private def box34449_6_gram25_run8 : Option (Grid 11) := box34449_6_gram25_run8Rows.map Grid.ofRows
private theorem box34449_6_gram25_run8_eq : (box34449_6_gram25_run0.bind (run row34449Orientation.signs 5 0x70646072706276917194)) = box34449_6_gram25_run8 := by decide +kernel

private theorem box34449_6_gram25_run : box34449_6_gram24_left.bind (run row34449Orientation.signs 13 0x7064607270627691719496746074709376919681964194319031) = box34449_6_gram25_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x7064607270627691719496746074709376919681964194319031 box34449_6_gram25_run0_eq (box34449_6_gram25_run8_eq)

def box34449_6_gram25 : Tree 11 := .close 13 0x7064607270627691719496746074709376919681964194319031
private theorem box34449_6_gram25_checked : box34449_6_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram25_run (by decide +kernel)

private def box34449_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram24_right.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a1659674709392738273907370328691768132909640a98596748791859194319031))).map Grid.toRows)
private def box34449_6_gram26_run0 : Option (Grid 11) := box34449_6_gram26_run0Rows.map Grid.ofRows
private theorem box34449_6_gram26_run0_eq : (box34449_6_gram24_right.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a1659674709392738273907370328691768132909640a98596748791859194319031)) = box34449_6_gram26_run0 := by decide +kernel

private def box34449_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram26_run0.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a16596747093927382739073703286917681))).map Grid.toRows)
private def box34449_6_gram26_run8 : Option (Grid 11) := box34449_6_gram26_run8Rows.map Grid.ofRows
private theorem box34449_6_gram26_run8_eq : (box34449_6_gram26_run0.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a16596747093927382739073703286917681)) = box34449_6_gram26_run8 := by decide +kernel

private def box34449_6_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram26_run8.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a165))).map Grid.toRows)
private def box34449_6_gram26_run16 : Option (Grid 11) := box34449_6_gram26_run16Rows.map Grid.ofRows
private theorem box34449_6_gram26_run16_eq : (box34449_6_gram26_run8.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a165)) = box34449_6_gram26_run16 := by decide +kernel

private def box34449_6_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram26_run16.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a5706492736072))).map Grid.toRows)
private def box34449_6_gram26_run24 : Option (Grid 11) := box34449_6_gram26_run24Rows.map Grid.ofRows
private theorem box34449_6_gram26_run24_eq : (box34449_6_gram26_run16.bind (run row34449Orientation.signs 8 0x706476926072706276919681928182618621213082a686a5706492736072)) = box34449_6_gram26_run24 := by decide +kernel

private def box34449_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram26_run24.bind (run row34449Orientation.signs 7 0x7064769260727062769196819281))).map Grid.toRows)
private def box34449_6_gram26_run32 : Option (Grid 11) := box34449_6_gram26_run32Rows.map Grid.ofRows
private theorem box34449_6_gram26_run32_eq : (box34449_6_gram26_run24.bind (run row34449Orientation.signs 7 0x7064769260727062769196819281)) = box34449_6_gram26_run32 := by decide +kernel

private theorem box34449_6_gram26_run : box34449_6_gram24_right.bind (run row34449Orientation.signs 39 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a1659674709392738273907370328691768132909640a98596748791859194319031) = box34449_6_gram26_run32 :=
  run_from_eq row34449Orientation.signs 8 31 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a1659674709392738273907370328691768132909640a98596748791859194319031 box34449_6_gram26_run0_eq (run_from_eq row34449Orientation.signs 8 23 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a16596747093927382739073703286917681 box34449_6_gram26_run8_eq (run_from_eq row34449Orientation.signs 8 15 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a165 box34449_6_gram26_run16_eq (run_from_eq row34449Orientation.signs 8 7 0x706476926072706276919681928182618621213082a686a5706492736072 box34449_6_gram26_run24_eq (box34449_6_gram26_run32_eq))))

def box34449_6_gram26 : Tree 11 := .close 39 0x706476926072706276919681928182618621213082a686a57064927360726591a291829196513290213065a8a1659674709392738273907370328691768132909640a98596748791859194319031
private theorem box34449_6_gram26_checked : box34449_6_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram26_run (by decide +kernel)

def box34449_6_gram24 : Tree 11 := .split 7 0x9674768186718573904387919431 1 9 (70029626330934) box34449_6_gram25 box34449_6_gram26
private theorem box34449_6_gram24_checked : box34449_6_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram24_run box34449_6_gram24_left_eq box34449_6_gram24_right_eq box34449_6_gram25_checked box34449_6_gram26_checked

def box34449_6_gram22 : Tree 11 := .split 2 0x76818793 1 9 (44590193718657) box34449_6_gram23 box34449_6_gram24
private theorem box34449_6_gram22_checked : box34449_6_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram22_run box34449_6_gram22_left_eq box34449_6_gram22_right_eq box34449_6_gram23_checked box34449_6_gram24_checked

private def box34449_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram21_right.bind (run row34449Orientation.signs 7 0x7043703273917031719591757593))).map Grid.toRows)
private def box34449_6_gram27_run0 : Option (Grid 11) := box34449_6_gram27_run0Rows.map Grid.ofRows
private theorem box34449_6_gram27_run0_eq : (box34449_6_gram21_right.bind (run row34449Orientation.signs 7 0x7043703273917031719591757593)) = box34449_6_gram27_run0 := by decide +kernel

private theorem box34449_6_gram27_run : box34449_6_gram21_right.bind (run row34449Orientation.signs 7 0x7043703273917031719591757593) = box34449_6_gram27_run0 :=
  box34449_6_gram27_run0_eq

def box34449_6_gram27 : Tree 11 := .close 7 0x7043703273917031719591757593
private theorem box34449_6_gram27_checked : box34449_6_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram27_run (by decide +kernel)

def box34449_6_gram21 : Tree 11 := .split 4 0x7195759392739073 3 9 (-44590193718658) box34449_6_gram22 box34449_6_gram27
private theorem box34449_6_gram21_checked : box34449_6_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram21_run box34449_6_gram21_left_eq box34449_6_gram21_right_eq box34449_6_gram22_checked box34449_6_gram27_checked

def box34449_6_gram1 : Tree 11 := .split 0 0x0 3 9 (-95469058943212) box34449_6_gram2 box34449_6_gram21
private theorem box34449_6_gram1_checked : box34449_6_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram1_run box34449_6_gram1_left_eq box34449_6_gram1_right_eq box34449_6_gram2_checked box34449_6_gram21_checked

private theorem box34449_6_gram28_run : box34449_6_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_6_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_6_gram0_right

private def box34449_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram0_right 0 0 3 9 (-80362230551402) false).map Grid.toRows)
private def box34449_6_gram28_left : Option (Grid 11) := box34449_6_gram28_leftRows.map Grid.ofRows
private theorem box34449_6_gram28_left_eq : splitChild? row34449Orientation.signs box34449_6_gram0_right 0 0 3 9 (-80362230551402) false = box34449_6_gram28_left := by decide +kernel

private def box34449_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram0_right 0 0 3 9 (-80362230551402) true).map Grid.toRows)
private def box34449_6_gram28_right : Option (Grid 11) := box34449_6_gram28_rightRows.map Grid.ofRows
private theorem box34449_6_gram28_right_eq : splitChild? row34449Orientation.signs box34449_6_gram0_right 0 0 3 9 (-80362230551402) true = box34449_6_gram28_right := by decide +kernel

private theorem box34449_6_gram29_run : box34449_6_gram28_left.bind (run row34449Orientation.signs 0 0x0) = box34449_6_gram28_left :=
  run_from_zero row34449Orientation.signs 0 box34449_6_gram28_left

private def box34449_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram28_left 0 0 1 9 (139729112084260) false).map Grid.toRows)
private def box34449_6_gram29_left : Option (Grid 11) := box34449_6_gram29_leftRows.map Grid.ofRows
private theorem box34449_6_gram29_left_eq : splitChild? row34449Orientation.signs box34449_6_gram28_left 0 0 1 9 (139729112084260) false = box34449_6_gram29_left := by decide +kernel

private def box34449_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram28_left 0 0 1 9 (139729112084260) true).map Grid.toRows)
private def box34449_6_gram29_right : Option (Grid 11) := box34449_6_gram29_rightRows.map Grid.ofRows
private theorem box34449_6_gram29_right_eq : splitChild? row34449Orientation.signs box34449_6_gram28_left 0 0 1 9 (139729112084260) true = box34449_6_gram29_right := by decide +kernel

private def box34449_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram29_left.bind (run row34449Orientation.signs 4 0xa195a981a1959341))).map Grid.toRows)
private def box34449_6_gram30_run0 : Option (Grid 11) := box34449_6_gram30_run0Rows.map Grid.ofRows
private theorem box34449_6_gram30_run0_eq : (box34449_6_gram29_left.bind (run row34449Orientation.signs 4 0xa195a981a1959341)) = box34449_6_gram30_run0 := by decide +kernel

private theorem box34449_6_gram30_run : box34449_6_gram29_left.bind (run row34449Orientation.signs 4 0xa195a981a1959341) = box34449_6_gram30_run0 :=
  box34449_6_gram30_run0_eq

private def box34449_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram30_run0 0 0 3 9 (-115303669194538) false).map Grid.toRows)
private def box34449_6_gram30_left : Option (Grid 11) := box34449_6_gram30_leftRows.map Grid.ofRows
private theorem box34449_6_gram30_left_eq : splitChild? row34449Orientation.signs box34449_6_gram30_run0 0 0 3 9 (-115303669194538) false = box34449_6_gram30_left := by decide +kernel

private def box34449_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram30_run0 0 0 3 9 (-115303669194538) true).map Grid.toRows)
private def box34449_6_gram30_right : Option (Grid 11) := box34449_6_gram30_rightRows.map Grid.ofRows
private theorem box34449_6_gram30_right_eq : splitChild? row34449Orientation.signs box34449_6_gram30_run0 0 0 3 9 (-115303669194538) true = box34449_6_gram30_right := by decide +kernel

private def box34449_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram30_left.bind (run row34449Orientation.signs 8 0x706460727062768160818790706286a176816081a1958793a9537043a398739880939083a95390419431))).map Grid.toRows)
private def box34449_6_gram31_run0 : Option (Grid 11) := box34449_6_gram31_run0Rows.map Grid.ofRows
private theorem box34449_6_gram31_run0_eq : (box34449_6_gram30_left.bind (run row34449Orientation.signs 8 0x706460727062768160818790706286a176816081a1958793a9537043a398739880939083a95390419431)) = box34449_6_gram31_run0 := by decide +kernel

private def box34449_6_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram31_run0.bind (run row34449Orientation.signs 8 0x706460727062768160818790706286a176816081a1958793a953))).map Grid.toRows)
private def box34449_6_gram31_run8 : Option (Grid 11) := box34449_6_gram31_run8Rows.map Grid.ofRows
private theorem box34449_6_gram31_run8_eq : (box34449_6_gram31_run0.bind (run row34449Orientation.signs 8 0x706460727062768160818790706286a176816081a1958793a953)) = box34449_6_gram31_run8 := by decide +kernel

private def box34449_6_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram31_run8.bind (run row34449Orientation.signs 5 0x70646072706276816081))).map Grid.toRows)
private def box34449_6_gram31_run16 : Option (Grid 11) := box34449_6_gram31_run16Rows.map Grid.ofRows
private theorem box34449_6_gram31_run16_eq : (box34449_6_gram31_run8.bind (run row34449Orientation.signs 5 0x70646072706276816081)) = box34449_6_gram31_run16 := by decide +kernel

private theorem box34449_6_gram31_run : box34449_6_gram30_left.bind (run row34449Orientation.signs 21 0x706460727062768160818790706286a176816081a1958793a9537043a398739880939083a95390419431) = box34449_6_gram31_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x706460727062768160818790706286a176816081a1958793a9537043a398739880939083a95390419431 box34449_6_gram31_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x706460727062768160818790706286a176816081a1958793a953 box34449_6_gram31_run8_eq (box34449_6_gram31_run16_eq))

def box34449_6_gram31 : Tree 11 := .close 21 0x706460727062768160818790706286a176816081a1958793a9537043a398739880939083a95390419431
private theorem box34449_6_gram31_checked : box34449_6_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram31_run (by decide +kernel)

private def box34449_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram30_right.bind (run row34449Orientation.signs 4 0x8573827376818793))).map Grid.toRows)
private def box34449_6_gram32_run0 : Option (Grid 11) := box34449_6_gram32_run0Rows.map Grid.ofRows
private theorem box34449_6_gram32_run0_eq : (box34449_6_gram30_right.bind (run row34449Orientation.signs 4 0x8573827376818793)) = box34449_6_gram32_run0 := by decide +kernel

private theorem box34449_6_gram32_run : box34449_6_gram30_right.bind (run row34449Orientation.signs 4 0x8573827376818793) = box34449_6_gram32_run0 :=
  box34449_6_gram32_run0_eq

private def box34449_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram32_run0 0 0 1 9 (117599085513735) false).map Grid.toRows)
private def box34449_6_gram32_left : Option (Grid 11) := box34449_6_gram32_leftRows.map Grid.ofRows
private theorem box34449_6_gram32_left_eq : splitChild? row34449Orientation.signs box34449_6_gram32_run0 0 0 1 9 (117599085513735) false = box34449_6_gram32_left := by decide +kernel

private def box34449_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram32_run0 0 0 1 9 (117599085513735) true).map Grid.toRows)
private def box34449_6_gram32_right : Option (Grid 11) := box34449_6_gram32_rightRows.map Grid.ofRows
private theorem box34449_6_gram32_right_eq : splitChild? row34449Orientation.signs box34449_6_gram32_run0 0 0 1 9 (117599085513735) true = box34449_6_gram32_right := by decide +kernel

private def box34449_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram32_left.bind (run row34449Orientation.signs 4 0x5491904194319031))).map Grid.toRows)
private def box34449_6_gram33_run0 : Option (Grid 11) := box34449_6_gram33_run0Rows.map Grid.ofRows
private theorem box34449_6_gram33_run0_eq : (box34449_6_gram32_left.bind (run row34449Orientation.signs 4 0x5491904194319031)) = box34449_6_gram33_run0 := by decide +kernel

private theorem box34449_6_gram33_run : box34449_6_gram32_left.bind (run row34449Orientation.signs 4 0x5491904194319031) = box34449_6_gram33_run0 :=
  box34449_6_gram33_run0_eq

private def box34449_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram33_run0 0 0 3 9 (-97832949872970) false).map Grid.toRows)
private def box34449_6_gram33_left : Option (Grid 11) := box34449_6_gram33_leftRows.map Grid.ofRows
private theorem box34449_6_gram33_left_eq : splitChild? row34449Orientation.signs box34449_6_gram33_run0 0 0 3 9 (-97832949872970) false = box34449_6_gram33_left := by decide +kernel

private def box34449_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram33_run0 0 0 3 9 (-97832949872970) true).map Grid.toRows)
private def box34449_6_gram33_right : Option (Grid 11) := box34449_6_gram33_rightRows.map Grid.ofRows
private theorem box34449_6_gram33_right_eq : splitChild? row34449Orientation.signs box34449_6_gram33_run0 0 0 3 9 (-97832949872970) true = box34449_6_gram33_right := by decide +kernel

private def box34449_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram33_left.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398a9858793859375938093549190419431))).map Grid.toRows)
private def box34449_6_gram34_run0 : Option (Grid 11) := box34449_6_gram34_run0Rows.map Grid.ofRows
private theorem box34449_6_gram34_run0_eq : (box34449_6_gram33_left.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398a9858793859375938093549190419431)) = box34449_6_gram34_run0 := by decide +kernel

private def box34449_6_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram34_run0.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398))).map Grid.toRows)
private def box34449_6_gram34_run8 : Option (Grid 11) := box34449_6_gram34_run8Rows.map Grid.ofRows
private theorem box34449_6_gram34_run8_eq : (box34449_6_gram34_run0.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398)) = box34449_6_gram34_run8 := by decide +kernel

private def box34449_6_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram34_run8.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a753))).map Grid.toRows)
private def box34449_6_gram34_run16 : Option (Grid 11) := box34449_6_gram34_run16Rows.map Grid.ofRows
private theorem box34449_6_gram34_run16_eq : (box34449_6_gram34_run8.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a753)) = box34449_6_gram34_run16 := by decide +kernel

private def box34449_6_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram34_run16.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a195657490738073607270625491768160817041))).map Grid.toRows)
private def box34449_6_gram34_run24 : Option (Grid 11) := box34449_6_gram34_run24Rows.map Grid.ofRows
private theorem box34449_6_gram34_run24_eq : (box34449_6_gram34_run16.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a195657490738073607270625491768160817041)) = box34449_6_gram34_run24 := by decide +kernel

private def box34449_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram34_run24.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574))).map Grid.toRows)
private def box34449_6_gram34_run32 : Option (Grid 11) := box34449_6_gram34_run32Rows.map Grid.ofRows
private theorem box34449_6_gram34_run32_eq : (box34449_6_gram34_run24.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574)) = box34449_6_gram34_run32 := by decide +kernel

private def box34449_6_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram34_run32.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879021808270764076206120607482738073))).map Grid.toRows)
private def box34449_6_gram34_run40 : Option (Grid 11) := box34449_6_gram34_run40Rows.map Grid.ofRows
private theorem box34449_6_gram34_run40_eq : (box34449_6_gram34_run32.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879021808270764076206120607482738073)) = box34449_6_gram34_run40 := by decide +kernel

private def box34449_6_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram34_run40.bind (run row34449Orientation.signs 6 0xa7627681a281a26182618790))).map Grid.toRows)
private def box34449_6_gram34_run48 : Option (Grid 11) := box34449_6_gram34_run48Rows.map Grid.ofRows
private theorem box34449_6_gram34_run48_eq : (box34449_6_gram34_run40.bind (run row34449Orientation.signs 6 0xa7627681a281a26182618790)) = box34449_6_gram34_run48 := by decide +kernel

private theorem box34449_6_gram34_run : box34449_6_gram33_left.bind (run row34449Orientation.signs 54 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398a9858793859375938093549190419431) = box34449_6_gram34_run48 :=
  run_from_eq row34449Orientation.signs 8 46 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398a9858793859375938093549190419431 box34449_6_gram34_run0_eq (run_from_eq row34449Orientation.signs 8 38 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398 box34449_6_gram34_run8_eq (run_from_eq row34449Orientation.signs 8 30 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a753 box34449_6_gram34_run16_eq (run_from_eq row34449Orientation.signs 8 22 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a195657490738073607270625491768160817041 box34449_6_gram34_run24_eq (run_from_eq row34449Orientation.signs 8 14 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574 box34449_6_gram34_run32_eq (run_from_eq row34449Orientation.signs 8 6 0xa7627681a281a2618261879021808270764076206120607482738073 box34449_6_gram34_run40_eq (box34449_6_gram34_run48_eq))))))

def box34449_6_gram34 : Tree 11 := .close 54 0xa7627681a281a26182618790218082707640762061206074827380736072706276816081879086a5a1956574907380736072706254917681608170417180947086a5657485938093a953a75370627681608190515041a798a3985398a9858793859375938093549190419431
private theorem box34449_6_gram34_checked : box34449_6_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram34_run (by decide +kernel)

private def box34449_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram33_right.bind (run row34449Orientation.signs 8 0x8760764086a565746074807360727062768160815431539886a571956574705487938593759380939031))).map Grid.toRows)
private def box34449_6_gram35_run0 : Option (Grid 11) := box34449_6_gram35_run0Rows.map Grid.ofRows
private theorem box34449_6_gram35_run0_eq : (box34449_6_gram33_right.bind (run row34449Orientation.signs 8 0x8760764086a565746074807360727062768160815431539886a571956574705487938593759380939031)) = box34449_6_gram35_run0 := by decide +kernel

private def box34449_6_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram35_run0.bind (run row34449Orientation.signs 8 0x8760764086a565746074807360727062768160815431539886a5))).map Grid.toRows)
private def box34449_6_gram35_run8 : Option (Grid 11) := box34449_6_gram35_run8Rows.map Grid.ofRows
private theorem box34449_6_gram35_run8_eq : (box34449_6_gram35_run0.bind (run row34449Orientation.signs 8 0x8760764086a565746074807360727062768160815431539886a5)) = box34449_6_gram35_run8 := by decide +kernel

private def box34449_6_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram35_run8.bind (run row34449Orientation.signs 5 0x8760764086a565746074))).map Grid.toRows)
private def box34449_6_gram35_run16 : Option (Grid 11) := box34449_6_gram35_run16Rows.map Grid.ofRows
private theorem box34449_6_gram35_run16_eq : (box34449_6_gram35_run8.bind (run row34449Orientation.signs 5 0x8760764086a565746074)) = box34449_6_gram35_run16 := by decide +kernel

private theorem box34449_6_gram35_run : box34449_6_gram33_right.bind (run row34449Orientation.signs 21 0x8760764086a565746074807360727062768160815431539886a571956574705487938593759380939031) = box34449_6_gram35_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x8760764086a565746074807360727062768160815431539886a571956574705487938593759380939031 box34449_6_gram35_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x8760764086a565746074807360727062768160815431539886a5 box34449_6_gram35_run8_eq (box34449_6_gram35_run16_eq))

def box34449_6_gram35 : Tree 11 := .close 21 0x8760764086a565746074807360727062768160815431539886a571956574705487938593759380939031
private theorem box34449_6_gram35_checked : box34449_6_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram35_run (by decide +kernel)

def box34449_6_gram33 : Tree 11 := .split 4 0x5491904194319031 3 9 (-97832949872970) box34449_6_gram34 box34449_6_gram35
private theorem box34449_6_gram33_checked : box34449_6_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram33_run box34449_6_gram33_left_eq box34449_6_gram33_right_eq box34449_6_gram34_checked box34449_6_gram35_checked

private def box34449_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram32_right.bind (run row34449Orientation.signs 8 0x6120608721868093706286a1608190515041a195809390435491a981945190419431))).map Grid.toRows)
private def box34449_6_gram36_run0 : Option (Grid 11) := box34449_6_gram36_run0Rows.map Grid.ofRows
private theorem box34449_6_gram36_run0_eq : (box34449_6_gram32_right.bind (run row34449Orientation.signs 8 0x6120608721868093706286a1608190515041a195809390435491a981945190419431)) = box34449_6_gram36_run0 := by decide +kernel

private def box34449_6_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram36_run0.bind (run row34449Orientation.signs 8 0x6120608721868093706286a1608190515041))).map Grid.toRows)
private def box34449_6_gram36_run8 : Option (Grid 11) := box34449_6_gram36_run8Rows.map Grid.ofRows
private theorem box34449_6_gram36_run8_eq : (box34449_6_gram36_run0.bind (run row34449Orientation.signs 8 0x6120608721868093706286a1608190515041)) = box34449_6_gram36_run8 := by decide +kernel

private def box34449_6_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram36_run8.bind (run row34449Orientation.signs 1 0x6120))).map Grid.toRows)
private def box34449_6_gram36_run16 : Option (Grid 11) := box34449_6_gram36_run16Rows.map Grid.ofRows
private theorem box34449_6_gram36_run16_eq : (box34449_6_gram36_run8.bind (run row34449Orientation.signs 1 0x6120)) = box34449_6_gram36_run16 := by decide +kernel

private theorem box34449_6_gram36_run : box34449_6_gram32_right.bind (run row34449Orientation.signs 17 0x6120608721868093706286a1608190515041a195809390435491a981945190419431) = box34449_6_gram36_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x6120608721868093706286a1608190515041a195809390435491a981945190419431 box34449_6_gram36_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x6120608721868093706286a1608190515041 box34449_6_gram36_run8_eq (box34449_6_gram36_run16_eq))

def box34449_6_gram36 : Tree 11 := .close 17 0x6120608721868093706286a1608190515041a195809390435491a981945190419431
private theorem box34449_6_gram36_checked : box34449_6_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram36_run (by decide +kernel)

def box34449_6_gram32 : Tree 11 := .split 4 0x8573827376818793 1 9 (117599085513735) box34449_6_gram33 box34449_6_gram36
private theorem box34449_6_gram32_checked : box34449_6_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram32_run box34449_6_gram32_left_eq box34449_6_gram32_right_eq box34449_6_gram33_checked box34449_6_gram36_checked

def box34449_6_gram30 : Tree 11 := .split 4 0xa195a981a1959341 3 9 (-115303669194538) box34449_6_gram31 box34449_6_gram32
private theorem box34449_6_gram30_checked : box34449_6_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram30_run box34449_6_gram30_left_eq box34449_6_gram30_right_eq box34449_6_gram31_checked box34449_6_gram32_checked

private def box34449_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram29_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_6_gram37_run0 : Option (Grid 11) := box34449_6_gram37_run0Rows.map Grid.ofRows
private theorem box34449_6_gram37_run0_eq : (box34449_6_gram29_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_6_gram37_run0 := by decide +kernel

private theorem box34449_6_gram37_run : box34449_6_gram29_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_6_gram37_run0 :=
  box34449_6_gram37_run0_eq

def box34449_6_gram37 : Tree 11 := .close 1 0x9031
private theorem box34449_6_gram37_checked : box34449_6_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram37_run (by decide +kernel)

def box34449_6_gram29 : Tree 11 := .split 0 0x0 1 9 (139729112084260) box34449_6_gram30 box34449_6_gram37
private theorem box34449_6_gram29_checked : box34449_6_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram29_run box34449_6_gram29_left_eq box34449_6_gram29_right_eq box34449_6_gram30_checked box34449_6_gram37_checked

private def box34449_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram28_right.bind (run row34449Orientation.signs 5 0x50735297759392739073))).map Grid.toRows)
private def box34449_6_gram38_run0 : Option (Grid 11) := box34449_6_gram38_run0Rows.map Grid.ofRows
private theorem box34449_6_gram38_run0_eq : (box34449_6_gram28_right.bind (run row34449Orientation.signs 5 0x50735297759392739073)) = box34449_6_gram38_run0 := by decide +kernel

private theorem box34449_6_gram38_run : box34449_6_gram28_right.bind (run row34449Orientation.signs 5 0x50735297759392739073) = box34449_6_gram38_run0 :=
  box34449_6_gram38_run0_eq

private def box34449_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram38_run0 0 0 1 9 (146347924167765) false).map Grid.toRows)
private def box34449_6_gram38_left : Option (Grid 11) := box34449_6_gram38_leftRows.map Grid.ofRows
private theorem box34449_6_gram38_left_eq : splitChild? row34449Orientation.signs box34449_6_gram38_run0 0 0 1 9 (146347924167765) false = box34449_6_gram38_left := by decide +kernel

private def box34449_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram38_run0 0 0 1 9 (146347924167765) true).map Grid.toRows)
private def box34449_6_gram38_right : Option (Grid 11) := box34449_6_gram38_rightRows.map Grid.ofRows
private theorem box34449_6_gram38_right_eq : splitChild? row34449Orientation.signs box34449_6_gram38_run0 0 0 1 9 (146347924167765) true = box34449_6_gram38_right := by decide +kernel

private def box34449_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram38_left.bind (run row34449Orientation.signs 1 0x9051))).map Grid.toRows)
private def box34449_6_gram39_run0 : Option (Grid 11) := box34449_6_gram39_run0Rows.map Grid.ofRows
private theorem box34449_6_gram39_run0_eq : (box34449_6_gram38_left.bind (run row34449Orientation.signs 1 0x9051)) = box34449_6_gram39_run0 := by decide +kernel

private theorem box34449_6_gram39_run : box34449_6_gram38_left.bind (run row34449Orientation.signs 1 0x9051) = box34449_6_gram39_run0 :=
  box34449_6_gram39_run0_eq

private def box34449_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram39_run0 0 0 3 9 (-37036779522753) false).map Grid.toRows)
private def box34449_6_gram39_left : Option (Grid 11) := box34449_6_gram39_leftRows.map Grid.ofRows
private theorem box34449_6_gram39_left_eq : splitChild? row34449Orientation.signs box34449_6_gram39_run0 0 0 3 9 (-37036779522753) false = box34449_6_gram39_left := by decide +kernel

private def box34449_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram39_run0 0 0 3 9 (-37036779522753) true).map Grid.toRows)
private def box34449_6_gram39_right : Option (Grid 11) := box34449_6_gram39_rightRows.map Grid.ofRows
private theorem box34449_6_gram39_right_eq : splitChild? row34449Orientation.signs box34449_6_gram39_run0 0 0 3 9 (-37036779522753) true = box34449_6_gram39_right := by decide +kernel

private def box34449_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram39_left.bind (run row34449Orientation.signs 1 0x8793))).map Grid.toRows)
private def box34449_6_gram40_run0 : Option (Grid 11) := box34449_6_gram40_run0Rows.map Grid.ofRows
private theorem box34449_6_gram40_run0_eq : (box34449_6_gram39_left.bind (run row34449Orientation.signs 1 0x8793)) = box34449_6_gram40_run0 := by decide +kernel

private theorem box34449_6_gram40_run : box34449_6_gram39_left.bind (run row34449Orientation.signs 1 0x8793) = box34449_6_gram40_run0 :=
  box34449_6_gram40_run0_eq

private def box34449_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram40_run0 0 0 1 9 (120908491555488) false).map Grid.toRows)
private def box34449_6_gram40_left : Option (Grid 11) := box34449_6_gram40_leftRows.map Grid.ofRows
private theorem box34449_6_gram40_left_eq : splitChild? row34449Orientation.signs box34449_6_gram40_run0 0 0 1 9 (120908491555488) false = box34449_6_gram40_left := by decide +kernel

private def box34449_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram40_run0 0 0 1 9 (120908491555488) true).map Grid.toRows)
private def box34449_6_gram40_right : Option (Grid 11) := box34449_6_gram40_rightRows.map Grid.ofRows
private theorem box34449_6_gram40_right_eq : splitChild? row34449Orientation.signs box34449_6_gram40_run0 0 0 1 9 (120908491555488) true = box34449_6_gram40_right := by decide +kernel

private def box34449_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram40_left.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a195927390737032a981768190313290719590419431))).map Grid.toRows)
private def box34449_6_gram41_run0 : Option (Grid 11) := box34449_6_gram41_run0Rows.map Grid.ofRows
private theorem box34449_6_gram41_run0_eq : (box34449_6_gram40_left.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a195927390737032a981768190313290719590419431)) = box34449_6_gram41_run0 := by decide +kernel

private def box34449_6_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram41_run0.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a19592739073))).map Grid.toRows)
private def box34449_6_gram41_run8 : Option (Grid 11) := box34449_6_gram41_run8Rows.map Grid.ofRows
private theorem box34449_6_gram41_run8_eq : (box34449_6_gram41_run0.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a19592739073)) = box34449_6_gram41_run8 := by decide +kernel

private def box34449_6_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram41_run8.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195))).map Grid.toRows)
private def box34449_6_gram41_run16 : Option (Grid 11) := box34449_6_gram41_run16Rows.map Grid.ofRows
private theorem box34449_6_gram41_run16_eq : (box34449_6_gram41_run8.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195)) = box34449_6_gram41_run16 := by decide +kernel

private def box34449_6_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram41_run16.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398))).map Grid.toRows)
private def box34449_6_gram41_run24 : Option (Grid 11) := box34449_6_gram41_run24Rows.map Grid.ofRows
private theorem box34449_6_gram41_run24_eq : (box34449_6_gram41_run16.bind (run row34449Orientation.signs 8 0xa783a392a762a291a981a261a921a398)) = box34449_6_gram41_run24 := by decide +kernel

private theorem box34449_6_gram41_run : box34449_6_gram40_left.bind (run row34449Orientation.signs 32 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a195927390737032a981768190313290719590419431) = box34449_6_gram41_run24 :=
  run_from_eq row34449Orientation.signs 8 24 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a195927390737032a981768190313290719590419431 box34449_6_gram41_run0_eq (run_from_eq row34449Orientation.signs 8 16 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a19592739073 box34449_6_gram41_run8_eq (run_from_eq row34449Orientation.signs 8 8 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195 box34449_6_gram41_run16_eq (box34449_6_gram41_run24_eq)))

def box34449_6_gram41 : Tree 11 := .close 32 0xa783a392a762a291a981a261a921a398a195a92121309273a26132902130a195927390737032a9813290a195927390737032a981768190313290719590419431
private theorem box34449_6_gram41_checked : box34449_6_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram41_run (by decide +kernel)

private def box34449_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram40_right.bind (run row34449Orientation.signs 8 0x80738072706287327681608182612130321082a621868093827386a1a2613270a19570545491a9819431))).map Grid.toRows)
private def box34449_6_gram42_run0 : Option (Grid 11) := box34449_6_gram42_run0Rows.map Grid.ofRows
private theorem box34449_6_gram42_run0_eq : (box34449_6_gram40_right.bind (run row34449Orientation.signs 8 0x80738072706287327681608182612130321082a621868093827386a1a2613270a19570545491a9819431)) = box34449_6_gram42_run0 := by decide +kernel

private def box34449_6_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram42_run0.bind (run row34449Orientation.signs 8 0x80738072706287327681608182612130321082a6218680938273))).map Grid.toRows)
private def box34449_6_gram42_run8 : Option (Grid 11) := box34449_6_gram42_run8Rows.map Grid.ofRows
private theorem box34449_6_gram42_run8_eq : (box34449_6_gram42_run0.bind (run row34449Orientation.signs 8 0x80738072706287327681608182612130321082a6218680938273)) = box34449_6_gram42_run8 := by decide +kernel

private def box34449_6_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram42_run8.bind (run row34449Orientation.signs 5 0x80738072706287327681))).map Grid.toRows)
private def box34449_6_gram42_run16 : Option (Grid 11) := box34449_6_gram42_run16Rows.map Grid.ofRows
private theorem box34449_6_gram42_run16_eq : (box34449_6_gram42_run8.bind (run row34449Orientation.signs 5 0x80738072706287327681)) = box34449_6_gram42_run16 := by decide +kernel

private theorem box34449_6_gram42_run : box34449_6_gram40_right.bind (run row34449Orientation.signs 21 0x80738072706287327681608182612130321082a621868093827386a1a2613270a19570545491a9819431) = box34449_6_gram42_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x80738072706287327681608182612130321082a621868093827386a1a2613270a19570545491a9819431 box34449_6_gram42_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x80738072706287327681608182612130321082a6218680938273 box34449_6_gram42_run8_eq (box34449_6_gram42_run16_eq))

def box34449_6_gram42 : Tree 11 := .close 21 0x80738072706287327681608182612130321082a621868093827386a1a2613270a19570545491a9819431
private theorem box34449_6_gram42_checked : box34449_6_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram42_run (by decide +kernel)

def box34449_6_gram40 : Tree 11 := .split 1 0x8793 1 9 (120908491555488) box34449_6_gram41 box34449_6_gram42
private theorem box34449_6_gram40_checked : box34449_6_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram40_run box34449_6_gram40_left_eq box34449_6_gram40_right_eq box34449_6_gram41_checked box34449_6_gram42_checked

private def box34449_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram39_right.bind (run row34449Orientation.signs 8 0xa195a162a9329132a261a25121303210a1652193927352736571329071957593927390739031))).map Grid.toRows)
private def box34449_6_gram43_run0 : Option (Grid 11) := box34449_6_gram43_run0Rows.map Grid.ofRows
private theorem box34449_6_gram43_run0_eq : (box34449_6_gram39_right.bind (run row34449Orientation.signs 8 0xa195a162a9329132a261a25121303210a1652193927352736571329071957593927390739031)) = box34449_6_gram43_run0 := by decide +kernel

private def box34449_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram43_run0.bind (run row34449Orientation.signs 8 0xa195a162a9329132a261a25121303210a16521939273))).map Grid.toRows)
private def box34449_6_gram43_run8 : Option (Grid 11) := box34449_6_gram43_run8Rows.map Grid.ofRows
private theorem box34449_6_gram43_run8_eq : (box34449_6_gram43_run0.bind (run row34449Orientation.signs 8 0xa195a162a9329132a261a25121303210a16521939273)) = box34449_6_gram43_run8 := by decide +kernel

private def box34449_6_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram43_run8.bind (run row34449Orientation.signs 3 0xa195a162a932))).map Grid.toRows)
private def box34449_6_gram43_run16 : Option (Grid 11) := box34449_6_gram43_run16Rows.map Grid.ofRows
private theorem box34449_6_gram43_run16_eq : (box34449_6_gram43_run8.bind (run row34449Orientation.signs 3 0xa195a162a932)) = box34449_6_gram43_run16 := by decide +kernel

private theorem box34449_6_gram43_run : box34449_6_gram39_right.bind (run row34449Orientation.signs 19 0xa195a162a9329132a261a25121303210a1652193927352736571329071957593927390739031) = box34449_6_gram43_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0xa195a162a9329132a261a25121303210a1652193927352736571329071957593927390739031 box34449_6_gram43_run0_eq (run_from_eq row34449Orientation.signs 8 3 0xa195a162a9329132a261a25121303210a16521939273 box34449_6_gram43_run8_eq (box34449_6_gram43_run16_eq))

def box34449_6_gram43 : Tree 11 := .close 19 0xa195a162a9329132a261a25121303210a1652193927352736571329071957593927390739031
private theorem box34449_6_gram43_checked : box34449_6_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram43_run (by decide +kernel)

def box34449_6_gram39 : Tree 11 := .split 1 0x9051 3 9 (-37036779522753) box34449_6_gram40 box34449_6_gram43
private theorem box34449_6_gram39_checked : box34449_6_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box34449_6_gram39_run box34449_6_gram39_left_eq box34449_6_gram39_right_eq box34449_6_gram40_checked box34449_6_gram43_checked

private def box34449_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram38_right.bind (run row34449Orientation.signs 7 0xa195a981a951a1955491a9819451))).map Grid.toRows)
private def box34449_6_gram44_run0 : Option (Grid 11) := box34449_6_gram44_run0Rows.map Grid.ofRows
private theorem box34449_6_gram44_run0_eq : (box34449_6_gram38_right.bind (run row34449Orientation.signs 7 0xa195a981a951a1955491a9819451)) = box34449_6_gram44_run0 := by decide +kernel

private theorem box34449_6_gram44_run : box34449_6_gram38_right.bind (run row34449Orientation.signs 7 0xa195a981a951a1955491a9819451) = box34449_6_gram44_run0 :=
  box34449_6_gram44_run0_eq

private def box34449_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram44_run0 0 0 3 9 (-37036779522753) false).map Grid.toRows)
private def box34449_6_gram44_left : Option (Grid 11) := box34449_6_gram44_leftRows.map Grid.ofRows
private theorem box34449_6_gram44_left_eq : splitChild? row34449Orientation.signs box34449_6_gram44_run0 0 0 3 9 (-37036779522753) false = box34449_6_gram44_left := by decide +kernel

private def box34449_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_6_gram44_run0 0 0 3 9 (-37036779522753) true).map Grid.toRows)
private def box34449_6_gram44_right : Option (Grid 11) := box34449_6_gram44_rightRows.map Grid.ofRows
private theorem box34449_6_gram44_right_eq : splitChild? row34449Orientation.signs box34449_6_gram44_run0 0 0 3 9 (-37036779522753) true = box34449_6_gram44_right := by decide +kernel

private def box34449_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram44_left.bind (run row34449Orientation.signs 8 0x607276816081705487938093904386a1549190419431))).map Grid.toRows)
private def box34449_6_gram45_run0 : Option (Grid 11) := box34449_6_gram45_run0Rows.map Grid.ofRows
private theorem box34449_6_gram45_run0_eq : (box34449_6_gram44_left.bind (run row34449Orientation.signs 8 0x607276816081705487938093904386a1549190419431)) = box34449_6_gram45_run0 := by decide +kernel

private def box34449_6_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram45_run0.bind (run row34449Orientation.signs 3 0x607276816081))).map Grid.toRows)
private def box34449_6_gram45_run8 : Option (Grid 11) := box34449_6_gram45_run8Rows.map Grid.ofRows
private theorem box34449_6_gram45_run8_eq : (box34449_6_gram45_run0.bind (run row34449Orientation.signs 3 0x607276816081)) = box34449_6_gram45_run8 := by decide +kernel

private theorem box34449_6_gram45_run : box34449_6_gram44_left.bind (run row34449Orientation.signs 11 0x607276816081705487938093904386a1549190419431) = box34449_6_gram45_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x607276816081705487938093904386a1549190419431 box34449_6_gram45_run0_eq (box34449_6_gram45_run8_eq)

def box34449_6_gram45 : Tree 11 := .close 11 0x607276816081705487938093904386a1549190419431
private theorem box34449_6_gram45_checked : box34449_6_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box34449_6_gram45_run (by decide +kernel)

private def box34449_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram44_right.bind (run row34449Orientation.signs 8 0x706476939683967360727032768132707640634071406310967470646072703286a176813270a1957154705487937593945386a1a951))).map Grid.toRows)
private def box34449_6_gram46_run0 : Option (Grid 11) := box34449_6_gram46_run0Rows.map Grid.ofRows
private theorem box34449_6_gram46_run0_eq : (box34449_6_gram44_right.bind (run row34449Orientation.signs 8 0x706476939683967360727032768132707640634071406310967470646072703286a176813270a1957154705487937593945386a1a951)) = box34449_6_gram46_run0 := by decide +kernel

private def box34449_6_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram46_run0.bind (run row34449Orientation.signs 8 0x706476939683967360727032768132707640634071406310967470646072703286a176813270))).map Grid.toRows)
private def box34449_6_gram46_run8 : Option (Grid 11) := box34449_6_gram46_run8Rows.map Grid.ofRows
private theorem box34449_6_gram46_run8_eq : (box34449_6_gram46_run0.bind (run row34449Orientation.signs 8 0x706476939683967360727032768132707640634071406310967470646072703286a176813270)) = box34449_6_gram46_run8 := by decide +kernel

private def box34449_6_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram46_run8.bind (run row34449Orientation.signs 8 0x70647693968396736072703276813270764063407140))).map Grid.toRows)
private def box34449_6_gram46_run16 : Option (Grid 11) := box34449_6_gram46_run16Rows.map Grid.ofRows
private theorem box34449_6_gram46_run16_eq : (box34449_6_gram46_run8.bind (run row34449Orientation.signs 8 0x70647693968396736072703276813270764063407140)) = box34449_6_gram46_run16 := by decide +kernel

private def box34449_6_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_6_gram46_run16.bind (run row34449Orientation.signs 3 0x706476939683))).map Grid.toRows)
private def box34449_6_gram46_run24 : Option (Grid 11) := box34449_6_gram46_run24Rows.map Grid.ofRows
private theorem box34449_6_gram46_run24_eq : (box34449_6_gram46_run16.bind (run row34449Orientation.signs 3 0x706476939683)) = box34449_6_gram46_run24 := by decide +kernel

private theorem box34449_6_gram46_run : box34449_6_gram44_right.bind (run row34449Orientation.signs 27 0x706476939683967360727032768132707640634071406310967470646072703286a176813270a1957154705487937593945386a1a951) = box34449_6_gram46_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x706476939683967360727032768132707640634071406310967470646072703286a176813270a1957154705487937593945386a1a951 box34449_6_gram46_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x706476939683967360727032768132707640634071406310967470646072703286a176813270 box34449_6_gram46_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x70647693968396736072703276813270764063407140 box34449_6_gram46_run16_eq (box34449_6_gram46_run24_eq)))

def box34449_6_gram46 : Tree 11 := .close 27 0x706476939683967360727032768132707640634071406310967470646072703286a176813270a1957154705487937593945386a1a951
private theorem box34449_6_gram46_checked : box34449_6_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box34449_6_gram46_run (by decide +kernel)

def box34449_6_gram44 : Tree 11 := .split 7 0xa195a981a951a1955491a9819451 3 9 (-37036779522753) box34449_6_gram45 box34449_6_gram46
private theorem box34449_6_gram44_checked : box34449_6_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram44_run box34449_6_gram44_left_eq box34449_6_gram44_right_eq box34449_6_gram45_checked box34449_6_gram46_checked

def box34449_6_gram38 : Tree 11 := .split 5 0x50735297759392739073 1 9 (146347924167765) box34449_6_gram39 box34449_6_gram44
private theorem box34449_6_gram38_checked : box34449_6_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram38_run box34449_6_gram38_left_eq box34449_6_gram38_right_eq box34449_6_gram39_checked box34449_6_gram44_checked

def box34449_6_gram28 : Tree 11 := .split 0 0x0 3 9 (-80362230551402) box34449_6_gram29 box34449_6_gram38
private theorem box34449_6_gram28_checked : box34449_6_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_6_gram28_run box34449_6_gram28_left_eq box34449_6_gram28_right_eq box34449_6_gram29_checked box34449_6_gram38_checked

def box34449_6_gram0 : Tree 11 := .split 9 0x703232102130321021303210604121303210 1 9 (95469058943211) box34449_6_gram1 box34449_6_gram28
private theorem box34449_6_gram0_checked : box34449_6_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_6_start = true :=
  Tree.checkToFrom_split_eq box34449_6_gram0_run box34449_6_gram0_left_eq box34449_6_gram0_right_eq box34449_6_gram1_checked box34449_6_gram28_checked

def box34449_6 : CoherenceTree 11 := .box box34449_6_gram0

theorem box34449_6_checked : box34449_6.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box34449_6_gram0)
    box34449_6_start_eq box34449_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
