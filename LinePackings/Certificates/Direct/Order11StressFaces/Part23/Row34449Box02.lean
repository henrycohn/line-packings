module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
private def box34449_2_start : Option (Grid 11) := box34449_2_startRows.map Grid.ofRows
private theorem box34449_2_start_eq : (some (angleStart row34449Pattern row34449Cuts (195077464062342, 195507329128337))) = box34449_2_start := by decide +kernel

private def box34449_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_start.bind (run row34449Orientation.signs 8 0x703221303210a1657043604121303210))).map Grid.toRows)
private def box34449_2_gram0_run0 : Option (Grid 11) := box34449_2_gram0_run0Rows.map Grid.ofRows
private theorem box34449_2_gram0_run0_eq : (box34449_2_start.bind (run row34449Orientation.signs 8 0x703221303210a1657043604121303210)) = box34449_2_gram0_run0 := by decide +kernel

private theorem box34449_2_gram0_run : box34449_2_start.bind (run row34449Orientation.signs 8 0x703221303210a1657043604121303210) = box34449_2_gram0_run0 :=
  box34449_2_gram0_run0_eq

private def box34449_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram0_run0 0 0 1 9 (92215466141150) false).map Grid.toRows)
private def box34449_2_gram0_left : Option (Grid 11) := box34449_2_gram0_leftRows.map Grid.ofRows
private theorem box34449_2_gram0_left_eq : splitChild? row34449Orientation.signs box34449_2_gram0_run0 0 0 1 9 (92215466141150) false = box34449_2_gram0_left := by decide +kernel

private def box34449_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram0_run0 0 0 1 9 (92215466141150) true).map Grid.toRows)
private def box34449_2_gram0_right : Option (Grid 11) := box34449_2_gram0_rightRows.map Grid.ofRows
private theorem box34449_2_gram0_right_eq : splitChild? row34449Orientation.signs box34449_2_gram0_run0 0 0 1 9 (92215466141150) true = box34449_2_gram0_right := by decide +kernel

private theorem box34449_2_gram1_run : box34449_2_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_2_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_2_gram0_left

private def box34449_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram0_left 0 0 3 9 (-92215466141151) false).map Grid.toRows)
private def box34449_2_gram1_left : Option (Grid 11) := box34449_2_gram1_leftRows.map Grid.ofRows
private theorem box34449_2_gram1_left_eq : splitChild? row34449Orientation.signs box34449_2_gram0_left 0 0 3 9 (-92215466141151) false = box34449_2_gram1_left := by decide +kernel

private def box34449_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram0_left 0 0 3 9 (-92215466141151) true).map Grid.toRows)
private def box34449_2_gram1_right : Option (Grid 11) := box34449_2_gram1_rightRows.map Grid.ofRows
private theorem box34449_2_gram1_right_eq : splitChild? row34449Orientation.signs box34449_2_gram0_left 0 0 3 9 (-92215466141151) true = box34449_2_gram1_right := by decide +kernel

private def box34449_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_2_gram2_run0 : Option (Grid 11) := box34449_2_gram2_run0Rows.map Grid.ofRows
private theorem box34449_2_gram2_run0_eq : (box34449_2_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_2_gram2_run0 := by decide +kernel

private theorem box34449_2_gram2_run : box34449_2_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_2_gram2_run0 :=
  box34449_2_gram2_run0_eq

private def box34449_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram2_run0 0 0 1 9 (40569534647557) false).map Grid.toRows)
private def box34449_2_gram2_left : Option (Grid 11) := box34449_2_gram2_leftRows.map Grid.ofRows
private theorem box34449_2_gram2_left_eq : splitChild? row34449Orientation.signs box34449_2_gram2_run0 0 0 1 9 (40569534647557) false = box34449_2_gram2_left := by decide +kernel

private def box34449_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram2_run0 0 0 1 9 (40569534647557) true).map Grid.toRows)
private def box34449_2_gram2_right : Option (Grid 11) := box34449_2_gram2_rightRows.map Grid.ofRows
private theorem box34449_2_gram2_right_eq : splitChild? row34449Orientation.signs box34449_2_gram2_run0 0 0 1 9 (40569534647557) true = box34449_2_gram2_right := by decide +kernel

private theorem box34449_2_gram3_run : box34449_2_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_2_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_2_gram2_left

private def box34449_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram2_left 0 0 3 9 (-143861397634744) false).map Grid.toRows)
private def box34449_2_gram3_left : Option (Grid 11) := box34449_2_gram3_leftRows.map Grid.ofRows
private theorem box34449_2_gram3_left_eq : splitChild? row34449Orientation.signs box34449_2_gram2_left 0 0 3 9 (-143861397634744) false = box34449_2_gram3_left := by decide +kernel

private def box34449_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram2_left 0 0 3 9 (-143861397634744) true).map Grid.toRows)
private def box34449_2_gram3_right : Option (Grid 11) := box34449_2_gram3_rightRows.map Grid.ofRows
private theorem box34449_2_gram3_right_eq : splitChild? row34449Orientation.signs box34449_2_gram2_left 0 0 3 9 (-143861397634744) true = box34449_2_gram3_right := by decide +kernel

private def box34449_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram3_left.bind (run row34449Orientation.signs 8 0x32103298219882a6a27392738273a75386436372849176813270a3987398938787939473714370437398a79587937593a953))).map Grid.toRows)
private def box34449_2_gram4_run0 : Option (Grid 11) := box34449_2_gram4_run0Rows.map Grid.ofRows
private theorem box34449_2_gram4_run0_eq : (box34449_2_gram3_left.bind (run row34449Orientation.signs 8 0x32103298219882a6a27392738273a75386436372849176813270a3987398938787939473714370437398a79587937593a953)) = box34449_2_gram4_run0 := by decide +kernel

private def box34449_2_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram4_run0.bind (run row34449Orientation.signs 8 0x32103298219882a6a27392738273a75386436372849176813270a398739893878793))).map Grid.toRows)
private def box34449_2_gram4_run8 : Option (Grid 11) := box34449_2_gram4_run8Rows.map Grid.ofRows
private theorem box34449_2_gram4_run8_eq : (box34449_2_gram4_run0.bind (run row34449Orientation.signs 8 0x32103298219882a6a27392738273a75386436372849176813270a398739893878793)) = box34449_2_gram4_run8 := by decide +kernel

private def box34449_2_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram4_run8.bind (run row34449Orientation.signs 8 0x32103298219882a6a27392738273a7538643))).map Grid.toRows)
private def box34449_2_gram4_run16 : Option (Grid 11) := box34449_2_gram4_run16Rows.map Grid.ofRows
private theorem box34449_2_gram4_run16_eq : (box34449_2_gram4_run8.bind (run row34449Orientation.signs 8 0x32103298219882a6a27392738273a7538643)) = box34449_2_gram4_run16 := by decide +kernel

private def box34449_2_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram4_run16.bind (run row34449Orientation.signs 1 0x3210))).map Grid.toRows)
private def box34449_2_gram4_run24 : Option (Grid 11) := box34449_2_gram4_run24Rows.map Grid.ofRows
private theorem box34449_2_gram4_run24_eq : (box34449_2_gram4_run16.bind (run row34449Orientation.signs 1 0x3210)) = box34449_2_gram4_run24 := by decide +kernel

private theorem box34449_2_gram4_run : box34449_2_gram3_left.bind (run row34449Orientation.signs 25 0x32103298219882a6a27392738273a75386436372849176813270a3987398938787939473714370437398a79587937593a953) = box34449_2_gram4_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x32103298219882a6a27392738273a75386436372849176813270a3987398938787939473714370437398a79587937593a953 box34449_2_gram4_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x32103298219882a6a27392738273a75386436372849176813270a398739893878793 box34449_2_gram4_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x32103298219882a6a27392738273a7538643 box34449_2_gram4_run16_eq (box34449_2_gram4_run24_eq)))

def box34449_2_gram4 : Tree 11 := .close 25 0x32103298219882a6a27392738273a75386436372849176813270a3987398938787939473714370437398a79587937593a953
private theorem box34449_2_gram4_checked : box34449_2_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram4_run (by decide +kernel)

private def box34449_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram3_right.bind (run row34449Orientation.signs 8 0x8691964096747093768190319051504171948793504354919431))).map Grid.toRows)
private def box34449_2_gram5_run0 : Option (Grid 11) := box34449_2_gram5_run0Rows.map Grid.ofRows
private theorem box34449_2_gram5_run0_eq : (box34449_2_gram3_right.bind (run row34449Orientation.signs 8 0x8691964096747093768190319051504171948793504354919431)) = box34449_2_gram5_run0 := by decide +kernel

private def box34449_2_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram5_run0.bind (run row34449Orientation.signs 5 0x86919640967470937681))).map Grid.toRows)
private def box34449_2_gram5_run8 : Option (Grid 11) := box34449_2_gram5_run8Rows.map Grid.ofRows
private theorem box34449_2_gram5_run8_eq : (box34449_2_gram5_run0.bind (run row34449Orientation.signs 5 0x86919640967470937681)) = box34449_2_gram5_run8 := by decide +kernel

private theorem box34449_2_gram5_run : box34449_2_gram3_right.bind (run row34449Orientation.signs 13 0x8691964096747093768190319051504171948793504354919431) = box34449_2_gram5_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x8691964096747093768190319051504171948793504354919431 box34449_2_gram5_run0_eq (box34449_2_gram5_run8_eq)

private def box34449_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram5_run8 0 0 1 9 (14746568900760) false).map Grid.toRows)
private def box34449_2_gram5_left : Option (Grid 11) := box34449_2_gram5_leftRows.map Grid.ofRows
private theorem box34449_2_gram5_left_eq : splitChild? row34449Orientation.signs box34449_2_gram5_run8 0 0 1 9 (14746568900760) false = box34449_2_gram5_left := by decide +kernel

private def box34449_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram5_run8 0 0 1 9 (14746568900760) true).map Grid.toRows)
private def box34449_2_gram5_right : Option (Grid 11) := box34449_2_gram5_rightRows.map Grid.ofRows
private theorem box34449_2_gram5_right_eq : splitChild? row34449Orientation.signs box34449_2_gram5_run8 0 0 1 9 (14746568900760) true = box34449_2_gram5_right := by decide +kernel

private def box34449_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram5_left.bind (run row34449Orientation.signs 8 0x9761764071949674607270627691968196419431))).map Grid.toRows)
private def box34449_2_gram6_run0 : Option (Grid 11) := box34449_2_gram6_run0Rows.map Grid.ofRows
private theorem box34449_2_gram6_run0_eq : (box34449_2_gram5_left.bind (run row34449Orientation.signs 8 0x9761764071949674607270627691968196419431)) = box34449_2_gram6_run0 := by decide +kernel

private def box34449_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram6_run0.bind (run row34449Orientation.signs 2 0x97617640))).map Grid.toRows)
private def box34449_2_gram6_run8 : Option (Grid 11) := box34449_2_gram6_run8Rows.map Grid.ofRows
private theorem box34449_2_gram6_run8_eq : (box34449_2_gram6_run0.bind (run row34449Orientation.signs 2 0x97617640)) = box34449_2_gram6_run8 := by decide +kernel

private theorem box34449_2_gram6_run : box34449_2_gram5_left.bind (run row34449Orientation.signs 10 0x9761764071949674607270627691968196419431) = box34449_2_gram6_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9761764071949674607270627691968196419431 box34449_2_gram6_run0_eq (box34449_2_gram6_run8_eq)

def box34449_2_gram6 : Tree 11 := .close 10 0x9761764071949674607270627691968196419431
private theorem box34449_2_gram6_checked : box34449_2_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram6_run (by decide +kernel)

private def box34449_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram5_right.bind (run row34449Orientation.signs 8 0x96707620607470649073607270627691968196419431))).map Grid.toRows)
private def box34449_2_gram7_run0 : Option (Grid 11) := box34449_2_gram7_run0Rows.map Grid.ofRows
private theorem box34449_2_gram7_run0_eq : (box34449_2_gram5_right.bind (run row34449Orientation.signs 8 0x96707620607470649073607270627691968196419431)) = box34449_2_gram7_run0 := by decide +kernel

private def box34449_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram7_run0.bind (run row34449Orientation.signs 3 0x967076206074))).map Grid.toRows)
private def box34449_2_gram7_run8 : Option (Grid 11) := box34449_2_gram7_run8Rows.map Grid.ofRows
private theorem box34449_2_gram7_run8_eq : (box34449_2_gram7_run0.bind (run row34449Orientation.signs 3 0x967076206074)) = box34449_2_gram7_run8 := by decide +kernel

private theorem box34449_2_gram7_run : box34449_2_gram5_right.bind (run row34449Orientation.signs 11 0x96707620607470649073607270627691968196419431) = box34449_2_gram7_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x96707620607470649073607270627691968196419431 box34449_2_gram7_run0_eq (box34449_2_gram7_run8_eq)

def box34449_2_gram7 : Tree 11 := .close 11 0x96707620607470649073607270627691968196419431
private theorem box34449_2_gram7_checked : box34449_2_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram7_run (by decide +kernel)

def box34449_2_gram5 : Tree 11 := .split 13 0x8691964096747093768190319051504171948793504354919431 1 9 (14746568900760) box34449_2_gram6 box34449_2_gram7
private theorem box34449_2_gram5_checked : box34449_2_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram5_run box34449_2_gram5_left_eq box34449_2_gram5_right_eq box34449_2_gram6_checked box34449_2_gram7_checked

def box34449_2_gram3 : Tree 11 := .split 0 0x0 3 9 (-143861397634744) box34449_2_gram4 box34449_2_gram5
private theorem box34449_2_gram3_checked : box34449_2_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_2_gram3_run box34449_2_gram3_left_eq box34449_2_gram3_right_eq box34449_2_gram4_checked box34449_2_gram5_checked

private def box34449_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_2_gram8_run0 : Option (Grid 11) := box34449_2_gram8_run0Rows.map Grid.ofRows
private theorem box34449_2_gram8_run0_eq : (box34449_2_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_2_gram8_run0 := by decide +kernel

private theorem box34449_2_gram8_run : box34449_2_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_2_gram8_run0 :=
  box34449_2_gram8_run0_eq

private def box34449_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram8_run0 0 0 3 9 (-139757470371269) false).map Grid.toRows)
private def box34449_2_gram8_left : Option (Grid 11) := box34449_2_gram8_leftRows.map Grid.ofRows
private theorem box34449_2_gram8_left_eq : splitChild? row34449Orientation.signs box34449_2_gram8_run0 0 0 3 9 (-139757470371269) false = box34449_2_gram8_left := by decide +kernel

private def box34449_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram8_run0 0 0 3 9 (-139757470371269) true).map Grid.toRows)
private def box34449_2_gram8_right : Option (Grid 11) := box34449_2_gram8_rightRows.map Grid.ofRows
private theorem box34449_2_gram8_right_eq : splitChild? row34449Orientation.signs box34449_2_gram8_run0 0 0 3 9 (-139757470371269) true = box34449_2_gram8_right := by decide +kernel

private def box34449_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram8_left.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a398739893878793947371437043608173988793759380939083a95390419431))).map Grid.toRows)
private def box34449_2_gram9_run0 : Option (Grid 11) := box34449_2_gram9_run0Rows.map Grid.ofRows
private theorem box34449_2_gram9_run0_eq : (box34449_2_gram8_left.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a398739893878793947371437043608173988793759380939083a95390419431)) = box34449_2_gram9_run0 := by decide +kernel

private def box34449_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram9_run0.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a3987398938787939473714370436081))).map Grid.toRows)
private def box34449_2_gram9_run8 : Option (Grid 11) := box34449_2_gram9_run8Rows.map Grid.ofRows
private theorem box34449_2_gram9_run8_eq : (box34449_2_gram9_run0.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a3987398938787939473714370436081)) = box34449_2_gram9_run8 := by decide +kernel

private def box34449_2_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram9_run8.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798))).map Grid.toRows)
private def box34449_2_gram9_run16 : Option (Grid 11) := box34449_2_gram9_run16Rows.map Grid.ofRows
private theorem box34449_2_gram9_run16_eq : (box34449_2_gram9_run8.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798)) = box34449_2_gram9_run16 := by decide +kernel

private def box34449_2_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram9_run16.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a753))).map Grid.toRows)
private def box34449_2_gram9_run24 : Option (Grid 11) := box34449_2_gram9_run24Rows.map Grid.ofRows
private theorem box34449_2_gram9_run24_eq : (box34449_2_gram9_run16.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a753)) = box34449_2_gram9_run24 := by decide +kernel

private def box34449_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram9_run24.bind (run row34449Orientation.signs 1 0x2087))).map Grid.toRows)
private def box34449_2_gram9_run32 : Option (Grid 11) := box34449_2_gram9_run32Rows.map Grid.ofRows
private theorem box34449_2_gram9_run32_eq : (box34449_2_gram9_run24.bind (run row34449Orientation.signs 1 0x2087)) = box34449_2_gram9_run32 := by decide +kernel

private theorem box34449_2_gram9_run : box34449_2_gram8_left.bind (run row34449Orientation.signs 33 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a398739893878793947371437043608173988793759380939083a95390419431) = box34449_2_gram9_run32 :=
  run_from_eq row34449Orientation.signs 8 25 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a398739893878793947371437043608173988793759380939083a95390419431 box34449_2_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 17 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a3987398938787939473714370436081 box34449_2_gram9_run8_eq (run_from_eq row34449Orientation.signs 8 9 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798 box34449_2_gram9_run16_eq (run_from_eq row34449Orientation.signs 8 1 0x208782a6706487938093a27382739073a753 box34449_2_gram9_run24_eq (box34449_2_gram9_run32_eq))))

def box34449_2_gram9 : Tree 11 := .close 33 0x208782a6706487938093a27382739073a7538643637260727062849176813270a798a398739893878793947371437043608173988793759380939083a95390419431
private theorem box34449_2_gram9_checked : box34449_2_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram9_run (by decide +kernel)

private def box34449_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_2_gram10_run0 : Option (Grid 11) := box34449_2_gram10_run0Rows.map Grid.ofRows
private theorem box34449_2_gram10_run0_eq : (box34449_2_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_2_gram10_run0 := by decide +kernel

private theorem box34449_2_gram10_run : box34449_2_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_2_gram10_run0 :=
  box34449_2_gram10_run0_eq

private def box34449_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram10_run0 0 0 1 9 (66392500394353) false).map Grid.toRows)
private def box34449_2_gram10_left : Option (Grid 11) := box34449_2_gram10_leftRows.map Grid.ofRows
private theorem box34449_2_gram10_left_eq : splitChild? row34449Orientation.signs box34449_2_gram10_run0 0 0 1 9 (66392500394353) false = box34449_2_gram10_left := by decide +kernel

private def box34449_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram10_run0 0 0 1 9 (66392500394353) true).map Grid.toRows)
private def box34449_2_gram10_right : Option (Grid 11) := box34449_2_gram10_rightRows.map Grid.ofRows
private theorem box34449_2_gram10_right_eq : splitChild? row34449Orientation.signs box34449_2_gram10_run0 0 0 1 9 (66392500394353) true = box34449_2_gram10_right := by decide +kernel

private def box34449_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram10_left.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691859196a58195a9857194967485919431))).map Grid.toRows)
private def box34449_2_gram11_run0 : Option (Grid 11) := box34449_2_gram11_run0Rows.map Grid.ofRows
private theorem box34449_2_gram11_run0_eq : (box34449_2_gram10_left.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691859196a58195a9857194967485919431)) = box34449_2_gram11_run0 := by decide +kernel

private def box34449_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram11_run0.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691))).map Grid.toRows)
private def box34449_2_gram11_run8 : Option (Grid 11) := box34449_2_gram11_run8Rows.map Grid.ofRows
private theorem box34449_2_gram11_run8_eq : (box34449_2_gram11_run0.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691)) = box34449_2_gram11_run8 := by decide +kernel

private def box34449_2_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram11_run8.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a5607470646072706276916591968165a886a5))).map Grid.toRows)
private def box34449_2_gram11_run16 : Option (Grid 11) := box34449_2_gram11_run16Rows.map Grid.ofRows
private theorem box34449_2_gram11_run16_eq : (box34449_2_gram11_run8.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a5607470646072706276916591968165a886a5)) = box34449_2_gram11_run16 := by decide +kernel

private def box34449_2_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram11_run16.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a56074))).map Grid.toRows)
private def box34449_2_gram11_run24 : Option (Grid 11) := box34449_2_gram11_run24Rows.map Grid.ofRows
private theorem box34449_2_gram11_run24_eq : (box34449_2_gram11_run16.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a56074)) = box34449_2_gram11_run24 := by decide +kernel

private def box34449_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram11_run24.bind (run row34449Orientation.signs 1 0x7620))).map Grid.toRows)
private def box34449_2_gram11_run32 : Option (Grid 11) := box34449_2_gram11_run32Rows.map Grid.ofRows
private theorem box34449_2_gram11_run32_eq : (box34449_2_gram11_run24.bind (run row34449Orientation.signs 1 0x7620)) = box34449_2_gram11_run32 := by decide +kernel

private theorem box34449_2_gram11_run : box34449_2_gram10_left.bind (run row34449Orientation.signs 33 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691859196a58195a9857194967485919431) = box34449_2_gram11_run32 :=
  run_from_eq row34449Orientation.signs 8 25 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691859196a58195a9857194967485919431 box34449_2_gram11_run0_eq (run_from_eq row34449Orientation.signs 8 17 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691 box34449_2_gram11_run8_eq (run_from_eq row34449Orientation.signs 8 9 0x762060747064607270627691968186a5607470646072706276916591968165a886a5 box34449_2_gram11_run16_eq (run_from_eq row34449Orientation.signs 8 1 0x762060747064607270627691968186a56074 box34449_2_gram11_run24_eq (box34449_2_gram11_run32_eq))))

def box34449_2_gram11 : Tree 11 := .close 33 0x762060747064607270627691968186a5607470646072706276916591968165a886a58691659165a896748691769196818691859196a58195a9857194967485919431
private theorem box34449_2_gram11_checked : box34449_2_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram11_run (by decide +kernel)

private def box34449_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram10_right.bind (run row34449Orientation.signs 1 0x8195))).map Grid.toRows)
private def box34449_2_gram12_run0 : Option (Grid 11) := box34449_2_gram12_run0Rows.map Grid.ofRows
private theorem box34449_2_gram12_run0_eq : (box34449_2_gram10_right.bind (run row34449Orientation.signs 1 0x8195)) = box34449_2_gram12_run0 := by decide +kernel

private theorem box34449_2_gram12_run : box34449_2_gram10_right.bind (run row34449Orientation.signs 1 0x8195) = box34449_2_gram12_run0 :=
  box34449_2_gram12_run0_eq

private def box34449_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram12_run0 0 0 3 9 (-115986468256210) false).map Grid.toRows)
private def box34449_2_gram12_left : Option (Grid 11) := box34449_2_gram12_leftRows.map Grid.ofRows
private theorem box34449_2_gram12_left_eq : splitChild? row34449Orientation.signs box34449_2_gram12_run0 0 0 3 9 (-115986468256210) false = box34449_2_gram12_left := by decide +kernel

private def box34449_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram12_run0 0 0 3 9 (-115986468256210) true).map Grid.toRows)
private def box34449_2_gram12_right : Option (Grid 11) := box34449_2_gram12_rightRows.map Grid.ofRows
private theorem box34449_2_gram12_right_eq : splitChild? row34449Orientation.signs box34449_2_gram12_run0 0 0 3 9 (-115986468256210) true = box34449_2_gram12_right := by decide +kernel

private def box34449_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram12_left.bind (run row34449Orientation.signs 8 0x70646072706276818790764060749073807370436072706276816081803173988793809390419431))).map Grid.toRows)
private def box34449_2_gram13_run0 : Option (Grid 11) := box34449_2_gram13_run0Rows.map Grid.ofRows
private theorem box34449_2_gram13_run0_eq : (box34449_2_gram12_left.bind (run row34449Orientation.signs 8 0x70646072706276818790764060749073807370436072706276816081803173988793809390419431)) = box34449_2_gram13_run0 := by decide +kernel

private def box34449_2_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram13_run0.bind (run row34449Orientation.signs 8 0x706460727062768187907640607490738073704360727062))).map Grid.toRows)
private def box34449_2_gram13_run8 : Option (Grid 11) := box34449_2_gram13_run8Rows.map Grid.ofRows
private theorem box34449_2_gram13_run8_eq : (box34449_2_gram13_run0.bind (run row34449Orientation.signs 8 0x706460727062768187907640607490738073704360727062)) = box34449_2_gram13_run8 := by decide +kernel

private def box34449_2_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram13_run8.bind (run row34449Orientation.signs 4 0x7064607270627681))).map Grid.toRows)
private def box34449_2_gram13_run16 : Option (Grid 11) := box34449_2_gram13_run16Rows.map Grid.ofRows
private theorem box34449_2_gram13_run16_eq : (box34449_2_gram13_run8.bind (run row34449Orientation.signs 4 0x7064607270627681)) = box34449_2_gram13_run16 := by decide +kernel

private theorem box34449_2_gram13_run : box34449_2_gram12_left.bind (run row34449Orientation.signs 20 0x70646072706276818790764060749073807370436072706276816081803173988793809390419431) = box34449_2_gram13_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x70646072706276818790764060749073807370436072706276816081803173988793809390419431 box34449_2_gram13_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x706460727062768187907640607490738073704360727062 box34449_2_gram13_run8_eq (box34449_2_gram13_run16_eq))

def box34449_2_gram13 : Tree 11 := .close 20 0x70646072706276818790764060749073807370436072706276816081803173988793809390419431
private theorem box34449_2_gram13_checked : box34449_2_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram13_run (by decide +kernel)

private def box34449_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram12_right.bind (run row34449Orientation.signs 8 0x9073706276816081803171948793809394319031))).map Grid.toRows)
private def box34449_2_gram14_run0 : Option (Grid 11) := box34449_2_gram14_run0Rows.map Grid.ofRows
private theorem box34449_2_gram14_run0_eq : (box34449_2_gram12_right.bind (run row34449Orientation.signs 8 0x9073706276816081803171948793809394319031)) = box34449_2_gram14_run0 := by decide +kernel

private def box34449_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram14_run0.bind (run row34449Orientation.signs 2 0x90737062))).map Grid.toRows)
private def box34449_2_gram14_run8 : Option (Grid 11) := box34449_2_gram14_run8Rows.map Grid.ofRows
private theorem box34449_2_gram14_run8_eq : (box34449_2_gram14_run0.bind (run row34449Orientation.signs 2 0x90737062)) = box34449_2_gram14_run8 := by decide +kernel

private theorem box34449_2_gram14_run : box34449_2_gram12_right.bind (run row34449Orientation.signs 10 0x9073706276816081803171948793809394319031) = box34449_2_gram14_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9073706276816081803171948793809394319031 box34449_2_gram14_run0_eq (box34449_2_gram14_run8_eq)

def box34449_2_gram14 : Tree 11 := .close 10 0x9073706276816081803171948793809394319031
private theorem box34449_2_gram14_checked : box34449_2_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram14_run (by decide +kernel)

def box34449_2_gram12 : Tree 11 := .split 1 0x8195 3 9 (-115986468256210) box34449_2_gram13 box34449_2_gram14
private theorem box34449_2_gram12_checked : box34449_2_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram12_run box34449_2_gram12_left_eq box34449_2_gram12_right_eq box34449_2_gram13_checked box34449_2_gram14_checked

def box34449_2_gram10 : Tree 11 := .split 3 0x857376818793 1 9 (66392500394353) box34449_2_gram11 box34449_2_gram12
private theorem box34449_2_gram10_checked : box34449_2_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram10_run box34449_2_gram10_left_eq box34449_2_gram10_right_eq box34449_2_gram11_checked box34449_2_gram12_checked

def box34449_2_gram8 : Tree 11 := .split 1 0x9341 3 9 (-139757470371269) box34449_2_gram9 box34449_2_gram10
private theorem box34449_2_gram8_checked : box34449_2_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram8_run box34449_2_gram8_left_eq box34449_2_gram8_right_eq box34449_2_gram9_checked box34449_2_gram10_checked

def box34449_2_gram2 : Tree 11 := .split 1 0x9083 1 9 (40569534647557) box34449_2_gram3 box34449_2_gram8
private theorem box34449_2_gram2_checked : box34449_2_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_2_gram2_run box34449_2_gram2_left_eq box34449_2_gram2_right_eq box34449_2_gram3_checked box34449_2_gram8_checked

private def box34449_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram1_right.bind (run row34449Orientation.signs 4 0x7031719575939431))).map Grid.toRows)
private def box34449_2_gram15_run0 : Option (Grid 11) := box34449_2_gram15_run0Rows.map Grid.ofRows
private theorem box34449_2_gram15_run0_eq : (box34449_2_gram1_right.bind (run row34449Orientation.signs 4 0x7031719575939431)) = box34449_2_gram15_run0 := by decide +kernel

private theorem box34449_2_gram15_run : box34449_2_gram1_right.bind (run row34449Orientation.signs 4 0x7031719575939431) = box34449_2_gram15_run0 :=
  box34449_2_gram15_run0_eq

private def box34449_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram15_run0 0 0 3 9 (-40569534647558) false).map Grid.toRows)
private def box34449_2_gram15_left : Option (Grid 11) := box34449_2_gram15_leftRows.map Grid.ofRows
private theorem box34449_2_gram15_left_eq : splitChild? row34449Orientation.signs box34449_2_gram15_run0 0 0 3 9 (-40569534647558) false = box34449_2_gram15_left := by decide +kernel

private def box34449_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram15_run0 0 0 3 9 (-40569534647558) true).map Grid.toRows)
private def box34449_2_gram15_right : Option (Grid 11) := box34449_2_gram15_rightRows.map Grid.ofRows
private theorem box34449_2_gram15_right_eq : splitChild? row34449Orientation.signs box34449_2_gram15_run0 0 0 3 9 (-40569534647558) true = box34449_2_gram15_right := by decide +kernel

private def box34449_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram15_left.bind (run row34449Orientation.signs 8 0x918686a596736573869196819671867176406340631096a5607265a8a98596747064857360727062768186718793))).map Grid.toRows)
private def box34449_2_gram16_run0 : Option (Grid 11) := box34449_2_gram16_run0Rows.map Grid.ofRows
private theorem box34449_2_gram16_run0_eq : (box34449_2_gram15_left.bind (run row34449Orientation.signs 8 0x918686a596736573869196819671867176406340631096a5607265a8a98596747064857360727062768186718793)) = box34449_2_gram16_run0 := by decide +kernel

private def box34449_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram16_run0.bind (run row34449Orientation.signs 8 0x918686a596736573869196819671867176406340631096a5607265a8a985))).map Grid.toRows)
private def box34449_2_gram16_run8 : Option (Grid 11) := box34449_2_gram16_run8Rows.map Grid.ofRows
private theorem box34449_2_gram16_run8_eq : (box34449_2_gram16_run0.bind (run row34449Orientation.signs 8 0x918686a596736573869196819671867176406340631096a5607265a8a985)) = box34449_2_gram16_run8 := by decide +kernel

private def box34449_2_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram16_run8.bind (run row34449Orientation.signs 7 0x918686a596736573869196819671))).map Grid.toRows)
private def box34449_2_gram16_run16 : Option (Grid 11) := box34449_2_gram16_run16Rows.map Grid.ofRows
private theorem box34449_2_gram16_run16_eq : (box34449_2_gram16_run8.bind (run row34449Orientation.signs 7 0x918686a596736573869196819671)) = box34449_2_gram16_run16 := by decide +kernel

private theorem box34449_2_gram16_run : box34449_2_gram15_left.bind (run row34449Orientation.signs 23 0x918686a596736573869196819671867176406340631096a5607265a8a98596747064857360727062768186718793) = box34449_2_gram16_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x918686a596736573869196819671867176406340631096a5607265a8a98596747064857360727062768186718793 box34449_2_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x918686a596736573869196819671867176406340631096a5607265a8a985 box34449_2_gram16_run8_eq (box34449_2_gram16_run16_eq))

def box34449_2_gram16 : Tree 11 := .close 23 0x918686a596736573869196819671867176406340631096a5607265a8a98596747064857360727062768186718793
private theorem box34449_2_gram16_checked : box34449_2_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram16_run (by decide +kernel)

private def box34449_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram15_right.bind (run row34449Orientation.signs 5 0x93212130321021939273))).map Grid.toRows)
private def box34449_2_gram17_run0 : Option (Grid 11) := box34449_2_gram17_run0Rows.map Grid.ofRows
private theorem box34449_2_gram17_run0_eq : (box34449_2_gram15_right.bind (run row34449Orientation.signs 5 0x93212130321021939273)) = box34449_2_gram17_run0 := by decide +kernel

private theorem box34449_2_gram17_run : box34449_2_gram15_right.bind (run row34449Orientation.signs 5 0x93212130321021939273) = box34449_2_gram17_run0 :=
  box34449_2_gram17_run0_eq

def box34449_2_gram17 : Tree 11 := .close 5 0x93212130321021939273
private theorem box34449_2_gram17_checked : box34449_2_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram17_run (by decide +kernel)

def box34449_2_gram15 : Tree 11 := .split 4 0x7031719575939431 3 9 (-40569534647558) box34449_2_gram16 box34449_2_gram17
private theorem box34449_2_gram15_checked : box34449_2_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram15_run box34449_2_gram15_left_eq box34449_2_gram15_right_eq box34449_2_gram16_checked box34449_2_gram17_checked

def box34449_2_gram1 : Tree 11 := .split 0 0x0 3 9 (-92215466141151) box34449_2_gram2 box34449_2_gram15
private theorem box34449_2_gram1_checked : box34449_2_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_2_gram1_run box34449_2_gram1_left_eq box34449_2_gram1_right_eq box34449_2_gram2_checked box34449_2_gram15_checked

private theorem box34449_2_gram18_run : box34449_2_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_2_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_2_gram0_right

private def box34449_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram0_right 0 0 3 9 (-80897872926919) false).map Grid.toRows)
private def box34449_2_gram18_left : Option (Grid 11) := box34449_2_gram18_leftRows.map Grid.ofRows
private theorem box34449_2_gram18_left_eq : splitChild? row34449Orientation.signs box34449_2_gram0_right 0 0 3 9 (-80897872926919) false = box34449_2_gram18_left := by decide +kernel

private def box34449_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram0_right 0 0 3 9 (-80897872926919) true).map Grid.toRows)
private def box34449_2_gram18_right : Option (Grid 11) := box34449_2_gram18_rightRows.map Grid.ofRows
private theorem box34449_2_gram18_right_eq : splitChild? row34449Orientation.signs box34449_2_gram0_right 0 0 3 9 (-80897872926919) true = box34449_2_gram18_right := by decide +kernel

private def box34449_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram18_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_2_gram19_run0 : Option (Grid 11) := box34449_2_gram19_run0Rows.map Grid.ofRows
private theorem box34449_2_gram19_run0_eq : (box34449_2_gram18_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_2_gram19_run0 := by decide +kernel

private theorem box34449_2_gram19_run : box34449_2_gram18_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_2_gram19_run0 :=
  box34449_2_gram19_run0_eq

private def box34449_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram19_run0 0 0 1 9 (137714308498412) false).map Grid.toRows)
private def box34449_2_gram19_left : Option (Grid 11) := box34449_2_gram19_leftRows.map Grid.ofRows
private theorem box34449_2_gram19_left_eq : splitChild? row34449Orientation.signs box34449_2_gram19_run0 0 0 1 9 (137714308498412) false = box34449_2_gram19_left := by decide +kernel

private def box34449_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram19_run0 0 0 1 9 (137714308498412) true).map Grid.toRows)
private def box34449_2_gram19_right : Option (Grid 11) := box34449_2_gram19_rightRows.map Grid.ofRows
private theorem box34449_2_gram19_right_eq : splitChild? row34449Orientation.signs box34449_2_gram19_run0 0 0 1 9 (137714308498412) true = box34449_2_gram19_right := by decide +kernel

private def box34449_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram19_left.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_2_gram20_run0 : Option (Grid 11) := box34449_2_gram20_run0Rows.map Grid.ofRows
private theorem box34449_2_gram20_run0_eq : (box34449_2_gram19_left.bind (run row34449Orientation.signs 1 0x9341)) = box34449_2_gram20_run0 := by decide +kernel

private theorem box34449_2_gram20_run : box34449_2_gram19_left.bind (run row34449Orientation.signs 1 0x9341) = box34449_2_gram20_run0 :=
  box34449_2_gram20_run0_eq

private def box34449_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram20_run0 0 0 3 9 (-118576054132461) false).map Grid.toRows)
private def box34449_2_gram20_left : Option (Grid 11) := box34449_2_gram20_leftRows.map Grid.ofRows
private theorem box34449_2_gram20_left_eq : splitChild? row34449Orientation.signs box34449_2_gram20_run0 0 0 3 9 (-118576054132461) false = box34449_2_gram20_left := by decide +kernel

private def box34449_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram20_run0 0 0 3 9 (-118576054132461) true).map Grid.toRows)
private def box34449_2_gram20_right : Option (Grid 11) := box34449_2_gram20_rightRows.map Grid.ofRows
private theorem box34449_2_gram20_right_eq : splitChild? row34449Orientation.signs box34449_2_gram20_run0 0 0 3 9 (-118576054132461) true = box34449_2_gram20_right := by decide +kernel

private def box34449_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram20_left.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081879080437043706276816081904184909430a398739887938093908390419431))).map Grid.toRows)
private def box34449_2_gram21_run0 : Option (Grid 11) := box34449_2_gram21_run0Rows.map Grid.ofRows
private theorem box34449_2_gram21_run0_eq : (box34449_2_gram20_left.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081879080437043706276816081904184909430a398739887938093908390419431)) = box34449_2_gram21_run0 := by decide +kernel

private def box34449_2_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram21_run0.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640a19560748073a953607270627681608187908043704370627681608190418490))).map Grid.toRows)
private def box34449_2_gram21_run8 : Option (Grid 11) := box34449_2_gram21_run8Rows.map Grid.ofRows
private theorem box34449_2_gram21_run8_eq : (box34449_2_gram21_run0.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640a19560748073a953607270627681608187908043704370627681608190418490)) = box34449_2_gram21_run8 := by decide +kernel

private def box34449_2_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram21_run8.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081))).map Grid.toRows)
private def box34449_2_gram21_run16 : Option (Grid 11) := box34449_2_gram21_run16Rows.map Grid.ofRows
private theorem box34449_2_gram21_run16_eq : (box34449_2_gram21_run8.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081)) = box34449_2_gram21_run16 := by decide +kernel

private def box34449_2_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram21_run16.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640))).map Grid.toRows)
private def box34449_2_gram21_run24 : Option (Grid 11) := box34449_2_gram21_run24Rows.map Grid.ofRows
private theorem box34449_2_gram21_run24_eq : (box34449_2_gram21_run16.bind (run row34449Orientation.signs 8 0x807282a1a2618261879082908670927021607640)) = box34449_2_gram21_run24 := by decide +kernel

private def box34449_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram21_run24.bind (run row34449Orientation.signs 2 0x807282a1))).map Grid.toRows)
private def box34449_2_gram21_run32 : Option (Grid 11) := box34449_2_gram21_run32Rows.map Grid.ofRows
private theorem box34449_2_gram21_run32_eq : (box34449_2_gram21_run24.bind (run row34449Orientation.signs 2 0x807282a1)) = box34449_2_gram21_run32 := by decide +kernel

private theorem box34449_2_gram21_run : box34449_2_gram20_left.bind (run row34449Orientation.signs 34 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081879080437043706276816081904184909430a398739887938093908390419431) = box34449_2_gram21_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081879080437043706276816081904184909430a398739887938093908390419431 box34449_2_gram21_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x807282a1a2618261879082908670927021607640a19560748073a953607270627681608187908043704370627681608190418490 box34449_2_gram21_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081 box34449_2_gram21_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x807282a1a2618261879082908670927021607640 box34449_2_gram21_run24_eq (box34449_2_gram21_run32_eq))))

def box34449_2_gram21 : Tree 11 := .close 34 0x807282a1a2618261879082908670927021607640a19560748073a9536072706276816081879080437043706276816081904184909430a398739887938093908390419431
private theorem box34449_2_gram21_checked : box34449_2_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram21_run (by decide +kernel)

private def box34449_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram20_right.bind (run row34449Orientation.signs 6 0x539885738273768187937593))).map Grid.toRows)
private def box34449_2_gram22_run0 : Option (Grid 11) := box34449_2_gram22_run0Rows.map Grid.ofRows
private theorem box34449_2_gram22_run0_eq : (box34449_2_gram20_right.bind (run row34449Orientation.signs 6 0x539885738273768187937593)) = box34449_2_gram22_run0 := by decide +kernel

private theorem box34449_2_gram22_run : box34449_2_gram20_right.bind (run row34449Orientation.signs 6 0x539885738273768187937593) = box34449_2_gram22_run0 :=
  box34449_2_gram22_run0_eq

private def box34449_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram22_run0 0 0 1 9 (114964887319781) false).map Grid.toRows)
private def box34449_2_gram22_left : Option (Grid 11) := box34449_2_gram22_leftRows.map Grid.ofRows
private theorem box34449_2_gram22_left_eq : splitChild? row34449Orientation.signs box34449_2_gram22_run0 0 0 1 9 (114964887319781) false = box34449_2_gram22_left := by decide +kernel

private def box34449_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram22_run0 0 0 1 9 (114964887319781) true).map Grid.toRows)
private def box34449_2_gram22_right : Option (Grid 11) := box34449_2_gram22_rightRows.map Grid.ofRows
private theorem box34449_2_gram22_right_eq : splitChild? row34449Orientation.signs box34449_2_gram22_run0 0 0 1 9 (114964887319781) true = box34449_2_gram22_right := by decide +kernel

private def box34449_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram22_left.bind (run row34449Orientation.signs 8 0x7062768160817041879076407130762086a565749073807360727062768160815431803186a58195657480938591549190419431))).map Grid.toRows)
private def box34449_2_gram23_run0 : Option (Grid 11) := box34449_2_gram23_run0Rows.map Grid.ofRows
private theorem box34449_2_gram23_run0_eq : (box34449_2_gram22_left.bind (run row34449Orientation.signs 8 0x7062768160817041879076407130762086a565749073807360727062768160815431803186a58195657480938591549190419431)) = box34449_2_gram23_run0 := by decide +kernel

private def box34449_2_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram23_run0.bind (run row34449Orientation.signs 8 0x7062768160817041879076407130762086a5657490738073607270627681608154318031))).map Grid.toRows)
private def box34449_2_gram23_run8 : Option (Grid 11) := box34449_2_gram23_run8Rows.map Grid.ofRows
private theorem box34449_2_gram23_run8_eq : (box34449_2_gram23_run0.bind (run row34449Orientation.signs 8 0x7062768160817041879076407130762086a5657490738073607270627681608154318031)) = box34449_2_gram23_run8 := by decide +kernel

private def box34449_2_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram23_run8.bind (run row34449Orientation.signs 8 0x7062768160817041879076407130762086a56574))).map Grid.toRows)
private def box34449_2_gram23_run16 : Option (Grid 11) := box34449_2_gram23_run16Rows.map Grid.ofRows
private theorem box34449_2_gram23_run16_eq : (box34449_2_gram23_run8.bind (run row34449Orientation.signs 8 0x7062768160817041879076407130762086a56574)) = box34449_2_gram23_run16 := by decide +kernel

private def box34449_2_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram23_run16.bind (run row34449Orientation.signs 2 0x70627681))).map Grid.toRows)
private def box34449_2_gram23_run24 : Option (Grid 11) := box34449_2_gram23_run24Rows.map Grid.ofRows
private theorem box34449_2_gram23_run24_eq : (box34449_2_gram23_run16.bind (run row34449Orientation.signs 2 0x70627681)) = box34449_2_gram23_run24 := by decide +kernel

private theorem box34449_2_gram23_run : box34449_2_gram22_left.bind (run row34449Orientation.signs 26 0x7062768160817041879076407130762086a565749073807360727062768160815431803186a58195657480938591549190419431) = box34449_2_gram23_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x7062768160817041879076407130762086a565749073807360727062768160815431803186a58195657480938591549190419431 box34449_2_gram23_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x7062768160817041879076407130762086a5657490738073607270627681608154318031 box34449_2_gram23_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x7062768160817041879076407130762086a56574 box34449_2_gram23_run16_eq (box34449_2_gram23_run24_eq)))

def box34449_2_gram23 : Tree 11 := .close 26 0x7062768160817041879076407130762086a565749073807360727062768160815431803186a58195657480938591549190419431
private theorem box34449_2_gram23_checked : box34449_2_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram23_run (by decide +kernel)

private def box34449_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram22_right.bind (run row34449Orientation.signs 8 0x6120218660746072706286a176816081803186a5a1958195657480935491a981945190419431))).map Grid.toRows)
private def box34449_2_gram24_run0 : Option (Grid 11) := box34449_2_gram24_run0Rows.map Grid.ofRows
private theorem box34449_2_gram24_run0_eq : (box34449_2_gram22_right.bind (run row34449Orientation.signs 8 0x6120218660746072706286a176816081803186a5a1958195657480935491a981945190419431)) = box34449_2_gram24_run0 := by decide +kernel

private def box34449_2_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram24_run0.bind (run row34449Orientation.signs 8 0x6120218660746072706286a176816081803186a5a195))).map Grid.toRows)
private def box34449_2_gram24_run8 : Option (Grid 11) := box34449_2_gram24_run8Rows.map Grid.ofRows
private theorem box34449_2_gram24_run8_eq : (box34449_2_gram24_run0.bind (run row34449Orientation.signs 8 0x6120218660746072706286a176816081803186a5a195)) = box34449_2_gram24_run8 := by decide +kernel

private def box34449_2_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram24_run8.bind (run row34449Orientation.signs 3 0x612021866074))).map Grid.toRows)
private def box34449_2_gram24_run16 : Option (Grid 11) := box34449_2_gram24_run16Rows.map Grid.ofRows
private theorem box34449_2_gram24_run16_eq : (box34449_2_gram24_run8.bind (run row34449Orientation.signs 3 0x612021866074)) = box34449_2_gram24_run16 := by decide +kernel

private theorem box34449_2_gram24_run : box34449_2_gram22_right.bind (run row34449Orientation.signs 19 0x6120218660746072706286a176816081803186a5a1958195657480935491a981945190419431) = box34449_2_gram24_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x6120218660746072706286a176816081803186a5a1958195657480935491a981945190419431 box34449_2_gram24_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x6120218660746072706286a176816081803186a5a195 box34449_2_gram24_run8_eq (box34449_2_gram24_run16_eq))

def box34449_2_gram24 : Tree 11 := .close 19 0x6120218660746072706286a176816081803186a5a1958195657480935491a981945190419431
private theorem box34449_2_gram24_checked : box34449_2_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram24_run (by decide +kernel)

def box34449_2_gram22 : Tree 11 := .split 6 0x539885738273768187937593 1 9 (114964887319781) box34449_2_gram23 box34449_2_gram24
private theorem box34449_2_gram22_checked : box34449_2_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram22_run box34449_2_gram22_left_eq box34449_2_gram22_right_eq box34449_2_gram23_checked box34449_2_gram24_checked

def box34449_2_gram20 : Tree 11 := .split 1 0x9341 3 9 (-118576054132461) box34449_2_gram21 box34449_2_gram22
private theorem box34449_2_gram20_checked : box34449_2_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box34449_2_gram20_run box34449_2_gram20_left_eq box34449_2_gram20_right_eq box34449_2_gram21_checked box34449_2_gram22_checked

private def box34449_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram19_right.bind (run row34449Orientation.signs 1 0x9531))).map Grid.toRows)
private def box34449_2_gram25_run0 : Option (Grid 11) := box34449_2_gram25_run0Rows.map Grid.ofRows
private theorem box34449_2_gram25_run0_eq : (box34449_2_gram19_right.bind (run row34449Orientation.signs 1 0x9531)) = box34449_2_gram25_run0 := by decide +kernel

private theorem box34449_2_gram25_run : box34449_2_gram19_right.bind (run row34449Orientation.signs 1 0x9531) = box34449_2_gram25_run0 :=
  box34449_2_gram25_run0_eq

def box34449_2_gram25 : Tree 11 := .close 1 0x9531
private theorem box34449_2_gram25_checked : box34449_2_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram25_run (by decide +kernel)

def box34449_2_gram19 : Tree 11 := .split 1 0x9083 1 9 (137714308498412) box34449_2_gram20 box34449_2_gram25
private theorem box34449_2_gram19_checked : box34449_2_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box34449_2_gram19_run box34449_2_gram19_left_eq box34449_2_gram19_right_eq box34449_2_gram20_checked box34449_2_gram25_checked

private def box34449_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram18_right.bind (run row34449Orientation.signs 5 0x50735297759392739073))).map Grid.toRows)
private def box34449_2_gram26_run0 : Option (Grid 11) := box34449_2_gram26_run0Rows.map Grid.ofRows
private theorem box34449_2_gram26_run0_eq : (box34449_2_gram18_right.bind (run row34449Orientation.signs 5 0x50735297759392739073)) = box34449_2_gram26_run0 := by decide +kernel

private theorem box34449_2_gram26_run : box34449_2_gram18_right.bind (run row34449Orientation.signs 5 0x50735297759392739073) = box34449_2_gram26_run0 :=
  box34449_2_gram26_run0_eq

private def box34449_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram26_run0 0 0 1 9 (143861397634743) false).map Grid.toRows)
private def box34449_2_gram26_left : Option (Grid 11) := box34449_2_gram26_leftRows.map Grid.ofRows
private theorem box34449_2_gram26_left_eq : splitChild? row34449Orientation.signs box34449_2_gram26_run0 0 0 1 9 (143861397634743) false = box34449_2_gram26_left := by decide +kernel

private def box34449_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram26_run0 0 0 1 9 (143861397634743) true).map Grid.toRows)
private def box34449_2_gram26_right : Option (Grid 11) := box34449_2_gram26_rightRows.map Grid.ofRows
private theorem box34449_2_gram26_right_eq : splitChild? row34449Orientation.signs box34449_2_gram26_run0 0 0 1 9 (143861397634743) true = box34449_2_gram26_right := by decide +kernel

private def box34449_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram26_left.bind (run row34449Orientation.signs 2 0x71959051))).map Grid.toRows)
private def box34449_2_gram27_run0 : Option (Grid 11) := box34449_2_gram27_run0Rows.map Grid.ofRows
private theorem box34449_2_gram27_run0_eq : (box34449_2_gram26_left.bind (run row34449Orientation.signs 2 0x71959051)) = box34449_2_gram27_run0 := by decide +kernel

private theorem box34449_2_gram27_run : box34449_2_gram26_left.bind (run row34449Orientation.signs 2 0x71959051) = box34449_2_gram27_run0 :=
  box34449_2_gram27_run0_eq

private def box34449_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram27_run0 0 0 3 9 (-34910738040442) false).map Grid.toRows)
private def box34449_2_gram27_left : Option (Grid 11) := box34449_2_gram27_leftRows.map Grid.ofRows
private theorem box34449_2_gram27_left_eq : splitChild? row34449Orientation.signs box34449_2_gram27_run0 0 0 3 9 (-34910738040442) false = box34449_2_gram27_left := by decide +kernel

private def box34449_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram27_run0 0 0 3 9 (-34910738040442) true).map Grid.toRows)
private def box34449_2_gram27_right : Option (Grid 11) := box34449_2_gram27_rightRows.map Grid.ofRows
private theorem box34449_2_gram27_right_eq : splitChild? row34449Orientation.signs box34449_2_gram27_run0 0 0 3 9 (-34910738040442) true = box34449_2_gram27_right := by decide +kernel

private def box34449_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram27_left.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_2_gram28_run0 : Option (Grid 11) := box34449_2_gram28_run0Rows.map Grid.ofRows
private theorem box34449_2_gram28_run0_eq : (box34449_2_gram27_left.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_2_gram28_run0 := by decide +kernel

private theorem box34449_2_gram28_run : box34449_2_gram27_left.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_2_gram28_run0 :=
  box34449_2_gram28_run0_eq

private def box34449_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram28_run0 0 0 1 9 (118038431887946) false).map Grid.toRows)
private def box34449_2_gram28_left : Option (Grid 11) := box34449_2_gram28_leftRows.map Grid.ofRows
private theorem box34449_2_gram28_left_eq : splitChild? row34449Orientation.signs box34449_2_gram28_run0 0 0 1 9 (118038431887946) false = box34449_2_gram28_left := by decide +kernel

private def box34449_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram28_run0 0 0 1 9 (118038431887946) true).map Grid.toRows)
private def box34449_2_gram28_right : Option (Grid 11) := box34449_2_gram28_rightRows.map Grid.ofRows
private theorem box34449_2_gram28_right_eq : splitChild? row34449Orientation.signs box34449_2_gram28_run0 0 0 1 9 (118038431887946) true = box34449_2_gram28_right := by decide +kernel

private def box34449_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram28_left.bind (run row34449Orientation.signs 8 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640a39881957195a9859674859194319031))).map Grid.toRows)
private def box34449_2_gram29_run0 : Option (Grid 11) := box34449_2_gram29_run0Rows.map Grid.ofRows
private theorem box34449_2_gram29_run0_eq : (box34449_2_gram28_left.bind (run row34449Orientation.signs 8 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640a39881957195a9859674859194319031)) = box34449_2_gram29_run0 := by decide +kernel

private def box34449_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram29_run0.bind (run row34449Orientation.signs 8 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640))).map Grid.toRows)
private def box34449_2_gram29_run8 : Option (Grid 11) := box34449_2_gram29_run8Rows.map Grid.ofRows
private theorem box34449_2_gram29_run8_eq : (box34449_2_gram29_run0.bind (run row34449Orientation.signs 8 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640)) = box34449_2_gram29_run8 := by decide +kernel

private def box34449_2_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram29_run8.bind (run row34449Orientation.signs 8 0x816286a186918291213096a886a582a5a1959674a2939273))).map Grid.toRows)
private def box34449_2_gram29_run16 : Option (Grid 11) := box34449_2_gram29_run16Rows.map Grid.ofRows
private theorem box34449_2_gram29_run16_eq : (box34449_2_gram29_run8.bind (run row34449Orientation.signs 8 0x816286a186918291213096a886a582a5a1959674a2939273)) = box34449_2_gram29_run16 := by decide +kernel

private def box34449_2_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram29_run16.bind (run row34449Orientation.signs 4 0x816286a186918291))).map Grid.toRows)
private def box34449_2_gram29_run24 : Option (Grid 11) := box34449_2_gram29_run24Rows.map Grid.ofRows
private theorem box34449_2_gram29_run24_eq : (box34449_2_gram29_run16.bind (run row34449Orientation.signs 4 0x816286a186918291)) = box34449_2_gram29_run24 := by decide +kernel

private theorem box34449_2_gram29_run : box34449_2_gram28_left.bind (run row34449Orientation.signs 28 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640a39881957195a9859674859194319031) = box34449_2_gram29_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640a39881957195a9859674859194319031 box34449_2_gram29_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640 box34449_2_gram29_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x816286a186918291213096a886a582a5a1959674a2939273 box34449_2_gram29_run16_eq (box34449_2_gram29_run24_eq)))

def box34449_2_gram29 : Tree 11 := .close 28 0x816286a186918291213096a886a582a5a1959674a2939273827352736591a9817681867132909640a39881957195a9859674859194319031
private theorem box34449_2_gram29_checked : box34449_2_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram29_run (by decide +kernel)

private def box34449_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram28_right.bind (run row34449Orientation.signs 8 0x8072873282612130321082a62186827386a1a2613270a195705480935491a981945194319031))).map Grid.toRows)
private def box34449_2_gram30_run0 : Option (Grid 11) := box34449_2_gram30_run0Rows.map Grid.ofRows
private theorem box34449_2_gram30_run0_eq : (box34449_2_gram28_right.bind (run row34449Orientation.signs 8 0x8072873282612130321082a62186827386a1a2613270a195705480935491a981945194319031)) = box34449_2_gram30_run0 := by decide +kernel

private def box34449_2_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram30_run0.bind (run row34449Orientation.signs 8 0x8072873282612130321082a62186827386a1a2613270))).map Grid.toRows)
private def box34449_2_gram30_run8 : Option (Grid 11) := box34449_2_gram30_run8Rows.map Grid.ofRows
private theorem box34449_2_gram30_run8_eq : (box34449_2_gram30_run0.bind (run row34449Orientation.signs 8 0x8072873282612130321082a62186827386a1a2613270)) = box34449_2_gram30_run8 := by decide +kernel

private def box34449_2_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram30_run8.bind (run row34449Orientation.signs 3 0x807287328261))).map Grid.toRows)
private def box34449_2_gram30_run16 : Option (Grid 11) := box34449_2_gram30_run16Rows.map Grid.ofRows
private theorem box34449_2_gram30_run16_eq : (box34449_2_gram30_run8.bind (run row34449Orientation.signs 3 0x807287328261)) = box34449_2_gram30_run16 := by decide +kernel

private theorem box34449_2_gram30_run : box34449_2_gram28_right.bind (run row34449Orientation.signs 19 0x8072873282612130321082a62186827386a1a2613270a195705480935491a981945194319031) = box34449_2_gram30_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x8072873282612130321082a62186827386a1a2613270a195705480935491a981945194319031 box34449_2_gram30_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x8072873282612130321082a62186827386a1a2613270 box34449_2_gram30_run8_eq (box34449_2_gram30_run16_eq))

def box34449_2_gram30 : Tree 11 := .close 19 0x8072873282612130321082a62186827386a1a2613270a195705480935491a981945194319031
private theorem box34449_2_gram30_checked : box34449_2_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram30_run (by decide +kernel)

def box34449_2_gram28 : Tree 11 := .split 3 0x857376818793 1 9 (118038431887946) box34449_2_gram29 box34449_2_gram30
private theorem box34449_2_gram28_checked : box34449_2_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box34449_2_gram28_run box34449_2_gram28_left_eq box34449_2_gram28_right_eq box34449_2_gram29_checked box34449_2_gram30_checked

private def box34449_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram27_right.bind (run row34449Orientation.signs 8 0x9074943190319130931090747093907394319031))).map Grid.toRows)
private def box34449_2_gram31_run0 : Option (Grid 11) := box34449_2_gram31_run0Rows.map Grid.ofRows
private theorem box34449_2_gram31_run0_eq : (box34449_2_gram27_right.bind (run row34449Orientation.signs 8 0x9074943190319130931090747093907394319031)) = box34449_2_gram31_run0 := by decide +kernel

private def box34449_2_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram31_run0.bind (run row34449Orientation.signs 2 0x90749431))).map Grid.toRows)
private def box34449_2_gram31_run8 : Option (Grid 11) := box34449_2_gram31_run8Rows.map Grid.ofRows
private theorem box34449_2_gram31_run8_eq : (box34449_2_gram31_run0.bind (run row34449Orientation.signs 2 0x90749431)) = box34449_2_gram31_run8 := by decide +kernel

private theorem box34449_2_gram31_run : box34449_2_gram27_right.bind (run row34449Orientation.signs 10 0x9074943190319130931090747093907394319031) = box34449_2_gram31_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9074943190319130931090747093907394319031 box34449_2_gram31_run0_eq (box34449_2_gram31_run8_eq)

def box34449_2_gram31 : Tree 11 := .close 10 0x9074943190319130931090747093907394319031
private theorem box34449_2_gram31_checked : box34449_2_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram31_run (by decide +kernel)

def box34449_2_gram27 : Tree 11 := .split 2 0x71959051 3 9 (-34910738040442) box34449_2_gram28 box34449_2_gram31
private theorem box34449_2_gram27_checked : box34449_2_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box34449_2_gram27_run box34449_2_gram27_left_eq box34449_2_gram27_right_eq box34449_2_gram28_checked box34449_2_gram31_checked

private def box34449_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram26_right.bind (run row34449Orientation.signs 8 0x826186a1213082a6a19586a1a981a2613270a19570545491a9819451))).map Grid.toRows)
private def box34449_2_gram32_run0 : Option (Grid 11) := box34449_2_gram32_run0Rows.map Grid.ofRows
private theorem box34449_2_gram32_run0_eq : (box34449_2_gram26_right.bind (run row34449Orientation.signs 8 0x826186a1213082a6a19586a1a981a2613270a19570545491a9819451)) = box34449_2_gram32_run0 := by decide +kernel

private def box34449_2_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram32_run0.bind (run row34449Orientation.signs 6 0x826186a1213082a6a19586a1))).map Grid.toRows)
private def box34449_2_gram32_run8 : Option (Grid 11) := box34449_2_gram32_run8Rows.map Grid.ofRows
private theorem box34449_2_gram32_run8_eq : (box34449_2_gram32_run0.bind (run row34449Orientation.signs 6 0x826186a1213082a6a19586a1)) = box34449_2_gram32_run8 := by decide +kernel

private theorem box34449_2_gram32_run : box34449_2_gram26_right.bind (run row34449Orientation.signs 14 0x826186a1213082a6a19586a1a981a2613270a19570545491a9819451) = box34449_2_gram32_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x826186a1213082a6a19586a1a981a2613270a19570545491a9819451 box34449_2_gram32_run0_eq (box34449_2_gram32_run8_eq)

private def box34449_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram32_run8 0 0 3 9 (-34910738040442) false).map Grid.toRows)
private def box34449_2_gram32_left : Option (Grid 11) := box34449_2_gram32_leftRows.map Grid.ofRows
private theorem box34449_2_gram32_left_eq : splitChild? row34449Orientation.signs box34449_2_gram32_run8 0 0 3 9 (-34910738040442) false = box34449_2_gram32_left := by decide +kernel

private def box34449_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_2_gram32_run8 0 0 3 9 (-34910738040442) true).map Grid.toRows)
private def box34449_2_gram32_right : Option (Grid 11) := box34449_2_gram32_rightRows.map Grid.ofRows
private theorem box34449_2_gram32_right_eq : splitChild? row34449Orientation.signs box34449_2_gram32_run8 0 0 3 9 (-34910738040442) true = box34449_2_gram32_right := by decide +kernel

private def box34449_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram32_left.bind (run row34449Orientation.signs 8 0x70627681608160212130329892877054879380939043549190419431))).map Grid.toRows)
private def box34449_2_gram33_run0 : Option (Grid 11) := box34449_2_gram33_run0Rows.map Grid.ofRows
private theorem box34449_2_gram33_run0_eq : (box34449_2_gram32_left.bind (run row34449Orientation.signs 8 0x70627681608160212130329892877054879380939043549190419431)) = box34449_2_gram33_run0 := by decide +kernel

private def box34449_2_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram33_run0.bind (run row34449Orientation.signs 6 0x706276816081602121303298))).map Grid.toRows)
private def box34449_2_gram33_run8 : Option (Grid 11) := box34449_2_gram33_run8Rows.map Grid.ofRows
private theorem box34449_2_gram33_run8_eq : (box34449_2_gram33_run0.bind (run row34449Orientation.signs 6 0x706276816081602121303298)) = box34449_2_gram33_run8 := by decide +kernel

private theorem box34449_2_gram33_run : box34449_2_gram32_left.bind (run row34449Orientation.signs 14 0x70627681608160212130329892877054879380939043549190419431) = box34449_2_gram33_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x70627681608160212130329892877054879380939043549190419431 box34449_2_gram33_run0_eq (box34449_2_gram33_run8_eq)

def box34449_2_gram33 : Tree 11 := .close 14 0x70627681608160212130329892877054879380939043549190419431
private theorem box34449_2_gram33_checked : box34449_2_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box34449_2_gram33_run (by decide +kernel)

private def box34449_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_2_gram32_right.bind (run row34449Orientation.signs 8 0x3120329821a592735273327070547593))).map Grid.toRows)
private def box34449_2_gram34_run0 : Option (Grid 11) := box34449_2_gram34_run0Rows.map Grid.ofRows
private theorem box34449_2_gram34_run0_eq : (box34449_2_gram32_right.bind (run row34449Orientation.signs 8 0x3120329821a592735273327070547593)) = box34449_2_gram34_run0 := by decide +kernel

private theorem box34449_2_gram34_run : box34449_2_gram32_right.bind (run row34449Orientation.signs 8 0x3120329821a592735273327070547593) = box34449_2_gram34_run0 :=
  box34449_2_gram34_run0_eq

def box34449_2_gram34 : Tree 11 := .close 8 0x3120329821a592735273327070547593
private theorem box34449_2_gram34_checked : box34449_2_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box34449_2_gram34_run (by decide +kernel)

def box34449_2_gram32 : Tree 11 := .split 14 0x826186a1213082a6a19586a1a981a2613270a19570545491a9819451 3 9 (-34910738040442) box34449_2_gram33 box34449_2_gram34
private theorem box34449_2_gram32_checked : box34449_2_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram32_run box34449_2_gram32_left_eq box34449_2_gram32_right_eq box34449_2_gram33_checked box34449_2_gram34_checked

def box34449_2_gram26 : Tree 11 := .split 5 0x50735297759392739073 1 9 (143861397634743) box34449_2_gram27 box34449_2_gram32
private theorem box34449_2_gram26_checked : box34449_2_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram26_run box34449_2_gram26_left_eq box34449_2_gram26_right_eq box34449_2_gram27_checked box34449_2_gram32_checked

def box34449_2_gram18 : Tree 11 := .split 0 0x0 3 9 (-80897872926919) box34449_2_gram19 box34449_2_gram26
private theorem box34449_2_gram18_checked : box34449_2_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_2_gram18_run box34449_2_gram18_left_eq box34449_2_gram18_right_eq box34449_2_gram19_checked box34449_2_gram26_checked

def box34449_2_gram0 : Tree 11 := .split 8 0x703221303210a1657043604121303210 1 9 (92215466141150) box34449_2_gram1 box34449_2_gram18
private theorem box34449_2_gram0_checked : box34449_2_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_2_start = true :=
  Tree.checkToFrom_split_eq box34449_2_gram0_run box34449_2_gram0_left_eq box34449_2_gram0_right_eq box34449_2_gram1_checked box34449_2_gram18_checked

def box34449_2 : CoherenceTree 11 := .box box34449_2_gram0

theorem box34449_2_checked : box34449_2.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box34449_2_gram0)
    box34449_2_start_eq box34449_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
