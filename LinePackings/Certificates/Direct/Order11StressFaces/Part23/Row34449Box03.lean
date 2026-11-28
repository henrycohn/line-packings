module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (195507329128337, 195937194194333)))).map Grid.toRows)
private def box34449_3_start : Option (Grid 11) := box34449_3_startRows.map Grid.ofRows
private theorem box34449_3_start_eq : (some (angleStart row34449Pattern row34449Cuts (195507329128337, 195937194194333))) = box34449_3_start := by decide +kernel

private def box34449_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_start.bind (run row34449Orientation.signs 8 0x3210703221303210a1657043604121303210))).map Grid.toRows)
private def box34449_3_gram0_run0 : Option (Grid 11) := box34449_3_gram0_run0Rows.map Grid.ofRows
private theorem box34449_3_gram0_run0_eq : (box34449_3_start.bind (run row34449Orientation.signs 8 0x3210703221303210a1657043604121303210)) = box34449_3_gram0_run0 := by decide +kernel

private def box34449_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram0_run0.bind (run row34449Orientation.signs 1 0x3210))).map Grid.toRows)
private def box34449_3_gram0_run8 : Option (Grid 11) := box34449_3_gram0_run8Rows.map Grid.ofRows
private theorem box34449_3_gram0_run8_eq : (box34449_3_gram0_run0.bind (run row34449Orientation.signs 1 0x3210)) = box34449_3_gram0_run8 := by decide +kernel

private theorem box34449_3_gram0_run : box34449_3_start.bind (run row34449Orientation.signs 9 0x3210703221303210a1657043604121303210) = box34449_3_gram0_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x3210703221303210a1657043604121303210 box34449_3_gram0_run0_eq (box34449_3_gram0_run8_eq)

private def box34449_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram0_run8 0 0 1 9 (93026894887998) false).map Grid.toRows)
private def box34449_3_gram0_left : Option (Grid 11) := box34449_3_gram0_leftRows.map Grid.ofRows
private theorem box34449_3_gram0_left_eq : splitChild? row34449Orientation.signs box34449_3_gram0_run8 0 0 1 9 (93026894887998) false = box34449_3_gram0_left := by decide +kernel

private def box34449_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram0_run8 0 0 1 9 (93026894887998) true).map Grid.toRows)
private def box34449_3_gram0_right : Option (Grid 11) := box34449_3_gram0_rightRows.map Grid.ofRows
private theorem box34449_3_gram0_right_eq : splitChild? row34449Orientation.signs box34449_3_gram0_run8 0 0 1 9 (93026894887998) true = box34449_3_gram0_right := by decide +kernel

private theorem box34449_3_gram1_run : box34449_3_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_3_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_3_gram0_left

private def box34449_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram0_left 0 0 3 9 (-93026894887999) false).map Grid.toRows)
private def box34449_3_gram1_left : Option (Grid 11) := box34449_3_gram1_leftRows.map Grid.ofRows
private theorem box34449_3_gram1_left_eq : splitChild? row34449Orientation.signs box34449_3_gram0_left 0 0 3 9 (-93026894887999) false = box34449_3_gram1_left := by decide +kernel

private def box34449_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram0_left 0 0 3 9 (-93026894887999) true).map Grid.toRows)
private def box34449_3_gram1_right : Option (Grid 11) := box34449_3_gram1_rightRows.map Grid.ofRows
private theorem box34449_3_gram1_right_eq : splitChild? row34449Orientation.signs box34449_3_gram0_left 0 0 3 9 (-93026894887999) true = box34449_3_gram1_right := by decide +kernel

private def box34449_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_3_gram2_run0 : Option (Grid 11) := box34449_3_gram2_run0Rows.map Grid.ofRows
private theorem box34449_3_gram2_run0_eq : (box34449_3_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_3_gram2_run0 := by decide +kernel

private theorem box34449_3_gram2_run : box34449_3_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_3_gram2_run0 :=
  box34449_3_gram2_run0_eq

private def box34449_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram2_run0 0 0 1 9 (41571745234831) false).map Grid.toRows)
private def box34449_3_gram2_left : Option (Grid 11) := box34449_3_gram2_leftRows.map Grid.ofRows
private theorem box34449_3_gram2_left_eq : splitChild? row34449Orientation.signs box34449_3_gram2_run0 0 0 1 9 (41571745234831) false = box34449_3_gram2_left := by decide +kernel

private def box34449_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram2_run0 0 0 1 9 (41571745234831) true).map Grid.toRows)
private def box34449_3_gram2_right : Option (Grid 11) := box34449_3_gram2_rightRows.map Grid.ofRows
private theorem box34449_3_gram2_right_eq : splitChild? row34449Orientation.signs box34449_3_gram2_run0 0 0 1 9 (41571745234831) true = box34449_3_gram2_right := by decide +kernel

private theorem box34449_3_gram3_run : box34449_3_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_3_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_3_gram2_left

private def box34449_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram2_left 0 0 3 9 (-144482044541166) false).map Grid.toRows)
private def box34449_3_gram3_left : Option (Grid 11) := box34449_3_gram3_leftRows.map Grid.ofRows
private theorem box34449_3_gram3_left_eq : splitChild? row34449Orientation.signs box34449_3_gram2_left 0 0 3 9 (-144482044541166) false = box34449_3_gram3_left := by decide +kernel

private def box34449_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram2_left 0 0 3 9 (-144482044541166) true).map Grid.toRows)
private def box34449_3_gram3_right : Option (Grid 11) := box34449_3_gram3_rightRows.map Grid.ofRows
private theorem box34449_3_gram3_right_eq : splitChild? row34449Orientation.signs box34449_3_gram2_left 0 0 3 9 (-144482044541166) true = box34449_3_gram3_right := by decide +kernel

private def box34449_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram3_left.bind (run row34449Orientation.signs 8 0x32103287218782a68793a2738273a7538643637284917681327093878793947371437043a3987398a79587937593a953))).map Grid.toRows)
private def box34449_3_gram4_run0 : Option (Grid 11) := box34449_3_gram4_run0Rows.map Grid.ofRows
private theorem box34449_3_gram4_run0_eq : (box34449_3_gram3_left.bind (run row34449Orientation.signs 8 0x32103287218782a68793a2738273a7538643637284917681327093878793947371437043a3987398a79587937593a953)) = box34449_3_gram4_run0 := by decide +kernel

private def box34449_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram4_run0.bind (run row34449Orientation.signs 8 0x32103287218782a68793a2738273a75386436372849176813270938787939473))).map Grid.toRows)
private def box34449_3_gram4_run8 : Option (Grid 11) := box34449_3_gram4_run8Rows.map Grid.ofRows
private theorem box34449_3_gram4_run8_eq : (box34449_3_gram4_run0.bind (run row34449Orientation.signs 8 0x32103287218782a68793a2738273a75386436372849176813270938787939473)) = box34449_3_gram4_run8 := by decide +kernel

private def box34449_3_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram4_run8.bind (run row34449Orientation.signs 8 0x32103287218782a68793a2738273a753))).map Grid.toRows)
private def box34449_3_gram4_run16 : Option (Grid 11) := box34449_3_gram4_run16Rows.map Grid.ofRows
private theorem box34449_3_gram4_run16_eq : (box34449_3_gram4_run8.bind (run row34449Orientation.signs 8 0x32103287218782a68793a2738273a753)) = box34449_3_gram4_run16 := by decide +kernel

private theorem box34449_3_gram4_run : box34449_3_gram3_left.bind (run row34449Orientation.signs 24 0x32103287218782a68793a2738273a7538643637284917681327093878793947371437043a3987398a79587937593a953) = box34449_3_gram4_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x32103287218782a68793a2738273a7538643637284917681327093878793947371437043a3987398a79587937593a953 box34449_3_gram4_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x32103287218782a68793a2738273a75386436372849176813270938787939473 box34449_3_gram4_run8_eq (box34449_3_gram4_run16_eq))

def box34449_3_gram4 : Tree 11 := .close 24 0x32103287218782a68793a2738273a7538643637284917681327093878793947371437043a3987398a79587937593a953
private theorem box34449_3_gram4_checked : box34449_3_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram4_run (by decide +kernel)

private def box34449_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram3_right.bind (run row34449Orientation.signs 5 0x96747681719487939431))).map Grid.toRows)
private def box34449_3_gram5_run0 : Option (Grid 11) := box34449_3_gram5_run0Rows.map Grid.ofRows
private theorem box34449_3_gram5_run0_eq : (box34449_3_gram3_right.bind (run row34449Orientation.signs 5 0x96747681719487939431)) = box34449_3_gram5_run0 := by decide +kernel

private theorem box34449_3_gram5_run : box34449_3_gram3_right.bind (run row34449Orientation.signs 5 0x96747681719487939431) = box34449_3_gram5_run0 :=
  box34449_3_gram5_run0_eq

private def box34449_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram5_run0 0 0 1 9 (15844170408247) false).map Grid.toRows)
private def box34449_3_gram5_left : Option (Grid 11) := box34449_3_gram5_leftRows.map Grid.ofRows
private theorem box34449_3_gram5_left_eq : splitChild? row34449Orientation.signs box34449_3_gram5_run0 0 0 1 9 (15844170408247) false = box34449_3_gram5_left := by decide +kernel

private def box34449_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram5_run0 0 0 1 9 (15844170408247) true).map Grid.toRows)
private def box34449_3_gram5_right : Option (Grid 11) := box34449_3_gram5_rightRows.map Grid.ofRows
private theorem box34449_3_gram5_right_eq : splitChild? row34449Orientation.signs box34449_3_gram5_run0 0 0 1 9 (15844170408247) true = box34449_3_gram5_right := by decide +kernel

private def box34449_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram5_left.bind (run row34449Orientation.signs 8 0x706460727062769171949674968196419431))).map Grid.toRows)
private def box34449_3_gram6_run0 : Option (Grid 11) := box34449_3_gram6_run0Rows.map Grid.ofRows
private theorem box34449_3_gram6_run0_eq : (box34449_3_gram5_left.bind (run row34449Orientation.signs 8 0x706460727062769171949674968196419431)) = box34449_3_gram6_run0 := by decide +kernel

private def box34449_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram6_run0.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_3_gram6_run8 : Option (Grid 11) := box34449_3_gram6_run8Rows.map Grid.ofRows
private theorem box34449_3_gram6_run8_eq : (box34449_3_gram6_run0.bind (run row34449Orientation.signs 1 0x7064)) = box34449_3_gram6_run8 := by decide +kernel

private theorem box34449_3_gram6_run : box34449_3_gram5_left.bind (run row34449Orientation.signs 9 0x706460727062769171949674968196419431) = box34449_3_gram6_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x706460727062769171949674968196419431 box34449_3_gram6_run0_eq (box34449_3_gram6_run8_eq)

def box34449_3_gram6 : Tree 11 := .close 9 0x706460727062769171949674968196419431
private theorem box34449_3_gram6_checked : box34449_3_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram6_run (by decide +kernel)

private def box34449_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram5_right.bind (run row34449Orientation.signs 8 0x762060747064607270627691968171949674869196419431))).map Grid.toRows)
private def box34449_3_gram7_run0 : Option (Grid 11) := box34449_3_gram7_run0Rows.map Grid.ofRows
private theorem box34449_3_gram7_run0_eq : (box34449_3_gram5_right.bind (run row34449Orientation.signs 8 0x762060747064607270627691968171949674869196419431)) = box34449_3_gram7_run0 := by decide +kernel

private def box34449_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram7_run0.bind (run row34449Orientation.signs 4 0x7620607470646072))).map Grid.toRows)
private def box34449_3_gram7_run8 : Option (Grid 11) := box34449_3_gram7_run8Rows.map Grid.ofRows
private theorem box34449_3_gram7_run8_eq : (box34449_3_gram7_run0.bind (run row34449Orientation.signs 4 0x7620607470646072)) = box34449_3_gram7_run8 := by decide +kernel

private theorem box34449_3_gram7_run : box34449_3_gram5_right.bind (run row34449Orientation.signs 12 0x762060747064607270627691968171949674869196419431) = box34449_3_gram7_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x762060747064607270627691968171949674869196419431 box34449_3_gram7_run0_eq (box34449_3_gram7_run8_eq)

def box34449_3_gram7 : Tree 11 := .close 12 0x762060747064607270627691968171949674869196419431
private theorem box34449_3_gram7_checked : box34449_3_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram7_run (by decide +kernel)

def box34449_3_gram5 : Tree 11 := .split 5 0x96747681719487939431 1 9 (15844170408247) box34449_3_gram6 box34449_3_gram7
private theorem box34449_3_gram5_checked : box34449_3_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram5_run box34449_3_gram5_left_eq box34449_3_gram5_right_eq box34449_3_gram6_checked box34449_3_gram7_checked

def box34449_3_gram3 : Tree 11 := .split 0 0x0 3 9 (-144482044541166) box34449_3_gram4 box34449_3_gram5
private theorem box34449_3_gram3_checked : box34449_3_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram3_run box34449_3_gram3_left_eq box34449_3_gram3_right_eq box34449_3_gram4_checked box34449_3_gram5_checked

private def box34449_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_3_gram8_run0 : Option (Grid 11) := box34449_3_gram8_run0Rows.map Grid.ofRows
private theorem box34449_3_gram8_run0_eq : (box34449_3_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_3_gram8_run0 := by decide +kernel

private theorem box34449_3_gram8_run : box34449_3_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_3_gram8_run0 :=
  box34449_3_gram8_run0_eq

private def box34449_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram8_run0 0 0 3 9 (-139446945765796) false).map Grid.toRows)
private def box34449_3_gram8_left : Option (Grid 11) := box34449_3_gram8_leftRows.map Grid.ofRows
private theorem box34449_3_gram8_left_eq : splitChild? row34449Orientation.signs box34449_3_gram8_run0 0 0 3 9 (-139446945765796) false = box34449_3_gram8_left := by decide +kernel

private def box34449_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram8_run0 0 0 3 9 (-139446945765796) true).map Grid.toRows)
private def box34449_3_gram8_right : Option (Grid 11) := box34449_3_gram8_rightRows.map Grid.ofRows
private theorem box34449_3_gram8_right_eq : splitChild? row34449Orientation.signs box34449_3_gram8_run0 0 0 3 9 (-139446945765796) true = box34449_3_gram8_right := by decide +kernel

private def box34449_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram8_left.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a3987398a7958793759380939083a9539031))).map Grid.toRows)
private def box34449_3_gram9_run0 : Option (Grid 11) := box34449_3_gram9_run0Rows.map Grid.ofRows
private theorem box34449_3_gram9_run0_eq : (box34449_3_gram8_left.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a3987398a7958793759380939083a9539031)) = box34449_3_gram9_run0 := by decide +kernel

private def box34449_3_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram9_run0.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a398))).map Grid.toRows)
private def box34449_3_gram9_run8 : Option (Grid 11) := box34449_3_gram9_run8Rows.map Grid.ofRows
private theorem box34449_3_gram9_run8_eq : (box34449_3_gram9_run0.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a398)) = box34449_3_gram9_run8 := by decide +kernel

private def box34449_3_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram9_run8.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a753864363726072706284917681))).map Grid.toRows)
private def box34449_3_gram9_run16 : Option (Grid 11) := box34449_3_gram9_run16Rows.map Grid.ofRows
private theorem box34449_3_gram9_run16_eq : (box34449_3_gram9_run8.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a753864363726072706284917681)) = box34449_3_gram9_run16 := by decide +kernel

private def box34449_3_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram9_run16.bind (run row34449Orientation.signs 7 0x208782a6706487938093a2738273))).map Grid.toRows)
private def box34449_3_gram9_run24 : Option (Grid 11) := box34449_3_gram9_run24Rows.map Grid.ofRows
private theorem box34449_3_gram9_run24_eq : (box34449_3_gram9_run16.bind (run row34449Orientation.signs 7 0x208782a6706487938093a2738273)) = box34449_3_gram9_run24 := by decide +kernel

private theorem box34449_3_gram9_run : box34449_3_gram8_left.bind (run row34449Orientation.signs 31 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a3987398a7958793759380939083a9539031) = box34449_3_gram9_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a3987398a7958793759380939083a9539031 box34449_3_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 15 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a398 box34449_3_gram9_run8_eq (run_from_eq row34449Orientation.signs 8 7 0x208782a6706487938093a27382739073a753864363726072706284917681 box34449_3_gram9_run16_eq (box34449_3_gram9_run24_eq)))

def box34449_3_gram9 : Tree 11 := .close 31 0x208782a6706487938093a27382739073a7538643637260727062849176813270938787939473714370436081a3987398a7958793759380939083a9539031
private theorem box34449_3_gram9_checked : box34449_3_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram9_run (by decide +kernel)

private def box34449_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_3_gram10_run0 : Option (Grid 11) := box34449_3_gram10_run0Rows.map Grid.ofRows
private theorem box34449_3_gram10_run0_eq : (box34449_3_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_3_gram10_run0 := by decide +kernel

private theorem box34449_3_gram10_run : box34449_3_gram8_right.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_3_gram10_run0 :=
  box34449_3_gram10_run0_eq

private def box34449_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram10_run0 0 0 1 9 (67299320061414) false).map Grid.toRows)
private def box34449_3_gram10_left : Option (Grid 11) := box34449_3_gram10_leftRows.map Grid.ofRows
private theorem box34449_3_gram10_left_eq : splitChild? row34449Orientation.signs box34449_3_gram10_run0 0 0 1 9 (67299320061414) false = box34449_3_gram10_left := by decide +kernel

private def box34449_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram10_run0 0 0 1 9 (67299320061414) true).map Grid.toRows)
private def box34449_3_gram10_right : Option (Grid 11) := box34449_3_gram10_rightRows.map Grid.ofRows
private theorem box34449_3_gram10_right_eq : splitChild? row34449Orientation.signs box34449_3_gram10_run0 0 0 1 9 (67299320061414) true = box34449_3_gram10_right := by decide +kernel

private def box34449_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram10_left.bind (run row34449Orientation.signs 8 0x7691968165a8967486918591768196a58195a98571949674859190419431))).map Grid.toRows)
private def box34449_3_gram11_run0 : Option (Grid 11) := box34449_3_gram11_run0Rows.map Grid.ofRows
private theorem box34449_3_gram11_run0_eq : (box34449_3_gram10_left.bind (run row34449Orientation.signs 8 0x7691968165a8967486918591768196a58195a98571949674859190419431)) = box34449_3_gram11_run0 := by decide +kernel

private def box34449_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram11_run0.bind (run row34449Orientation.signs 7 0x7691968165a89674869185917681))).map Grid.toRows)
private def box34449_3_gram11_run8 : Option (Grid 11) := box34449_3_gram11_run8Rows.map Grid.ofRows
private theorem box34449_3_gram11_run8_eq : (box34449_3_gram11_run0.bind (run row34449Orientation.signs 7 0x7691968165a89674869185917681)) = box34449_3_gram11_run8 := by decide +kernel

private theorem box34449_3_gram11_run : box34449_3_gram10_left.bind (run row34449Orientation.signs 15 0x7691968165a8967486918591768196a58195a98571949674859190419431) = box34449_3_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x7691968165a8967486918591768196a58195a98571949674859190419431 box34449_3_gram11_run0_eq (box34449_3_gram11_run8_eq)

private def box34449_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram11_run8 0 0 3 9 (-116236920326898) false).map Grid.toRows)
private def box34449_3_gram11_left : Option (Grid 11) := box34449_3_gram11_leftRows.map Grid.ofRows
private theorem box34449_3_gram11_left_eq : splitChild? row34449Orientation.signs box34449_3_gram11_run8 0 0 3 9 (-116236920326898) false = box34449_3_gram11_left := by decide +kernel

private def box34449_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram11_run8 0 0 3 9 (-116236920326898) true).map Grid.toRows)
private def box34449_3_gram11_right : Option (Grid 11) := box34449_3_gram11_rightRows.map Grid.ofRows
private theorem box34449_3_gram11_right_eq : splitChild? row34449Orientation.signs box34449_3_gram11_run8 0 0 3 9 (-116236920326898) true = box34449_3_gram11_right := by decide +kernel

private def box34449_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram11_left.bind (run row34449Orientation.signs 8 0x7062769196816081967176407140713086a570648093907360727062769165916081718073987194967487938093709394319031))).map Grid.toRows)
private def box34449_3_gram12_run0 : Option (Grid 11) := box34449_3_gram12_run0Rows.map Grid.ofRows
private theorem box34449_3_gram12_run0_eq : (box34449_3_gram11_left.bind (run row34449Orientation.signs 8 0x7062769196816081967176407140713086a570648093907360727062769165916081718073987194967487938093709394319031)) = box34449_3_gram12_run0 := by decide +kernel

private def box34449_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram12_run0.bind (run row34449Orientation.signs 8 0x7062769196816081967176407140713086a5706480939073607270627691659160817180))).map Grid.toRows)
private def box34449_3_gram12_run8 : Option (Grid 11) := box34449_3_gram12_run8Rows.map Grid.ofRows
private theorem box34449_3_gram12_run8_eq : (box34449_3_gram12_run0.bind (run row34449Orientation.signs 8 0x7062769196816081967176407140713086a5706480939073607270627691659160817180)) = box34449_3_gram12_run8 := by decide +kernel

private def box34449_3_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram12_run8.bind (run row34449Orientation.signs 8 0x7062769196816081967176407140713086a57064))).map Grid.toRows)
private def box34449_3_gram12_run16 : Option (Grid 11) := box34449_3_gram12_run16Rows.map Grid.ofRows
private theorem box34449_3_gram12_run16_eq : (box34449_3_gram12_run8.bind (run row34449Orientation.signs 8 0x7062769196816081967176407140713086a57064)) = box34449_3_gram12_run16 := by decide +kernel

private def box34449_3_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram12_run16.bind (run row34449Orientation.signs 2 0x70627691))).map Grid.toRows)
private def box34449_3_gram12_run24 : Option (Grid 11) := box34449_3_gram12_run24Rows.map Grid.ofRows
private theorem box34449_3_gram12_run24_eq : (box34449_3_gram12_run16.bind (run row34449Orientation.signs 2 0x70627691)) = box34449_3_gram12_run24 := by decide +kernel

private theorem box34449_3_gram12_run : box34449_3_gram11_left.bind (run row34449Orientation.signs 26 0x7062769196816081967176407140713086a570648093907360727062769165916081718073987194967487938093709394319031) = box34449_3_gram12_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x7062769196816081967176407140713086a570648093907360727062769165916081718073987194967487938093709394319031 box34449_3_gram12_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x7062769196816081967176407140713086a5706480939073607270627691659160817180 box34449_3_gram12_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x7062769196816081967176407140713086a57064 box34449_3_gram12_run16_eq (box34449_3_gram12_run24_eq)))

def box34449_3_gram12 : Tree 11 := .close 26 0x7062769196816081967176407140713086a570648093907360727062769165916081718073987194967487938093709394319031
private theorem box34449_3_gram12_checked : box34449_3_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram12_run (by decide +kernel)

private def box34449_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram11_right.bind (run row34449Orientation.signs 7 0x7064607270627691719470939431))).map Grid.toRows)
private def box34449_3_gram13_run0 : Option (Grid 11) := box34449_3_gram13_run0Rows.map Grid.ofRows
private theorem box34449_3_gram13_run0_eq : (box34449_3_gram11_right.bind (run row34449Orientation.signs 7 0x7064607270627691719470939431)) = box34449_3_gram13_run0 := by decide +kernel

private theorem box34449_3_gram13_run : box34449_3_gram11_right.bind (run row34449Orientation.signs 7 0x7064607270627691719470939431) = box34449_3_gram13_run0 :=
  box34449_3_gram13_run0_eq

def box34449_3_gram13 : Tree 11 := .close 7 0x7064607270627691719470939431
private theorem box34449_3_gram13_checked : box34449_3_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram13_run (by decide +kernel)

def box34449_3_gram11 : Tree 11 := .split 15 0x7691968165a8967486918591768196a58195a98571949674859190419431 3 9 (-116236920326898) box34449_3_gram12 box34449_3_gram13
private theorem box34449_3_gram11_checked : box34449_3_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram11_run box34449_3_gram11_left_eq box34449_3_gram11_right_eq box34449_3_gram12_checked box34449_3_gram13_checked

private def box34449_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram10_right.bind (run row34449Orientation.signs 2 0x81958591))).map Grid.toRows)
private def box34449_3_gram14_run0 : Option (Grid 11) := box34449_3_gram14_run0Rows.map Grid.ofRows
private theorem box34449_3_gram14_run0_eq : (box34449_3_gram10_right.bind (run row34449Orientation.signs 2 0x81958591)) = box34449_3_gram14_run0 := by decide +kernel

private theorem box34449_3_gram14_run : box34449_3_gram10_right.bind (run row34449Orientation.signs 2 0x81958591) = box34449_3_gram14_run0 :=
  box34449_3_gram14_run0_eq

private def box34449_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram14_run0 0 0 3 9 (-116236920326898) false).map Grid.toRows)
private def box34449_3_gram14_left : Option (Grid 11) := box34449_3_gram14_leftRows.map Grid.ofRows
private theorem box34449_3_gram14_left_eq : splitChild? row34449Orientation.signs box34449_3_gram14_run0 0 0 3 9 (-116236920326898) false = box34449_3_gram14_left := by decide +kernel

private def box34449_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram14_run0 0 0 3 9 (-116236920326898) true).map Grid.toRows)
private def box34449_3_gram14_right : Option (Grid 11) := box34449_3_gram14_rightRows.map Grid.ofRows
private theorem box34449_3_gram14_right_eq : splitChild? row34449Orientation.signs box34449_3_gram14_run0 0 0 3 9 (-116236920326898) true = box34449_3_gram14_right := by decide +kernel

private def box34449_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram14_left.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031a798a3987398539887938093a9539031))).map Grid.toRows)
private def box34449_3_gram15_run0 : Option (Grid 11) := box34449_3_gram15_run0Rows.map Grid.ofRows
private theorem box34449_3_gram15_run0_eq : (box34449_3_gram14_left.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031a798a3987398539887938093a9539031)) = box34449_3_gram15_run0 := by decide +kernel

private def box34449_3_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram15_run0.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031))).map Grid.toRows)
private def box34449_3_gram15_run8 : Option (Grid 11) := box34449_3_gram15_run8Rows.map Grid.ofRows
private theorem box34449_3_gram15_run8_eq : (box34449_3_gram15_run0.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031)) = box34449_3_gram15_run8 := by decide +kernel

private def box34449_3_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram15_run8.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a1958793))).map Grid.toRows)
private def box34449_3_gram15_run16 : Option (Grid 11) := box34449_3_gram15_run16Rows.map Grid.ofRows
private theorem box34449_3_gram15_run16_eq : (box34449_3_gram15_run8.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a1958793)) = box34449_3_gram15_run16 := by decide +kernel

private def box34449_3_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram15_run16.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073))).map Grid.toRows)
private def box34449_3_gram15_run24 : Option (Grid 11) := box34449_3_gram15_run24Rows.map Grid.ofRows
private theorem box34449_3_gram15_run24_eq : (box34449_3_gram15_run16.bind (run row34449Orientation.signs 8 0xa7627681a281a2618261879086702160764061406074827390738073)) = box34449_3_gram15_run24 := by decide +kernel

private def box34449_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram15_run24.bind (run row34449Orientation.signs 6 0xa7627681a281a26182618790))).map Grid.toRows)
private def box34449_3_gram15_run32 : Option (Grid 11) := box34449_3_gram15_run32Rows.map Grid.ofRows
private theorem box34449_3_gram15_run32_eq : (box34449_3_gram15_run24.bind (run row34449Orientation.signs 6 0xa7627681a281a26182618790)) = box34449_3_gram15_run32 := by decide +kernel

private theorem box34449_3_gram15_run : box34449_3_gram14_left.bind (run row34449Orientation.signs 38 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031a798a3987398539887938093a9539031) = box34449_3_gram15_run32 :=
  run_from_eq row34449Orientation.signs 8 30 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031a798a3987398539887938093a9539031 box34449_3_gram15_run0_eq (run_from_eq row34449Orientation.signs 8 22 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031 box34449_3_gram15_run8_eq (run_from_eq row34449Orientation.signs 8 14 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a1958793 box34449_3_gram15_run16_eq (run_from_eq row34449Orientation.signs 8 6 0xa7627681a281a2618261879086702160764061406074827390738073 box34449_3_gram15_run24_eq (box34449_3_gram15_run32_eq))))

def box34449_3_gram15 : Tree 11 := .close 38 0xa7627681a281a2618261879086702160764061406074827390738073a7536072706276816081a398a195879375938073a95370437062768160818031a798a3987398539887938093a9539031
private theorem box34449_3_gram15_checked : box34449_3_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram15_run (by decide +kernel)

private def box34449_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram14_right.bind (run row34449Orientation.signs 8 0x861086a56574807360727062768160815431539871958793759380937093549194319031))).map Grid.toRows)
private def box34449_3_gram16_run0 : Option (Grid 11) := box34449_3_gram16_run0Rows.map Grid.ofRows
private theorem box34449_3_gram16_run0_eq : (box34449_3_gram14_right.bind (run row34449Orientation.signs 8 0x861086a56574807360727062768160815431539871958793759380937093549194319031)) = box34449_3_gram16_run0 := by decide +kernel

private def box34449_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram16_run0.bind (run row34449Orientation.signs 8 0x861086a565748073607270627681608154315398))).map Grid.toRows)
private def box34449_3_gram16_run8 : Option (Grid 11) := box34449_3_gram16_run8Rows.map Grid.ofRows
private theorem box34449_3_gram16_run8_eq : (box34449_3_gram16_run0.bind (run row34449Orientation.signs 8 0x861086a565748073607270627681608154315398)) = box34449_3_gram16_run8 := by decide +kernel

private def box34449_3_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram16_run8.bind (run row34449Orientation.signs 2 0x861086a5))).map Grid.toRows)
private def box34449_3_gram16_run16 : Option (Grid 11) := box34449_3_gram16_run16Rows.map Grid.ofRows
private theorem box34449_3_gram16_run16_eq : (box34449_3_gram16_run8.bind (run row34449Orientation.signs 2 0x861086a5)) = box34449_3_gram16_run16 := by decide +kernel

private theorem box34449_3_gram16_run : box34449_3_gram14_right.bind (run row34449Orientation.signs 18 0x861086a56574807360727062768160815431539871958793759380937093549194319031) = box34449_3_gram16_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x861086a56574807360727062768160815431539871958793759380937093549194319031 box34449_3_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x861086a565748073607270627681608154315398 box34449_3_gram16_run8_eq (box34449_3_gram16_run16_eq))

def box34449_3_gram16 : Tree 11 := .close 18 0x861086a56574807360727062768160815431539871958793759380937093549194319031
private theorem box34449_3_gram16_checked : box34449_3_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram16_run (by decide +kernel)

def box34449_3_gram14 : Tree 11 := .split 2 0x81958591 3 9 (-116236920326898) box34449_3_gram15 box34449_3_gram16
private theorem box34449_3_gram14_checked : box34449_3_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram14_run box34449_3_gram14_left_eq box34449_3_gram14_right_eq box34449_3_gram15_checked box34449_3_gram16_checked

def box34449_3_gram10 : Tree 11 := .split 3 0x857376818793 1 9 (67299320061414) box34449_3_gram11 box34449_3_gram14
private theorem box34449_3_gram10_checked : box34449_3_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram10_run box34449_3_gram10_left_eq box34449_3_gram10_right_eq box34449_3_gram11_checked box34449_3_gram14_checked

def box34449_3_gram8 : Tree 11 := .split 1 0x9341 3 9 (-139446945765796) box34449_3_gram9 box34449_3_gram10
private theorem box34449_3_gram8_checked : box34449_3_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram8_run box34449_3_gram8_left_eq box34449_3_gram8_right_eq box34449_3_gram9_checked box34449_3_gram10_checked

def box34449_3_gram2 : Tree 11 := .split 1 0x9083 1 9 (41571745234831) box34449_3_gram3 box34449_3_gram8
private theorem box34449_3_gram2_checked : box34449_3_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram2_run box34449_3_gram2_left_eq box34449_3_gram2_right_eq box34449_3_gram3_checked box34449_3_gram8_checked

private def box34449_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram1_right.bind (run row34449Orientation.signs 4 0x7195759390739431))).map Grid.toRows)
private def box34449_3_gram17_run0 : Option (Grid 11) := box34449_3_gram17_run0Rows.map Grid.ofRows
private theorem box34449_3_gram17_run0_eq : (box34449_3_gram1_right.bind (run row34449Orientation.signs 4 0x7195759390739431)) = box34449_3_gram17_run0 := by decide +kernel

private theorem box34449_3_gram17_run : box34449_3_gram1_right.bind (run row34449Orientation.signs 4 0x7195759390739431) = box34449_3_gram17_run0 :=
  box34449_3_gram17_run0_eq

private def box34449_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram17_run0 0 0 3 9 (-41571745234832) false).map Grid.toRows)
private def box34449_3_gram17_left : Option (Grid 11) := box34449_3_gram17_leftRows.map Grid.ofRows
private theorem box34449_3_gram17_left_eq : splitChild? row34449Orientation.signs box34449_3_gram17_run0 0 0 3 9 (-41571745234832) false = box34449_3_gram17_left := by decide +kernel

private def box34449_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram17_run0 0 0 3 9 (-41571745234832) true).map Grid.toRows)
private def box34449_3_gram17_right : Option (Grid 11) := box34449_3_gram17_rightRows.map Grid.ofRows
private theorem box34449_3_gram17_right_eq : splitChild? row34449Orientation.signs box34449_3_gram17_run0 0 0 3 9 (-41571745234832) true = box34449_3_gram17_right := by decide +kernel

private def box34449_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram17_left.bind (run row34449Orientation.signs 2 0x87939043))).map Grid.toRows)
private def box34449_3_gram18_run0 : Option (Grid 11) := box34449_3_gram18_run0Rows.map Grid.ofRows
private theorem box34449_3_gram18_run0_eq : (box34449_3_gram17_left.bind (run row34449Orientation.signs 2 0x87939043)) = box34449_3_gram18_run0 := by decide +kernel

private theorem box34449_3_gram18_run : box34449_3_gram17_left.bind (run row34449Orientation.signs 2 0x87939043) = box34449_3_gram18_run0 :=
  box34449_3_gram18_run0_eq

private def box34449_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram18_run0 0 0 1 9 (41571745234831) false).map Grid.toRows)
private def box34449_3_gram18_left : Option (Grid 11) := box34449_3_gram18_leftRows.map Grid.ofRows
private theorem box34449_3_gram18_left_eq : splitChild? row34449Orientation.signs box34449_3_gram18_run0 0 0 1 9 (41571745234831) false = box34449_3_gram18_left := by decide +kernel

private def box34449_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram18_run0 0 0 1 9 (41571745234831) true).map Grid.toRows)
private def box34449_3_gram18_right : Option (Grid 11) := box34449_3_gram18_rightRows.map Grid.ofRows
private theorem box34449_3_gram18_right_eq : splitChild? row34449Orientation.signs box34449_3_gram18_run0 0 0 1 9 (41571745234831) true = box34449_3_gram18_right := by decide +kernel

private def box34449_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram18_left.bind (run row34449Orientation.signs 2 0x30919031))).map Grid.toRows)
private def box34449_3_gram19_run0 : Option (Grid 11) := box34449_3_gram19_run0Rows.map Grid.ofRows
private theorem box34449_3_gram19_run0_eq : (box34449_3_gram18_left.bind (run row34449Orientation.signs 2 0x30919031)) = box34449_3_gram19_run0 := by decide +kernel

private theorem box34449_3_gram19_run : box34449_3_gram18_left.bind (run row34449Orientation.signs 2 0x30919031) = box34449_3_gram19_run0 :=
  box34449_3_gram19_run0_eq

def box34449_3_gram19 : Tree 11 := .close 2 0x30919031
private theorem box34449_3_gram19_checked : box34449_3_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram19_run (by decide +kernel)

private def box34449_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram18_right.bind (run row34449Orientation.signs 8 0x87617140614076206074706460727062607470939073706276819031904387919431))).map Grid.toRows)
private def box34449_3_gram20_run0 : Option (Grid 11) := box34449_3_gram20_run0Rows.map Grid.ofRows
private theorem box34449_3_gram20_run0_eq : (box34449_3_gram18_right.bind (run row34449Orientation.signs 8 0x87617140614076206074706460727062607470939073706276819031904387919431)) = box34449_3_gram20_run0 := by decide +kernel

private def box34449_3_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram20_run0.bind (run row34449Orientation.signs 8 0x876171406140762060747064607270626074))).map Grid.toRows)
private def box34449_3_gram20_run8 : Option (Grid 11) := box34449_3_gram20_run8Rows.map Grid.ofRows
private theorem box34449_3_gram20_run8_eq : (box34449_3_gram20_run0.bind (run row34449Orientation.signs 8 0x876171406140762060747064607270626074)) = box34449_3_gram20_run8 := by decide +kernel

private def box34449_3_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram20_run8.bind (run row34449Orientation.signs 1 0x8761))).map Grid.toRows)
private def box34449_3_gram20_run16 : Option (Grid 11) := box34449_3_gram20_run16Rows.map Grid.ofRows
private theorem box34449_3_gram20_run16_eq : (box34449_3_gram20_run8.bind (run row34449Orientation.signs 1 0x8761)) = box34449_3_gram20_run16 := by decide +kernel

private theorem box34449_3_gram20_run : box34449_3_gram18_right.bind (run row34449Orientation.signs 17 0x87617140614076206074706460727062607470939073706276819031904387919431) = box34449_3_gram20_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x87617140614076206074706460727062607470939073706276819031904387919431 box34449_3_gram20_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x876171406140762060747064607270626074 box34449_3_gram20_run8_eq (box34449_3_gram20_run16_eq))

def box34449_3_gram20 : Tree 11 := .close 17 0x87617140614076206074706460727062607470939073706276819031904387919431
private theorem box34449_3_gram20_checked : box34449_3_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram20_run (by decide +kernel)

def box34449_3_gram18 : Tree 11 := .split 2 0x87939043 1 9 (41571745234831) box34449_3_gram19 box34449_3_gram20
private theorem box34449_3_gram18_checked : box34449_3_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram18_run box34449_3_gram18_left_eq box34449_3_gram18_right_eq box34449_3_gram19_checked box34449_3_gram20_checked

private def box34449_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram17_right.bind (run row34449Orientation.signs 5 0x93212130321021939273))).map Grid.toRows)
private def box34449_3_gram21_run0 : Option (Grid 11) := box34449_3_gram21_run0Rows.map Grid.ofRows
private theorem box34449_3_gram21_run0_eq : (box34449_3_gram17_right.bind (run row34449Orientation.signs 5 0x93212130321021939273)) = box34449_3_gram21_run0 := by decide +kernel

private theorem box34449_3_gram21_run : box34449_3_gram17_right.bind (run row34449Orientation.signs 5 0x93212130321021939273) = box34449_3_gram21_run0 :=
  box34449_3_gram21_run0_eq

def box34449_3_gram21 : Tree 11 := .close 5 0x93212130321021939273
private theorem box34449_3_gram21_checked : box34449_3_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram21_run (by decide +kernel)

def box34449_3_gram17 : Tree 11 := .split 4 0x7195759390739431 3 9 (-41571745234832) box34449_3_gram18 box34449_3_gram21
private theorem box34449_3_gram17_checked : box34449_3_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram17_run box34449_3_gram17_left_eq box34449_3_gram17_right_eq box34449_3_gram18_checked box34449_3_gram21_checked

def box34449_3_gram1 : Tree 11 := .split 0 0x0 3 9 (-93026894887999) box34449_3_gram2 box34449_3_gram17
private theorem box34449_3_gram1_checked : box34449_3_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram1_run box34449_3_gram1_left_eq box34449_3_gram1_right_eq box34449_3_gram2_checked box34449_3_gram17_checked

private theorem box34449_3_gram22_run : box34449_3_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_3_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_3_gram0_right

private def box34449_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram0_right 0 0 3 9 (-80767460350046) false).map Grid.toRows)
private def box34449_3_gram22_left : Option (Grid 11) := box34449_3_gram22_leftRows.map Grid.ofRows
private theorem box34449_3_gram22_left_eq : splitChild? row34449Orientation.signs box34449_3_gram0_right 0 0 3 9 (-80767460350046) false = box34449_3_gram22_left := by decide +kernel

private def box34449_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram0_right 0 0 3 9 (-80767460350046) true).map Grid.toRows)
private def box34449_3_gram22_right : Option (Grid 11) := box34449_3_gram22_rightRows.map Grid.ofRows
private theorem box34449_3_gram22_right_eq : splitChild? row34449Orientation.signs box34449_3_gram0_right 0 0 3 9 (-80767460350046) true = box34449_3_gram22_right := by decide +kernel

private theorem box34449_3_gram23_run : box34449_3_gram22_left.bind (run row34449Orientation.signs 0 0x0) = box34449_3_gram22_left :=
  run_from_zero row34449Orientation.signs 0 box34449_3_gram22_left

private def box34449_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram22_left 0 0 1 9 (138221746246030) false).map Grid.toRows)
private def box34449_3_gram23_left : Option (Grid 11) := box34449_3_gram23_leftRows.map Grid.ofRows
private theorem box34449_3_gram23_left_eq : splitChild? row34449Orientation.signs box34449_3_gram22_left 0 0 1 9 (138221746246030) false = box34449_3_gram23_left := by decide +kernel

private def box34449_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram22_left 0 0 1 9 (138221746246030) true).map Grid.toRows)
private def box34449_3_gram23_right : Option (Grid 11) := box34449_3_gram23_rightRows.map Grid.ofRows
private theorem box34449_3_gram23_right_eq : splitChild? row34449Orientation.signs box34449_3_gram22_left 0 0 1 9 (138221746246030) true = box34449_3_gram23_right := by decide +kernel

private def box34449_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram23_left.bind (run row34449Orientation.signs 4 0x5041549193419431))).map Grid.toRows)
private def box34449_3_gram24_run0 : Option (Grid 11) := box34449_3_gram24_run0Rows.map Grid.ofRows
private theorem box34449_3_gram24_run0_eq : (box34449_3_gram23_left.bind (run row34449Orientation.signs 4 0x5041549193419431)) = box34449_3_gram24_run0 := by decide +kernel

private theorem box34449_3_gram24_run : box34449_3_gram23_left.bind (run row34449Orientation.signs 4 0x5041549193419431) = box34449_3_gram24_run0 :=
  box34449_3_gram24_run0_eq

private def box34449_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram24_run0 0 0 3 9 (-117765652813301) false).map Grid.toRows)
private def box34449_3_gram24_left : Option (Grid 11) := box34449_3_gram24_leftRows.map Grid.ofRows
private theorem box34449_3_gram24_left_eq : splitChild? row34449Orientation.signs box34449_3_gram24_run0 0 0 3 9 (-117765652813301) false = box34449_3_gram24_left := by decide +kernel

private def box34449_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram24_run0 0 0 3 9 (-117765652813301) true).map Grid.toRows)
private def box34449_3_gram24_right : Option (Grid 11) := box34449_3_gram24_rightRows.map Grid.ofRows
private theorem box34449_3_gram24_right_eq : splitChild? row34449Orientation.signs box34449_3_gram24_run0 0 0 3 9 (-117765652813301) true = box34449_3_gram24_right := by decide +kernel

private def box34449_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram24_left.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a398739887937593719380939083a95390419431))).map Grid.toRows)
private def box34449_3_gram25_run0 : Option (Grid 11) := box34449_3_gram25_run0Rows.map Grid.ofRows
private theorem box34449_3_gram25_run0_eq : (box34449_3_gram24_left.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a398739887937593719380939083a95390419431)) = box34449_3_gram25_run0 := by decide +kernel

private def box34449_3_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram25_run0.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a3987398))).map Grid.toRows)
private def box34449_3_gram25_run8 : Option (Grid 11) := box34449_3_gram25_run8Rows.map Grid.ofRows
private theorem box34449_3_gram25_run8_eq : (box34449_3_gram25_run0.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a3987398)) = box34449_3_gram25_run8 := by decide +kernel

private def box34449_3_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram25_run8.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043))).map Grid.toRows)
private def box34449_3_gram25_run16 : Option (Grid 11) := box34449_3_gram25_run16Rows.map Grid.ofRows
private theorem box34449_3_gram25_run16_eq : (box34449_3_gram25_run8.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043)) = box34449_3_gram25_run16 := by decide +kernel

private def box34449_3_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram25_run16.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a9538043))).map Grid.toRows)
private def box34449_3_gram25_run24 : Option (Grid 11) := box34449_3_gram25_run24Rows.map Grid.ofRows
private theorem box34449_3_gram25_run24_eq : (box34449_3_gram25_run16.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a9538043)) = box34449_3_gram25_run24 := by decide +kernel

private def box34449_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram25_run24.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a06187907640))).map Grid.toRows)
private def box34449_3_gram25_run32 : Option (Grid 11) := box34449_3_gram25_run32Rows.map Grid.ofRows
private theorem box34449_3_gram25_run32_eq : (box34449_3_gram25_run24.bind (run row34449Orientation.signs 8 0x70a6a0766074a073a7536072a7627062759176816081a261a06187907640)) = box34449_3_gram25_run32 := by decide +kernel

private def box34449_3_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram25_run32.bind (run row34449Orientation.signs 7 0x70a6a0766074a073a7536072a762))).map Grid.toRows)
private def box34449_3_gram25_run40 : Option (Grid 11) := box34449_3_gram25_run40Rows.map Grid.ofRows
private theorem box34449_3_gram25_run40_eq : (box34449_3_gram25_run32.bind (run row34449Orientation.signs 7 0x70a6a0766074a073a7536072a762)) = box34449_3_gram25_run40 := by decide +kernel

private theorem box34449_3_gram25_run : box34449_3_gram24_left.bind (run row34449Orientation.signs 47 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a398739887937593719380939083a95390419431) = box34449_3_gram25_run40 :=
  run_from_eq row34449Orientation.signs 8 39 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a398739887937593719380939083a95390419431 box34449_3_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 31 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a3987398 box34449_3_gram25_run8_eq (run_from_eq row34449Orientation.signs 8 23 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043 box34449_3_gram25_run16_eq (run_from_eq row34449Orientation.signs 8 15 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a9538043 box34449_3_gram25_run24_eq (run_from_eq row34449Orientation.signs 8 7 0x70a6a0766074a073a7536072a7627062759176816081a261a06187907640 box34449_3_gram25_run32_eq (box34449_3_gram25_run40_eq)))))

def box34449_3_gram25 : Tree 11 := .close 47 0x70a6a0766074a073a7536072a7627062759176816081a261a0618790764071409130a398a195a783a083a953804360727062768160818790849080437043706276816081904184909430a398739887937593719380939083a95390419431
private theorem box34449_3_gram25_checked : box34449_3_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram25_run (by decide +kernel)

private def box34449_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram24_right.bind (run row34449Orientation.signs 6 0x539885738273768187937593))).map Grid.toRows)
private def box34449_3_gram26_run0 : Option (Grid 11) := box34449_3_gram26_run0Rows.map Grid.ofRows
private theorem box34449_3_gram26_run0_eq : (box34449_3_gram24_right.bind (run row34449Orientation.signs 6 0x539885738273768187937593)) = box34449_3_gram26_run0 := by decide +kernel

private theorem box34449_3_gram26_run : box34449_3_gram24_right.bind (run row34449Orientation.signs 6 0x539885738273768187937593) = box34449_3_gram26_run0 :=
  box34449_3_gram26_run0_eq

private def box34449_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram26_run0 0 0 1 9 (115624320567014) false).map Grid.toRows)
private def box34449_3_gram26_left : Option (Grid 11) := box34449_3_gram26_leftRows.map Grid.ofRows
private theorem box34449_3_gram26_left_eq : splitChild? row34449Orientation.signs box34449_3_gram26_run0 0 0 1 9 (115624320567014) false = box34449_3_gram26_left := by decide +kernel

private def box34449_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram26_run0 0 0 1 9 (115624320567014) true).map Grid.toRows)
private def box34449_3_gram26_right : Option (Grid 11) := box34449_3_gram26_rightRows.map Grid.ofRows
private theorem box34449_3_gram26_right_eq : splitChild? row34449Orientation.signs box34449_3_gram26_run0 0 0 1 9 (115624320567014) true = box34449_3_gram26_right := by decide +kernel

private def box34449_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram26_left.bind (run row34449Orientation.signs 8 0x70646072706276816081879086a565749073807360727062768190816081803186a56574809385919051504154318195549190419431))).map Grid.toRows)
private def box34449_3_gram27_run0 : Option (Grid 11) := box34449_3_gram27_run0Rows.map Grid.ofRows
private theorem box34449_3_gram27_run0_eq : (box34449_3_gram26_left.bind (run row34449Orientation.signs 8 0x70646072706276816081879086a565749073807360727062768190816081803186a56574809385919051504154318195549190419431)) = box34449_3_gram27_run0 := by decide +kernel

private def box34449_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram27_run0.bind (run row34449Orientation.signs 8 0x70646072706276816081879086a565749073807360727062768190816081803186a565748093))).map Grid.toRows)
private def box34449_3_gram27_run8 : Option (Grid 11) := box34449_3_gram27_run8Rows.map Grid.ofRows
private theorem box34449_3_gram27_run8_eq : (box34449_3_gram27_run0.bind (run row34449Orientation.signs 8 0x70646072706276816081879086a565749073807360727062768190816081803186a565748093)) = box34449_3_gram27_run8 := by decide +kernel

private def box34449_3_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram27_run8.bind (run row34449Orientation.signs 8 0x70646072706276816081879086a56574907380736072))).map Grid.toRows)
private def box34449_3_gram27_run16 : Option (Grid 11) := box34449_3_gram27_run16Rows.map Grid.ofRows
private theorem box34449_3_gram27_run16_eq : (box34449_3_gram27_run8.bind (run row34449Orientation.signs 8 0x70646072706276816081879086a56574907380736072)) = box34449_3_gram27_run16 := by decide +kernel

private def box34449_3_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram27_run16.bind (run row34449Orientation.signs 3 0x706460727062))).map Grid.toRows)
private def box34449_3_gram27_run24 : Option (Grid 11) := box34449_3_gram27_run24Rows.map Grid.ofRows
private theorem box34449_3_gram27_run24_eq : (box34449_3_gram27_run16.bind (run row34449Orientation.signs 3 0x706460727062)) = box34449_3_gram27_run24 := by decide +kernel

private theorem box34449_3_gram27_run : box34449_3_gram26_left.bind (run row34449Orientation.signs 27 0x70646072706276816081879086a565749073807360727062768190816081803186a56574809385919051504154318195549190419431) = box34449_3_gram27_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x70646072706276816081879086a565749073807360727062768190816081803186a56574809385919051504154318195549190419431 box34449_3_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x70646072706276816081879086a565749073807360727062768190816081803186a565748093 box34449_3_gram27_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x70646072706276816081879086a56574907380736072 box34449_3_gram27_run16_eq (box34449_3_gram27_run24_eq)))

def box34449_3_gram27 : Tree 11 := .close 27 0x70646072706276816081879086a565749073807360727062768190816081803186a56574809385919051504154318195549190419431
private theorem box34449_3_gram27_checked : box34449_3_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram27_run (by decide +kernel)

private def box34449_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram26_right.bind (run row34449Orientation.signs 8 0x61206087218680736072706286a17681608186a5a195657480935491a9819451905190419431))).map Grid.toRows)
private def box34449_3_gram28_run0 : Option (Grid 11) := box34449_3_gram28_run0Rows.map Grid.ofRows
private theorem box34449_3_gram28_run0_eq : (box34449_3_gram26_right.bind (run row34449Orientation.signs 8 0x61206087218680736072706286a17681608186a5a195657480935491a9819451905190419431)) = box34449_3_gram28_run0 := by decide +kernel

private def box34449_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram28_run0.bind (run row34449Orientation.signs 8 0x61206087218680736072706286a17681608186a5a195))).map Grid.toRows)
private def box34449_3_gram28_run8 : Option (Grid 11) := box34449_3_gram28_run8Rows.map Grid.ofRows
private theorem box34449_3_gram28_run8_eq : (box34449_3_gram28_run0.bind (run row34449Orientation.signs 8 0x61206087218680736072706286a17681608186a5a195)) = box34449_3_gram28_run8 := by decide +kernel

private def box34449_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram28_run8.bind (run row34449Orientation.signs 3 0x612060872186))).map Grid.toRows)
private def box34449_3_gram28_run16 : Option (Grid 11) := box34449_3_gram28_run16Rows.map Grid.ofRows
private theorem box34449_3_gram28_run16_eq : (box34449_3_gram28_run8.bind (run row34449Orientation.signs 3 0x612060872186)) = box34449_3_gram28_run16 := by decide +kernel

private theorem box34449_3_gram28_run : box34449_3_gram26_right.bind (run row34449Orientation.signs 19 0x61206087218680736072706286a17681608186a5a195657480935491a9819451905190419431) = box34449_3_gram28_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x61206087218680736072706286a17681608186a5a195657480935491a9819451905190419431 box34449_3_gram28_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x61206087218680736072706286a17681608186a5a195 box34449_3_gram28_run8_eq (box34449_3_gram28_run16_eq))

def box34449_3_gram28 : Tree 11 := .close 19 0x61206087218680736072706286a17681608186a5a195657480935491a9819451905190419431
private theorem box34449_3_gram28_checked : box34449_3_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram28_run (by decide +kernel)

def box34449_3_gram26 : Tree 11 := .split 6 0x539885738273768187937593 1 9 (115624320567014) box34449_3_gram27 box34449_3_gram28
private theorem box34449_3_gram26_checked : box34449_3_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram26_run box34449_3_gram26_left_eq box34449_3_gram26_right_eq box34449_3_gram27_checked box34449_3_gram28_checked

def box34449_3_gram24 : Tree 11 := .split 4 0x5041549193419431 3 9 (-117765652813301) box34449_3_gram25 box34449_3_gram26
private theorem box34449_3_gram24_checked : box34449_3_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram24_run box34449_3_gram24_left_eq box34449_3_gram24_right_eq box34449_3_gram25_checked box34449_3_gram26_checked

private def box34449_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram23_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_3_gram29_run0 : Option (Grid 11) := box34449_3_gram29_run0Rows.map Grid.ofRows
private theorem box34449_3_gram29_run0_eq : (box34449_3_gram23_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_3_gram29_run0 := by decide +kernel

private theorem box34449_3_gram29_run : box34449_3_gram23_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_3_gram29_run0 :=
  box34449_3_gram29_run0_eq

def box34449_3_gram29 : Tree 11 := .close 1 0x9031
private theorem box34449_3_gram29_checked : box34449_3_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram29_run (by decide +kernel)

def box34449_3_gram23 : Tree 11 := .split 0 0x0 1 9 (138221746246030) box34449_3_gram24 box34449_3_gram29
private theorem box34449_3_gram23_checked : box34449_3_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram23_run box34449_3_gram23_left_eq box34449_3_gram23_right_eq box34449_3_gram24_checked box34449_3_gram29_checked

private def box34449_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram22_right.bind (run row34449Orientation.signs 4 0x5073759392739073))).map Grid.toRows)
private def box34449_3_gram30_run0 : Option (Grid 11) := box34449_3_gram30_run0Rows.map Grid.ofRows
private theorem box34449_3_gram30_run0_eq : (box34449_3_gram22_right.bind (run row34449Orientation.signs 4 0x5073759392739073)) = box34449_3_gram30_run0 := by decide +kernel

private theorem box34449_3_gram30_run : box34449_3_gram22_right.bind (run row34449Orientation.signs 4 0x5073759392739073) = box34449_3_gram30_run0 :=
  box34449_3_gram30_run0_eq

private def box34449_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram30_run0 0 0 1 9 (144482044541165) false).map Grid.toRows)
private def box34449_3_gram30_left : Option (Grid 11) := box34449_3_gram30_leftRows.map Grid.ofRows
private theorem box34449_3_gram30_left_eq : splitChild? row34449Orientation.signs box34449_3_gram30_run0 0 0 1 9 (144482044541165) false = box34449_3_gram30_left := by decide +kernel

private def box34449_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram30_run0 0 0 1 9 (144482044541165) true).map Grid.toRows)
private def box34449_3_gram30_right : Option (Grid 11) := box34449_3_gram30_rightRows.map Grid.ofRows
private theorem box34449_3_gram30_right_eq : splitChild? row34449Orientation.signs box34449_3_gram30_run0 0 0 1 9 (144482044541165) true = box34449_3_gram30_right := by decide +kernel

private def box34449_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram30_left.bind (run row34449Orientation.signs 2 0x71959051))).map Grid.toRows)
private def box34449_3_gram31_run0 : Option (Grid 11) := box34449_3_gram31_run0Rows.map Grid.ofRows
private theorem box34449_3_gram31_run0_eq : (box34449_3_gram30_left.bind (run row34449Orientation.signs 2 0x71959051)) = box34449_3_gram31_run0 := by decide +kernel

private theorem box34449_3_gram31_run : box34449_3_gram30_left.bind (run row34449Orientation.signs 2 0x71959051) = box34449_3_gram31_run0 :=
  box34449_3_gram31_run0_eq

private def box34449_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram31_run0 0 0 3 9 (-35442027965855) false).map Grid.toRows)
private def box34449_3_gram31_left : Option (Grid 11) := box34449_3_gram31_leftRows.map Grid.ofRows
private theorem box34449_3_gram31_left_eq : splitChild? row34449Orientation.signs box34449_3_gram31_run0 0 0 3 9 (-35442027965855) false = box34449_3_gram31_left := by decide +kernel

private def box34449_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram31_run0 0 0 3 9 (-35442027965855) true).map Grid.toRows)
private def box34449_3_gram31_right : Option (Grid 11) := box34449_3_gram31_rightRows.map Grid.ofRows
private theorem box34449_3_gram31_right_eq : splitChild? row34449Orientation.signs box34449_3_gram31_run0 0 0 3 9 (-35442027965855) true = box34449_3_gram31_right := by decide +kernel

private def box34449_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram31_left.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_3_gram32_run0 : Option (Grid 11) := box34449_3_gram32_run0Rows.map Grid.ofRows
private theorem box34449_3_gram32_run0_eq : (box34449_3_gram31_left.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_3_gram32_run0 := by decide +kernel

private theorem box34449_3_gram32_run : box34449_3_gram31_left.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_3_gram32_run0 :=
  box34449_3_gram32_run0_eq

private def box34449_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram32_run0 0 0 1 9 (118754469714581) false).map Grid.toRows)
private def box34449_3_gram32_left : Option (Grid 11) := box34449_3_gram32_leftRows.map Grid.ofRows
private theorem box34449_3_gram32_left_eq : splitChild? row34449Orientation.signs box34449_3_gram32_run0 0 0 1 9 (118754469714581) false = box34449_3_gram32_left := by decide +kernel

private def box34449_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram32_run0 0 0 1 9 (118754469714581) true).map Grid.toRows)
private def box34449_3_gram32_right : Option (Grid 11) := box34449_3_gram32_rightRows.map Grid.ofRows
private theorem box34449_3_gram32_right_eq : splitChild? row34449Orientation.signs box34449_3_gram32_run0 0 0 1 9 (118754469714581) true = box34449_3_gram32_right := by decide +kernel

private def box34449_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram32_left.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a9817681867132909640819571959674709394319031))).map Grid.toRows)
private def box34449_3_gram33_run0 : Option (Grid 11) := box34449_3_gram33_run0Rows.map Grid.ofRows
private theorem box34449_3_gram33_run0_eq : (box34449_3_gram32_left.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a9817681867132909640819571959674709394319031)) = box34449_3_gram33_run0 := by decide +kernel

private def box34449_3_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram33_run0.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a98176818671))).map Grid.toRows)
private def box34449_3_gram33_run8 : Option (Grid 11) := box34449_3_gram33_run8Rows.map Grid.ofRows
private theorem box34449_3_gram33_run8_eq : (box34449_3_gram33_run0.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a98176818671)) = box34449_3_gram33_run8 := by decide +kernel

private def box34449_3_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram33_run8.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a9859273))).map Grid.toRows)
private def box34449_3_gram33_run16 : Option (Grid 11) := box34449_3_gram33_run16Rows.map Grid.ofRows
private theorem box34449_3_gram33_run16_eq : (box34449_3_gram33_run8.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a9859273)) = box34449_3_gram33_run16 := by decide +kernel

private def box34449_3_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram33_run16.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a2613290))).map Grid.toRows)
private def box34449_3_gram33_run24 : Option (Grid 11) := box34449_3_gram33_run24Rows.map Grid.ofRows
private theorem box34449_3_gram33_run24_eq : (box34449_3_gram33_run16.bind (run row34449Orientation.signs 8 0xa783a392a962a7627691a29196818671a2613290)) = box34449_3_gram33_run24 := by decide +kernel

private def box34449_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram33_run24.bind (run row34449Orientation.signs 2 0xa783a392))).map Grid.toRows)
private def box34449_3_gram33_run32 : Option (Grid 11) := box34449_3_gram33_run32Rows.map Grid.ofRows
private theorem box34449_3_gram33_run32_eq : (box34449_3_gram33_run24.bind (run row34449Orientation.signs 2 0xa783a392)) = box34449_3_gram33_run32 := by decide +kernel

private theorem box34449_3_gram33_run : box34449_3_gram32_left.bind (run row34449Orientation.signs 34 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a9817681867132909640819571959674709394319031) = box34449_3_gram33_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a9817681867132909640819571959674709394319031 box34449_3_gram33_run0_eq (run_from_eq row34449Orientation.signs 8 18 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a98176818671 box34449_3_gram33_run8_eq (run_from_eq row34449Orientation.signs 8 10 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a9859273 box34449_3_gram33_run16_eq (run_from_eq row34449Orientation.signs 8 2 0xa783a392a962a7627691a29196818671a2613290 box34449_3_gram33_run24_eq (box34449_3_gram33_run32_eq))))

def box34449_3_gram33 : Tree 11 := .close 34 0xa783a392a962a7627691a29196818671a261329096707640213096a886a5a195a985927390736072703285916591a9817681867132909640819571959674709394319031
private theorem box34449_3_gram33_checked : box34449_3_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram33_run (by decide +kernel)

private def box34449_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram32_right.bind (run row34449Orientation.signs 8 0x873282612130321082a62186827386a1a2613270a19570545491a981))).map Grid.toRows)
private def box34449_3_gram34_run0 : Option (Grid 11) := box34449_3_gram34_run0Rows.map Grid.ofRows
private theorem box34449_3_gram34_run0_eq : (box34449_3_gram32_right.bind (run row34449Orientation.signs 8 0x873282612130321082a62186827386a1a2613270a19570545491a981)) = box34449_3_gram34_run0 := by decide +kernel

private def box34449_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram34_run0.bind (run row34449Orientation.signs 6 0x873282612130321082a62186))).map Grid.toRows)
private def box34449_3_gram34_run8 : Option (Grid 11) := box34449_3_gram34_run8Rows.map Grid.ofRows
private theorem box34449_3_gram34_run8_eq : (box34449_3_gram34_run0.bind (run row34449Orientation.signs 6 0x873282612130321082a62186)) = box34449_3_gram34_run8 := by decide +kernel

private theorem box34449_3_gram34_run : box34449_3_gram32_right.bind (run row34449Orientation.signs 14 0x873282612130321082a62186827386a1a2613270a19570545491a981) = box34449_3_gram34_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x873282612130321082a62186827386a1a2613270a19570545491a981 box34449_3_gram34_run0_eq (box34449_3_gram34_run8_eq)

def box34449_3_gram34 : Tree 11 := .close 14 0x873282612130321082a62186827386a1a2613270a19570545491a981
private theorem box34449_3_gram34_checked : box34449_3_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram34_run (by decide +kernel)

def box34449_3_gram32 : Tree 11 := .split 3 0x857376818793 1 9 (118754469714581) box34449_3_gram33 box34449_3_gram34
private theorem box34449_3_gram32_checked : box34449_3_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram32_run box34449_3_gram32_left_eq box34449_3_gram32_right_eq box34449_3_gram33_checked box34449_3_gram34_checked

private def box34449_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram31_right.bind (run row34449Orientation.signs 7 0x3120219392733290927390739031))).map Grid.toRows)
private def box34449_3_gram35_run0 : Option (Grid 11) := box34449_3_gram35_run0Rows.map Grid.ofRows
private theorem box34449_3_gram35_run0_eq : (box34449_3_gram31_right.bind (run row34449Orientation.signs 7 0x3120219392733290927390739031)) = box34449_3_gram35_run0 := by decide +kernel

private theorem box34449_3_gram35_run : box34449_3_gram31_right.bind (run row34449Orientation.signs 7 0x3120219392733290927390739031) = box34449_3_gram35_run0 :=
  box34449_3_gram35_run0_eq

def box34449_3_gram35 : Tree 11 := .close 7 0x3120219392733290927390739031
private theorem box34449_3_gram35_checked : box34449_3_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram35_run (by decide +kernel)

def box34449_3_gram31 : Tree 11 := .split 2 0x71959051 3 9 (-35442027965855) box34449_3_gram32 box34449_3_gram35
private theorem box34449_3_gram31_checked : box34449_3_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box34449_3_gram31_run box34449_3_gram31_left_eq box34449_3_gram31_right_eq box34449_3_gram32_checked box34449_3_gram35_checked

private def box34449_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram30_right.bind (run row34449Orientation.signs 8 0x213082a6927386a1a2613270a19570545491a9819451))).map Grid.toRows)
private def box34449_3_gram36_run0 : Option (Grid 11) := box34449_3_gram36_run0Rows.map Grid.ofRows
private theorem box34449_3_gram36_run0_eq : (box34449_3_gram30_right.bind (run row34449Orientation.signs 8 0x213082a6927386a1a2613270a19570545491a9819451)) = box34449_3_gram36_run0 := by decide +kernel

private def box34449_3_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram36_run0.bind (run row34449Orientation.signs 3 0x213082a69273))).map Grid.toRows)
private def box34449_3_gram36_run8 : Option (Grid 11) := box34449_3_gram36_run8Rows.map Grid.ofRows
private theorem box34449_3_gram36_run8_eq : (box34449_3_gram36_run0.bind (run row34449Orientation.signs 3 0x213082a69273)) = box34449_3_gram36_run8 := by decide +kernel

private theorem box34449_3_gram36_run : box34449_3_gram30_right.bind (run row34449Orientation.signs 11 0x213082a6927386a1a2613270a19570545491a9819451) = box34449_3_gram36_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x213082a6927386a1a2613270a19570545491a9819451 box34449_3_gram36_run0_eq (box34449_3_gram36_run8_eq)

private def box34449_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram36_run8 0 0 3 9 (-35442027965855) false).map Grid.toRows)
private def box34449_3_gram36_left : Option (Grid 11) := box34449_3_gram36_leftRows.map Grid.ofRows
private theorem box34449_3_gram36_left_eq : splitChild? row34449Orientation.signs box34449_3_gram36_run8 0 0 3 9 (-35442027965855) false = box34449_3_gram36_left := by decide +kernel

private def box34449_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_3_gram36_run8 0 0 3 9 (-35442027965855) true).map Grid.toRows)
private def box34449_3_gram36_right : Option (Grid 11) := box34449_3_gram36_rightRows.map Grid.ofRows
private theorem box34449_3_gram36_right_eq : splitChild? row34449Orientation.signs box34449_3_gram36_run8 0 0 3 9 (-35442027965855) true = box34449_3_gram36_right := by decide +kernel

private def box34449_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram36_left.bind (run row34449Orientation.signs 8 0x7062768160816021213032988297928770548793809390435491826190419431))).map Grid.toRows)
private def box34449_3_gram37_run0 : Option (Grid 11) := box34449_3_gram37_run0Rows.map Grid.ofRows
private theorem box34449_3_gram37_run0_eq : (box34449_3_gram36_left.bind (run row34449Orientation.signs 8 0x7062768160816021213032988297928770548793809390435491826190419431)) = box34449_3_gram37_run0 := by decide +kernel

private def box34449_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram37_run0.bind (run row34449Orientation.signs 8 0x70627681608160212130329882979287))).map Grid.toRows)
private def box34449_3_gram37_run8 : Option (Grid 11) := box34449_3_gram37_run8Rows.map Grid.ofRows
private theorem box34449_3_gram37_run8_eq : (box34449_3_gram37_run0.bind (run row34449Orientation.signs 8 0x70627681608160212130329882979287)) = box34449_3_gram37_run8 := by decide +kernel

private theorem box34449_3_gram37_run : box34449_3_gram36_left.bind (run row34449Orientation.signs 16 0x7062768160816021213032988297928770548793809390435491826190419431) = box34449_3_gram37_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x7062768160816021213032988297928770548793809390435491826190419431 box34449_3_gram37_run0_eq (box34449_3_gram37_run8_eq)

def box34449_3_gram37 : Tree 11 := .close 16 0x7062768160816021213032988297928770548793809390435491826190419431
private theorem box34449_3_gram37_checked : box34449_3_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box34449_3_gram37_run (by decide +kernel)

private def box34449_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram36_right.bind (run row34449Orientation.signs 8 0x8761714061407620607470646072706276817154705487937593))).map Grid.toRows)
private def box34449_3_gram38_run0 : Option (Grid 11) := box34449_3_gram38_run0Rows.map Grid.ofRows
private theorem box34449_3_gram38_run0_eq : (box34449_3_gram36_right.bind (run row34449Orientation.signs 8 0x8761714061407620607470646072706276817154705487937593)) = box34449_3_gram38_run0 := by decide +kernel

private def box34449_3_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_3_gram38_run0.bind (run row34449Orientation.signs 5 0x87617140614076206074))).map Grid.toRows)
private def box34449_3_gram38_run8 : Option (Grid 11) := box34449_3_gram38_run8Rows.map Grid.ofRows
private theorem box34449_3_gram38_run8_eq : (box34449_3_gram38_run0.bind (run row34449Orientation.signs 5 0x87617140614076206074)) = box34449_3_gram38_run8 := by decide +kernel

private theorem box34449_3_gram38_run : box34449_3_gram36_right.bind (run row34449Orientation.signs 13 0x8761714061407620607470646072706276817154705487937593) = box34449_3_gram38_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x8761714061407620607470646072706276817154705487937593 box34449_3_gram38_run0_eq (box34449_3_gram38_run8_eq)

def box34449_3_gram38 : Tree 11 := .close 13 0x8761714061407620607470646072706276817154705487937593
private theorem box34449_3_gram38_checked : box34449_3_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box34449_3_gram38_run (by decide +kernel)

def box34449_3_gram36 : Tree 11 := .split 11 0x213082a6927386a1a2613270a19570545491a9819451 3 9 (-35442027965855) box34449_3_gram37 box34449_3_gram38
private theorem box34449_3_gram36_checked : box34449_3_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram36_run box34449_3_gram36_left_eq box34449_3_gram36_right_eq box34449_3_gram37_checked box34449_3_gram38_checked

def box34449_3_gram30 : Tree 11 := .split 4 0x5073759392739073 1 9 (144482044541165) box34449_3_gram31 box34449_3_gram36
private theorem box34449_3_gram30_checked : box34449_3_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram30_run box34449_3_gram30_left_eq box34449_3_gram30_right_eq box34449_3_gram31_checked box34449_3_gram36_checked

def box34449_3_gram22 : Tree 11 := .split 0 0x0 3 9 (-80767460350046) box34449_3_gram23 box34449_3_gram30
private theorem box34449_3_gram22_checked : box34449_3_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_3_gram22_run box34449_3_gram22_left_eq box34449_3_gram22_right_eq box34449_3_gram23_checked box34449_3_gram30_checked

def box34449_3_gram0 : Tree 11 := .split 9 0x3210703221303210a1657043604121303210 1 9 (93026894887998) box34449_3_gram1 box34449_3_gram22
private theorem box34449_3_gram0_checked : box34449_3_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_3_start = true :=
  Tree.checkToFrom_split_eq box34449_3_gram0_run box34449_3_gram0_left_eq box34449_3_gram0_right_eq box34449_3_gram1_checked box34449_3_gram22_checked

def box34449_3 : CoherenceTree 11 := .box box34449_3_gram0

theorem box34449_3_checked : box34449_3.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (195507329128337, 195937194194333)) (t := box34449_3_gram0)
    box34449_3_start_eq box34449_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
