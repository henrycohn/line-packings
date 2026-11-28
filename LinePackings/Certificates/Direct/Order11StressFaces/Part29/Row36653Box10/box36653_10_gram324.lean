module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_10_gram324_run : box36653_10_gram323_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram323_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram323_left

private def box36653_10_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram323_left 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram324_left : Option (Grid 11) := box36653_10_gram324_leftRows.map Grid.ofRows
private theorem box36653_10_gram324_left_eq : splitChild? row36653Orientation.signs box36653_10_gram323_left 0 0 5 8 (-48642364048421) false = box36653_10_gram324_left := by decide +kernel

private def box36653_10_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram323_left 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram324_right : Option (Grid 11) := box36653_10_gram324_rightRows.map Grid.ofRows
private theorem box36653_10_gram324_right_eq : splitChild? row36653Orientation.signs box36653_10_gram323_left 0 0 5 8 (-48642364048421) true = box36653_10_gram324_right := by decide +kernel

private theorem box36653_10_gram325_run : box36653_10_gram324_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram324_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram324_left

private def box36653_10_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram324_left 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram325_left : Option (Grid 11) := box36653_10_gram325_leftRows.map Grid.ofRows
private theorem box36653_10_gram325_left_eq : splitChild? row36653Orientation.signs box36653_10_gram324_left 0 0 0 5 (173895602054986) false = box36653_10_gram325_left := by decide +kernel

private def box36653_10_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram324_left 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram325_right : Option (Grid 11) := box36653_10_gram325_rightRows.map Grid.ofRows
private theorem box36653_10_gram325_right_eq : splitChild? row36653Orientation.signs box36653_10_gram324_left 0 0 0 5 (173895602054986) true = box36653_10_gram325_right := by decide +kernel

private def box36653_10_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram325_left.bind (run row36653Orientation.signs 4 0x4051a052a2858250))).map Grid.toRows)
private def box36653_10_gram326_run0 : Option (Grid 11) := box36653_10_gram326_run0Rows.map Grid.ofRows
private theorem box36653_10_gram326_run0_eq : (box36653_10_gram325_left.bind (run row36653Orientation.signs 4 0x4051a052a2858250)) = box36653_10_gram326_run0 := by decide +kernel

private theorem box36653_10_gram326_run : box36653_10_gram325_left.bind (run row36653Orientation.signs 4 0x4051a052a2858250) = box36653_10_gram326_run0 :=
  box36653_10_gram326_run0_eq

private def box36653_10_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram326_run0 0 0 0 8 (23591716447107) false).map Grid.toRows)
private def box36653_10_gram326_left : Option (Grid 11) := box36653_10_gram326_leftRows.map Grid.ofRows
private theorem box36653_10_gram326_left_eq : splitChild? row36653Orientation.signs box36653_10_gram326_run0 0 0 0 8 (23591716447107) false = box36653_10_gram326_left := by decide +kernel

private def box36653_10_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram326_run0 0 0 0 8 (23591716447107) true).map Grid.toRows)
private def box36653_10_gram326_right : Option (Grid 11) := box36653_10_gram326_rightRows.map Grid.ofRows
private theorem box36653_10_gram326_right_eq : splitChild? row36653Orientation.signs box36653_10_gram326_run0 0 0 0 8 (23591716447107) true = box36653_10_gram326_right := by decide +kernel

private def box36653_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram326_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a685a08560856582405154808250))).map Grid.toRows)
private def box36653_10_gram327_run0 : Option (Grid 11) := box36653_10_gram327_run0Rows.map Grid.ofRows
private theorem box36653_10_gram327_run0_eq : (box36653_10_gram326_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a685a08560856582405154808250)) = box36653_10_gram327_run0 := by decide +kernel

private def box36653_10_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram327_run0.bind (run row36653Orientation.signs 7 0x408660846052405164a0a6805480))).map Grid.toRows)
private def box36653_10_gram327_run8 : Option (Grid 11) := box36653_10_gram327_run8Rows.map Grid.ofRows
private theorem box36653_10_gram327_run8_eq : (box36653_10_gram327_run0.bind (run row36653Orientation.signs 7 0x408660846052405164a0a6805480)) = box36653_10_gram327_run8 := by decide +kernel

private theorem box36653_10_gram327_run : box36653_10_gram326_left.bind (run row36653Orientation.signs 15 0x408660846052405164a0a68054806520a685a08560856582405154808250) = box36653_10_gram327_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x408660846052405164a0a68054806520a685a08560856582405154808250 box36653_10_gram327_run0_eq (box36653_10_gram327_run8_eq)

def box36653_10_gram327 : Tree 11 := .close 15 0x408660846052405164a0a68054806520a685a08560856582405154808250
private theorem box36653_10_gram327_checked : box36653_10_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram326_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram327_run (by decide +kernel)

private def box36653_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram326_right.bind (run row36653Orientation.signs 8 0x5420541042864086608464a0a680a0834051a4805480a340405154804380605240515480a685a085a0836582405154808250))).map Grid.toRows)
private def box36653_10_gram328_run0 : Option (Grid 11) := box36653_10_gram328_run0Rows.map Grid.ofRows
private theorem box36653_10_gram328_run0_eq : (box36653_10_gram326_right.bind (run row36653Orientation.signs 8 0x5420541042864086608464a0a680a0834051a4805480a340405154804380605240515480a685a085a0836582405154808250)) = box36653_10_gram328_run0 := by decide +kernel

private def box36653_10_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram328_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464a0a680a0834051a4805480a34040515480438060524051))).map Grid.toRows)
private def box36653_10_gram328_run8 : Option (Grid 11) := box36653_10_gram328_run8Rows.map Grid.ofRows
private theorem box36653_10_gram328_run8_eq : (box36653_10_gram328_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464a0a680a0834051a4805480a34040515480438060524051)) = box36653_10_gram328_run8 := by decide +kernel

private def box36653_10_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram328_run8.bind (run row36653Orientation.signs 8 0x5420541042864086608464a0a680a0834051))).map Grid.toRows)
private def box36653_10_gram328_run16 : Option (Grid 11) := box36653_10_gram328_run16Rows.map Grid.ofRows
private theorem box36653_10_gram328_run16_eq : (box36653_10_gram328_run8.bind (run row36653Orientation.signs 8 0x5420541042864086608464a0a680a0834051)) = box36653_10_gram328_run16 := by decide +kernel

private def box36653_10_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram328_run16.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_10_gram328_run24 : Option (Grid 11) := box36653_10_gram328_run24Rows.map Grid.ofRows
private theorem box36653_10_gram328_run24_eq : (box36653_10_gram328_run16.bind (run row36653Orientation.signs 1 0x5420)) = box36653_10_gram328_run24 := by decide +kernel

private theorem box36653_10_gram328_run : box36653_10_gram326_right.bind (run row36653Orientation.signs 25 0x5420541042864086608464a0a680a0834051a4805480a340405154804380605240515480a685a085a0836582405154808250) = box36653_10_gram328_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5420541042864086608464a0a680a0834051a4805480a340405154804380605240515480a685a085a0836582405154808250 box36653_10_gram328_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x5420541042864086608464a0a680a0834051a4805480a34040515480438060524051 box36653_10_gram328_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x5420541042864086608464a0a680a0834051 box36653_10_gram328_run16_eq (box36653_10_gram328_run24_eq)))

def box36653_10_gram328 : Tree 11 := .close 25 0x5420541042864086608464a0a680a0834051a4805480a340405154804380605240515480a685a085a0836582405154808250
private theorem box36653_10_gram328_checked : box36653_10_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram326_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram328_run (by decide +kernel)

def box36653_10_gram326 : Tree 11 := .split 4 0x4051a052a2858250 0 8 (23591716447107) box36653_10_gram327 box36653_10_gram328
private theorem box36653_10_gram326_checked : box36653_10_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram325_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram326_run box36653_10_gram326_left_eq box36653_10_gram326_right_eq box36653_10_gram327_checked box36653_10_gram328_checked

private theorem box36653_10_gram329_run : box36653_10_gram325_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram325_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram325_right

private def box36653_10_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram325_right 0 0 0 8 (23591716447107) false).map Grid.toRows)
private def box36653_10_gram329_left : Option (Grid 11) := box36653_10_gram329_leftRows.map Grid.ofRows
private theorem box36653_10_gram329_left_eq : splitChild? row36653Orientation.signs box36653_10_gram325_right 0 0 0 8 (23591716447107) false = box36653_10_gram329_left := by decide +kernel

private def box36653_10_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram325_right 0 0 0 8 (23591716447107) true).map Grid.toRows)
private def box36653_10_gram329_right : Option (Grid 11) := box36653_10_gram329_rightRows.map Grid.ofRows
private theorem box36653_10_gram329_right_eq : splitChild? row36653Orientation.signs box36653_10_gram325_right 0 0 0 8 (23591716447107) true = box36653_10_gram329_right := by decide +kernel

private def box36653_10_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram329_left.bind (run row36653Orientation.signs 8 0x408660844051504164a0548054104086605264a0a6806520a685a085a05260526520a28560834081825081508130))).map Grid.toRows)
private def box36653_10_gram330_run0 : Option (Grid 11) := box36653_10_gram330_run0Rows.map Grid.ofRows
private theorem box36653_10_gram330_run0_eq : (box36653_10_gram329_left.bind (run row36653Orientation.signs 8 0x408660844051504164a0548054104086605264a0a6806520a685a085a05260526520a28560834081825081508130)) = box36653_10_gram330_run0 := by decide +kernel

private def box36653_10_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram330_run0.bind (run row36653Orientation.signs 8 0x408660844051504164a0548054104086605264a0a6806520a685a085a052))).map Grid.toRows)
private def box36653_10_gram330_run8 : Option (Grid 11) := box36653_10_gram330_run8Rows.map Grid.ofRows
private theorem box36653_10_gram330_run8_eq : (box36653_10_gram330_run0.bind (run row36653Orientation.signs 8 0x408660844051504164a0548054104086605264a0a6806520a685a085a052)) = box36653_10_gram330_run8 := by decide +kernel

private def box36653_10_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram330_run8.bind (run row36653Orientation.signs 7 0x408660844051504164a054805410))).map Grid.toRows)
private def box36653_10_gram330_run16 : Option (Grid 11) := box36653_10_gram330_run16Rows.map Grid.ofRows
private theorem box36653_10_gram330_run16_eq : (box36653_10_gram330_run8.bind (run row36653Orientation.signs 7 0x408660844051504164a054805410)) = box36653_10_gram330_run16 := by decide +kernel

private theorem box36653_10_gram330_run : box36653_10_gram329_left.bind (run row36653Orientation.signs 23 0x408660844051504164a0548054104086605264a0a6806520a685a085a05260526520a28560834081825081508130) = box36653_10_gram330_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x408660844051504164a0548054104086605264a0a6806520a685a085a05260526520a28560834081825081508130 box36653_10_gram330_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x408660844051504164a0548054104086605264a0a6806520a685a085a052 box36653_10_gram330_run8_eq (box36653_10_gram330_run16_eq))

def box36653_10_gram330 : Tree 11 := .close 23 0x408660844051504164a0548054104086605264a0a6806520a685a085a05260526520a28560834081825081508130
private theorem box36653_10_gram330_checked : box36653_10_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram329_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram330_run (by decide +kernel)

private def box36653_10_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram329_right.bind (run row36653Orientation.signs 4 0x4051531031808150))).map Grid.toRows)
private def box36653_10_gram331_run0 : Option (Grid 11) := box36653_10_gram331_run0Rows.map Grid.ofRows
private theorem box36653_10_gram331_run0_eq : (box36653_10_gram329_right.bind (run row36653Orientation.signs 4 0x4051531031808150)) = box36653_10_gram331_run0 := by decide +kernel

private theorem box36653_10_gram331_run : box36653_10_gram329_right.bind (run row36653Orientation.signs 4 0x4051531031808150) = box36653_10_gram331_run0 :=
  box36653_10_gram331_run0_eq

private def box36653_10_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram331_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram331_left : Option (Grid 11) := box36653_10_gram331_leftRows.map Grid.ofRows
private theorem box36653_10_gram331_left_eq : splitChild? row36653Orientation.signs box36653_10_gram331_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram331_left := by decide +kernel

private def box36653_10_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram331_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram331_right : Option (Grid 11) := box36653_10_gram331_rightRows.map Grid.ofRows
private theorem box36653_10_gram331_right_eq : splitChild? row36653Orientation.signs box36653_10_gram331_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram331_right := by decide +kernel

private def box36653_10_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram331_left.bind (run row36653Orientation.signs 8 0x64a0a083a365a680a085a0526052a685a285658253808250))).map Grid.toRows)
private def box36653_10_gram332_run0 : Option (Grid 11) := box36653_10_gram332_run0Rows.map Grid.ofRows
private theorem box36653_10_gram332_run0_eq : (box36653_10_gram331_left.bind (run row36653Orientation.signs 8 0x64a0a083a365a680a085a0526052a685a285658253808250)) = box36653_10_gram332_run0 := by decide +kernel

private def box36653_10_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram332_run0.bind (run row36653Orientation.signs 4 0x64a0a083a365a680))).map Grid.toRows)
private def box36653_10_gram332_run8 : Option (Grid 11) := box36653_10_gram332_run8Rows.map Grid.ofRows
private theorem box36653_10_gram332_run8_eq : (box36653_10_gram332_run0.bind (run row36653Orientation.signs 4 0x64a0a083a365a680)) = box36653_10_gram332_run8 := by decide +kernel

private theorem box36653_10_gram332_run : box36653_10_gram331_left.bind (run row36653Orientation.signs 12 0x64a0a083a365a680a085a0526052a685a285658253808250) = box36653_10_gram332_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x64a0a083a365a680a085a0526052a685a285658253808250 box36653_10_gram332_run0_eq (box36653_10_gram332_run8_eq)

private def box36653_10_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram332_run8 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram332_left : Option (Grid 11) := box36653_10_gram332_leftRows.map Grid.ofRows
private theorem box36653_10_gram332_left_eq : splitChild? row36653Orientation.signs box36653_10_gram332_run8 0 0 0 5 (186420925855643) false = box36653_10_gram332_left := by decide +kernel

private def box36653_10_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram332_run8 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram332_right : Option (Grid 11) := box36653_10_gram332_rightRows.map Grid.ofRows
private theorem box36653_10_gram332_right_eq : splitChild? row36653Orientation.signs box36653_10_gram332_run8 0 0 0 5 (186420925855643) true = box36653_10_gram332_right := by decide +kernel

private def box36653_10_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram332_left.bind (run row36653Orientation.signs 8 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a461846582408131808250815021505310))).map Grid.toRows)
private def box36653_10_gram333_run0 : Option (Grid 11) := box36653_10_gram333_run0Rows.map Grid.ofRows
private theorem box36653_10_gram333_run0_eq : (box36653_10_gram332_left.bind (run row36653Orientation.signs 8 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a461846582408131808250815021505310)) = box36653_10_gram333_run0 := by decide +kernel

private def box36653_10_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram333_run0.bind (run row36653Orientation.signs 8 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a4))).map Grid.toRows)
private def box36653_10_gram333_run8 : Option (Grid 11) := box36653_10_gram333_run8Rows.map Grid.ofRows
private theorem box36653_10_gram333_run8_eq : (box36653_10_gram333_run0.bind (run row36653Orientation.signs 8 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a4)) = box36653_10_gram333_run8 := by decide +kernel

private def box36653_10_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram333_run8.bind (run row36653Orientation.signs 8 0x432143804310321040a64286a685a0833162))).map Grid.toRows)
private def box36653_10_gram333_run16 : Option (Grid 11) := box36653_10_gram333_run16Rows.map Grid.ofRows
private theorem box36653_10_gram333_run16_eq : (box36653_10_gram333_run8.bind (run row36653Orientation.signs 8 0x432143804310321040a64286a685a0833162)) = box36653_10_gram333_run16 := by decide +kernel

private def box36653_10_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram333_run16.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_10_gram333_run24 : Option (Grid 11) := box36653_10_gram333_run24Rows.map Grid.ofRows
private theorem box36653_10_gram333_run24_eq : (box36653_10_gram333_run16.bind (run row36653Orientation.signs 1 0x4321)) = box36653_10_gram333_run24 := by decide +kernel

private theorem box36653_10_gram333_run : box36653_10_gram332_left.bind (run row36653Orientation.signs 25 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a461846582408131808250815021505310) = box36653_10_gram333_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a461846582408131808250815021505310 box36653_10_gram333_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a4 box36653_10_gram333_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x432143804310321040a64286a685a0833162 box36653_10_gram333_run16_eq (box36653_10_gram333_run24_eq)))

def box36653_10_gram333 : Tree 11 := .close 25 0x432143804310321040a64286a685a08331626052653264a06120321053a8a36560a461846582408131808250815021505310
private theorem box36653_10_gram333_checked : box36653_10_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram332_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram333_run (by decide +kernel)

private def box36653_10_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram332_right.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0833162605264a061203210a685a36560a46184658240813180825081502150))).map Grid.toRows)
private def box36653_10_gram334_run0 : Option (Grid 11) := box36653_10_gram334_run0Rows.map Grid.ofRows
private theorem box36653_10_gram334_run0_eq : (box36653_10_gram332_right.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0833162605264a061203210a685a36560a46184658240813180825081502150)) = box36653_10_gram334_run0 := by decide +kernel

private def box36653_10_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram334_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0833162605264a061203210a685a365))).map Grid.toRows)
private def box36653_10_gram334_run8 : Option (Grid 11) := box36653_10_gram334_run8Rows.map Grid.ofRows
private theorem box36653_10_gram334_run8_eq : (box36653_10_gram334_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0833162605264a061203210a685a365)) = box36653_10_gram334_run8 := by decide +kernel

private def box36653_10_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram334_run8.bind (run row36653Orientation.signs 5 0x63216120321060a46184))).map Grid.toRows)
private def box36653_10_gram334_run16 : Option (Grid 11) := box36653_10_gram334_run16Rows.map Grid.ofRows
private theorem box36653_10_gram334_run16_eq : (box36653_10_gram334_run8.bind (run row36653Orientation.signs 5 0x63216120321060a46184)) = box36653_10_gram334_run16 := by decide +kernel

private theorem box36653_10_gram334_run : box36653_10_gram332_right.bind (run row36653Orientation.signs 21 0x63216120321060a46184a0833162605264a061203210a685a36560a46184658240813180825081502150) = box36653_10_gram334_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x63216120321060a46184a0833162605264a061203210a685a36560a46184658240813180825081502150 box36653_10_gram334_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x63216120321060a46184a0833162605264a061203210a685a365 box36653_10_gram334_run8_eq (box36653_10_gram334_run16_eq))

def box36653_10_gram334 : Tree 11 := .close 21 0x63216120321060a46184a0833162605264a061203210a685a36560a46184658240813180825081502150
private theorem box36653_10_gram334_checked : box36653_10_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram332_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram334_run (by decide +kernel)

def box36653_10_gram332 : Tree 11 := .split 12 0x64a0a083a365a680a085a0526052a685a285658253808250 0 5 (186420925855643) box36653_10_gram333 box36653_10_gram334
private theorem box36653_10_gram332_checked : box36653_10_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram331_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram332_run box36653_10_gram332_left_eq box36653_10_gram332_right_eq box36653_10_gram333_checked box36653_10_gram334_checked

private def box36653_10_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram331_right.bind (run row36653Orientation.signs 8 0x5410548640866084605264a06520a08560846453a0526052405154804380a685a28565824051548053808250))).map Grid.toRows)
private def box36653_10_gram335_run0 : Option (Grid 11) := box36653_10_gram335_run0Rows.map Grid.ofRows
private theorem box36653_10_gram335_run0_eq : (box36653_10_gram331_right.bind (run row36653Orientation.signs 8 0x5410548640866084605264a06520a08560846453a0526052405154804380a685a28565824051548053808250)) = box36653_10_gram335_run0 := by decide +kernel

private def box36653_10_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram335_run0.bind (run row36653Orientation.signs 8 0x5410548640866084605264a06520a08560846453a052605240515480))).map Grid.toRows)
private def box36653_10_gram335_run8 : Option (Grid 11) := box36653_10_gram335_run8Rows.map Grid.ofRows
private theorem box36653_10_gram335_run8_eq : (box36653_10_gram335_run0.bind (run row36653Orientation.signs 8 0x5410548640866084605264a06520a08560846453a052605240515480)) = box36653_10_gram335_run8 := by decide +kernel

private def box36653_10_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram335_run8.bind (run row36653Orientation.signs 6 0x5410548640866084605264a0))).map Grid.toRows)
private def box36653_10_gram335_run16 : Option (Grid 11) := box36653_10_gram335_run16Rows.map Grid.ofRows
private theorem box36653_10_gram335_run16_eq : (box36653_10_gram335_run8.bind (run row36653Orientation.signs 6 0x5410548640866084605264a0)) = box36653_10_gram335_run16 := by decide +kernel

private theorem box36653_10_gram335_run : box36653_10_gram331_right.bind (run row36653Orientation.signs 22 0x5410548640866084605264a06520a08560846453a0526052405154804380a685a28565824051548053808250) = box36653_10_gram335_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5410548640866084605264a06520a08560846453a0526052405154804380a685a28565824051548053808250 box36653_10_gram335_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x5410548640866084605264a06520a08560846453a052605240515480 box36653_10_gram335_run8_eq (box36653_10_gram335_run16_eq))

def box36653_10_gram335 : Tree 11 := .close 22 0x5410548640866084605264a06520a08560846453a0526052405154804380a685a28565824051548053808250
private theorem box36653_10_gram335_checked : box36653_10_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram331_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram335_run (by decide +kernel)

def box36653_10_gram331 : Tree 11 := .split 4 0x4051531031808150 5 8 (-73693011649734) box36653_10_gram332 box36653_10_gram335
private theorem box36653_10_gram331_checked : box36653_10_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram329_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram331_run box36653_10_gram331_left_eq box36653_10_gram331_right_eq box36653_10_gram332_checked box36653_10_gram335_checked

def box36653_10_gram329 : Tree 11 := .split 0 0x0 0 8 (23591716447107) box36653_10_gram330 box36653_10_gram331
private theorem box36653_10_gram329_checked : box36653_10_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram325_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram329_run box36653_10_gram329_left_eq box36653_10_gram329_right_eq box36653_10_gram330_checked box36653_10_gram331_checked

def box36653_10_gram325 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram326 box36653_10_gram329
private theorem box36653_10_gram325_checked : box36653_10_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram324_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram325_run box36653_10_gram325_left_eq box36653_10_gram325_right_eq box36653_10_gram326_checked box36653_10_gram329_checked

private def box36653_10_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram324_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_10_gram336_run0 : Option (Grid 11) := box36653_10_gram336_run0Rows.map Grid.ofRows
private theorem box36653_10_gram336_run0_eq : (box36653_10_gram324_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_10_gram336_run0 := by decide +kernel

private theorem box36653_10_gram336_run : box36653_10_gram324_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_10_gram336_run0 :=
  box36653_10_gram336_run0_eq

private def box36653_10_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram336_run0 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram336_left : Option (Grid 11) := box36653_10_gram336_leftRows.map Grid.ofRows
private theorem box36653_10_gram336_left_eq : splitChild? row36653Orientation.signs box36653_10_gram336_run0 0 0 0 5 (173895602054986) false = box36653_10_gram336_left := by decide +kernel

private def box36653_10_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram336_run0 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram336_right : Option (Grid 11) := box36653_10_gram336_rightRows.map Grid.ofRows
private theorem box36653_10_gram336_right_eq : splitChild? row36653Orientation.signs box36653_10_gram336_run0 0 0 0 5 (173895602054986) true = box36653_10_gram336_right := by decide +kernel

private def box36653_10_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram336_left.bind (run row36653Orientation.signs 8 0x60424260642042104286608460524051548064506520608565824051548082502150))).map Grid.toRows)
private def box36653_10_gram337_run0 : Option (Grid 11) := box36653_10_gram337_run0Rows.map Grid.ofRows
private theorem box36653_10_gram337_run0_eq : (box36653_10_gram336_left.bind (run row36653Orientation.signs 8 0x60424260642042104286608460524051548064506520608565824051548082502150)) = box36653_10_gram337_run0 := by decide +kernel

private def box36653_10_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram337_run0.bind (run row36653Orientation.signs 8 0x604242606420421042866084605240515480))).map Grid.toRows)
private def box36653_10_gram337_run8 : Option (Grid 11) := box36653_10_gram337_run8Rows.map Grid.ofRows
private theorem box36653_10_gram337_run8_eq : (box36653_10_gram337_run0.bind (run row36653Orientation.signs 8 0x604242606420421042866084605240515480)) = box36653_10_gram337_run8 := by decide +kernel

private def box36653_10_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram337_run8.bind (run row36653Orientation.signs 1 0x6042))).map Grid.toRows)
private def box36653_10_gram337_run16 : Option (Grid 11) := box36653_10_gram337_run16Rows.map Grid.ofRows
private theorem box36653_10_gram337_run16_eq : (box36653_10_gram337_run8.bind (run row36653Orientation.signs 1 0x6042)) = box36653_10_gram337_run16 := by decide +kernel

private theorem box36653_10_gram337_run : box36653_10_gram336_left.bind (run row36653Orientation.signs 17 0x60424260642042104286608460524051548064506520608565824051548082502150) = box36653_10_gram337_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x60424260642042104286608460524051548064506520608565824051548082502150 box36653_10_gram337_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x604242606420421042866084605240515480 box36653_10_gram337_run8_eq (box36653_10_gram337_run16_eq))

def box36653_10_gram337 : Tree 11 := .close 17 0x60424260642042104286608460524051548064506520608565824051548082502150
private theorem box36653_10_gram337_checked : box36653_10_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram336_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram337_run (by decide +kernel)

private def box36653_10_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram336_right.bind (run row36653Orientation.signs 8 0xa05260525310a28565824081318082508150))).map Grid.toRows)
private def box36653_10_gram338_run0 : Option (Grid 11) := box36653_10_gram338_run0Rows.map Grid.ofRows
private theorem box36653_10_gram338_run0_eq : (box36653_10_gram336_right.bind (run row36653Orientation.signs 8 0xa05260525310a28565824081318082508150)) = box36653_10_gram338_run0 := by decide +kernel

private def box36653_10_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram338_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_10_gram338_run8 : Option (Grid 11) := box36653_10_gram338_run8Rows.map Grid.ofRows
private theorem box36653_10_gram338_run8_eq : (box36653_10_gram338_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_10_gram338_run8 := by decide +kernel

private theorem box36653_10_gram338_run : box36653_10_gram336_right.bind (run row36653Orientation.signs 9 0xa05260525310a28565824081318082508150) = box36653_10_gram338_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05260525310a28565824081318082508150 box36653_10_gram338_run0_eq (box36653_10_gram338_run8_eq)

private def box36653_10_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram338_run8 0 0 5 8 (-23591716447108) false).map Grid.toRows)
private def box36653_10_gram338_left : Option (Grid 11) := box36653_10_gram338_leftRows.map Grid.ofRows
private theorem box36653_10_gram338_left_eq : splitChild? row36653Orientation.signs box36653_10_gram338_run8 0 0 5 8 (-23591716447108) false = box36653_10_gram338_left := by decide +kernel

private def box36653_10_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram338_run8 0 0 5 8 (-23591716447108) true).map Grid.toRows)
private def box36653_10_gram338_right : Option (Grid 11) := box36653_10_gram338_rightRows.map Grid.ofRows
private theorem box36653_10_gram338_right_eq : splitChild? row36653Orientation.signs box36653_10_gram338_run8 0 0 5 8 (-23591716447108) true = box36653_10_gram338_right := by decide +kernel

private def box36653_10_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram338_left.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a68054806520a685a08560856582405154808250))).map Grid.toRows)
private def box36653_10_gram339_run0 : Option (Grid 11) := box36653_10_gram339_run0Rows.map Grid.ofRows
private theorem box36653_10_gram339_run0_eq : (box36653_10_gram338_left.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a68054806520a685a08560856582405154808250)) = box36653_10_gram339_run0 := by decide +kernel

private def box36653_10_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram339_run0.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a6805480))).map Grid.toRows)
private def box36653_10_gram339_run8 : Option (Grid 11) := box36653_10_gram339_run8Rows.map Grid.ofRows
private theorem box36653_10_gram339_run8_eq : (box36653_10_gram339_run0.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a6805480)) = box36653_10_gram339_run8 := by decide +kernel

private theorem box36653_10_gram339_run : box36653_10_gram338_left.bind (run row36653Orientation.signs 16 0x5410408660846052405164a0a68054806520a685a08560856582405154808250) = box36653_10_gram339_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5410408660846052405164a0a68054806520a685a08560856582405154808250 box36653_10_gram339_run0_eq (box36653_10_gram339_run8_eq)

def box36653_10_gram339 : Tree 11 := .close 16 0x5410408660846052405164a0a68054806520a685a08560856582405154808250
private theorem box36653_10_gram339_checked : box36653_10_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram338_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram339_run (by decide +kernel)

private def box36653_10_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram338_right.bind (run row36653Orientation.signs 8 0x2085826565845463645354a165204385a185608565825380))).map Grid.toRows)
private def box36653_10_gram340_run0 : Option (Grid 11) := box36653_10_gram340_run0Rows.map Grid.ofRows
private theorem box36653_10_gram340_run0_eq : (box36653_10_gram338_right.bind (run row36653Orientation.signs 8 0x2085826565845463645354a165204385a185608565825380)) = box36653_10_gram340_run0 := by decide +kernel

private def box36653_10_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram340_run0.bind (run row36653Orientation.signs 4 0x2085826565845463))).map Grid.toRows)
private def box36653_10_gram340_run8 : Option (Grid 11) := box36653_10_gram340_run8Rows.map Grid.ofRows
private theorem box36653_10_gram340_run8_eq : (box36653_10_gram340_run0.bind (run row36653Orientation.signs 4 0x2085826565845463)) = box36653_10_gram340_run8 := by decide +kernel

private theorem box36653_10_gram340_run : box36653_10_gram338_right.bind (run row36653Orientation.signs 12 0x2085826565845463645354a165204385a185608565825380) = box36653_10_gram340_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x2085826565845463645354a165204385a185608565825380 box36653_10_gram340_run0_eq (box36653_10_gram340_run8_eq)

def box36653_10_gram340 : Tree 11 := .close 12 0x2085826565845463645354a165204385a185608565825380
private theorem box36653_10_gram340_checked : box36653_10_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram338_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram340_run (by decide +kernel)

def box36653_10_gram338 : Tree 11 := .split 9 0xa05260525310a28565824081318082508150 5 8 (-23591716447108) box36653_10_gram339 box36653_10_gram340
private theorem box36653_10_gram338_checked : box36653_10_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram336_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram338_run box36653_10_gram338_left_eq box36653_10_gram338_right_eq box36653_10_gram339_checked box36653_10_gram340_checked

def box36653_10_gram336 : Tree 11 := .split 1 0x4051 0 5 (173895602054986) box36653_10_gram337 box36653_10_gram338
private theorem box36653_10_gram336_checked : box36653_10_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram324_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram336_run box36653_10_gram336_left_eq box36653_10_gram336_right_eq box36653_10_gram337_checked box36653_10_gram338_checked

def box36653_10_gram324 : Tree 11 := .split 0 0x0 5 8 (-48642364048421) box36653_10_gram325 box36653_10_gram336
theorem box36653_10_gram324_checked : box36653_10_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram323_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram324_run box36653_10_gram324_left_eq box36653_10_gram324_right_eq box36653_10_gram325_checked box36653_10_gram336_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
