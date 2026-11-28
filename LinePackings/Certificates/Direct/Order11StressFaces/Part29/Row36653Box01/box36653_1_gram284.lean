module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

/-! # Gram checks for row 36653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_1_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram258_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_1_gram284_run0 : Option (Grid 11) := box36653_1_gram284_run0Rows.map Grid.ofRows
private theorem box36653_1_gram284_run0_eq : (box36653_1_gram258_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_1_gram284_run0 := by decide +kernel

private theorem box36653_1_gram284_run : box36653_1_gram258_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_1_gram284_run0 :=
  box36653_1_gram284_run0_eq

private def box36653_1_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram284_run0 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram284_left : Option (Grid 11) := box36653_1_gram284_leftRows.map Grid.ofRows
private theorem box36653_1_gram284_left_eq : splitChild? row36653Orientation.signs box36653_1_gram284_run0 0 0 0 8 (143241407212878) false = box36653_1_gram284_left := by decide +kernel

private def box36653_1_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram284_run0 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram284_right : Option (Grid 11) := box36653_1_gram284_rightRows.map Grid.ofRows
private theorem box36653_1_gram284_right_eq : splitChild? row36653Orientation.signs box36653_1_gram284_run0 0 0 0 8 (143241407212878) true = box36653_1_gram284_right := by decide +kernel

private theorem box36653_1_gram285_run : box36653_1_gram284_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram284_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram284_left

private def box36653_1_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram284_left 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram285_left : Option (Grid 11) := box36653_1_gram285_leftRows.map Grid.ofRows
private theorem box36653_1_gram285_left_eq : splitChild? row36653Orientation.signs box36653_1_gram284_left 0 0 5 8 (-39569293513950) false = box36653_1_gram285_left := by decide +kernel

private def box36653_1_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram284_left 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram285_right : Option (Grid 11) := box36653_1_gram285_rightRows.map Grid.ofRows
private theorem box36653_1_gram285_right_eq : splitChild? row36653Orientation.signs box36653_1_gram284_left 0 0 5 8 (-39569293513950) true = box36653_1_gram285_right := by decide +kernel

private theorem box36653_1_gram286_run : box36653_1_gram285_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram285_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram285_left

private def box36653_1_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram285_left 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram286_left : Option (Grid 11) := box36653_1_gram286_leftRows.map Grid.ofRows
private theorem box36653_1_gram286_left_eq : splitChild? row36653Orientation.signs box36653_1_gram285_left 0 0 0 5 (169159435637610) false = box36653_1_gram286_left := by decide +kernel

private def box36653_1_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram285_left 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram286_right : Option (Grid 11) := box36653_1_gram286_rightRows.map Grid.ofRows
private theorem box36653_1_gram286_right_eq : splitChild? row36653Orientation.signs box36653_1_gram285_left 0 0 0 5 (169159435637610) true = box36653_1_gram286_right := by decide +kernel

private def box36653_1_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram286_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_1_gram287_run0 : Option (Grid 11) := box36653_1_gram287_run0Rows.map Grid.ofRows
private theorem box36653_1_gram287_run0_eq : (box36653_1_gram286_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_1_gram287_run0 := by decide +kernel

private theorem box36653_1_gram287_run : box36653_1_gram286_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_1_gram287_run0 :=
  box36653_1_gram287_run0_eq

private def box36653_1_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram287_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram287_left : Option (Grid 11) := box36653_1_gram287_leftRows.map Grid.ofRows
private theorem box36653_1_gram287_left_eq : splitChild? row36653Orientation.signs box36653_1_gram287_run0 0 0 0 8 (117323378788146) false = box36653_1_gram287_left := by decide +kernel

private def box36653_1_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram287_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram287_right : Option (Grid 11) := box36653_1_gram287_rightRows.map Grid.ofRows
private theorem box36653_1_gram287_right_eq : splitChild? row36653Orientation.signs box36653_1_gram287_run0 0 0 0 8 (117323378788146) true = box36653_1_gram287_right := by decide +kernel

private def box36653_1_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram287_left.bind (run row36653Orientation.signs 4 0xa083531031808150))).map Grid.toRows)
private def box36653_1_gram288_run0 : Option (Grid 11) := box36653_1_gram288_run0Rows.map Grid.ofRows
private theorem box36653_1_gram288_run0_eq : (box36653_1_gram287_left.bind (run row36653Orientation.signs 4 0xa083531031808150)) = box36653_1_gram288_run0 := by decide +kernel

private theorem box36653_1_gram288_run : box36653_1_gram287_left.bind (run row36653Orientation.signs 4 0xa083531031808150) = box36653_1_gram288_run0 :=
  box36653_1_gram288_run0_eq

private def box36653_1_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram288_run0 0 0 5 8 (-65487321938682) false).map Grid.toRows)
private def box36653_1_gram288_left : Option (Grid 11) := box36653_1_gram288_leftRows.map Grid.ofRows
private theorem box36653_1_gram288_left_eq : splitChild? row36653Orientation.signs box36653_1_gram288_run0 0 0 5 8 (-65487321938682) false = box36653_1_gram288_left := by decide +kernel

private def box36653_1_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram288_run0 0 0 5 8 (-65487321938682) true).map Grid.toRows)
private def box36653_1_gram288_right : Option (Grid 11) := box36653_1_gram288_rightRows.map Grid.ofRows
private theorem box36653_1_gram288_right_eq : splitChild? row36653Orientation.signs box36653_1_gram288_run0 0 0 5 8 (-65487321938682) true = box36653_1_gram288_right := by decide +kernel

private def box36653_1_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram288_left.bind (run row36653Orientation.signs 8 0xa08353a8a38443804210405154a1a285a1858250))).map Grid.toRows)
private def box36653_1_gram289_run0 : Option (Grid 11) := box36653_1_gram289_run0Rows.map Grid.ofRows
private theorem box36653_1_gram289_run0_eq : (box36653_1_gram288_left.bind (run row36653Orientation.signs 8 0xa08353a8a38443804210405154a1a285a1858250)) = box36653_1_gram289_run0 := by decide +kernel

private def box36653_1_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram289_run0.bind (run row36653Orientation.signs 2 0xa08353a8))).map Grid.toRows)
private def box36653_1_gram289_run8 : Option (Grid 11) := box36653_1_gram289_run8Rows.map Grid.ofRows
private theorem box36653_1_gram289_run8_eq : (box36653_1_gram289_run0.bind (run row36653Orientation.signs 2 0xa08353a8)) = box36653_1_gram289_run8 := by decide +kernel

private theorem box36653_1_gram289_run : box36653_1_gram288_left.bind (run row36653Orientation.signs 10 0xa08353a8a38443804210405154a1a285a1858250) = box36653_1_gram289_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa08353a8a38443804210405154a1a285a1858250 box36653_1_gram289_run0_eq (box36653_1_gram289_run8_eq)

private def box36653_1_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram289_run8 0 0 0 5 (156200421425244) false).map Grid.toRows)
private def box36653_1_gram289_left : Option (Grid 11) := box36653_1_gram289_leftRows.map Grid.ofRows
private theorem box36653_1_gram289_left_eq : splitChild? row36653Orientation.signs box36653_1_gram289_run8 0 0 0 5 (156200421425244) false = box36653_1_gram289_left := by decide +kernel

private def box36653_1_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram289_run8 0 0 0 5 (156200421425244) true).map Grid.toRows)
private def box36653_1_gram289_right : Option (Grid 11) := box36653_1_gram289_rightRows.map Grid.ofRows
private theorem box36653_1_gram289_right_eq : splitChild? row36653Orientation.signs box36653_1_gram289_run8 0 0 0 5 (156200421425244) true = box36653_1_gram289_right := by decide +kernel

private def box36653_1_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram289_left.bind (run row36653Orientation.signs 8 0x80a5a083a342a04240514286a2853285546364536582a05253808250))).map Grid.toRows)
private def box36653_1_gram290_run0 : Option (Grid 11) := box36653_1_gram290_run0Rows.map Grid.ofRows
private theorem box36653_1_gram290_run0_eq : (box36653_1_gram289_left.bind (run row36653Orientation.signs 8 0x80a5a083a342a04240514286a2853285546364536582a05253808250)) = box36653_1_gram290_run0 := by decide +kernel

private def box36653_1_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram290_run0.bind (run row36653Orientation.signs 6 0x80a5a083a342a04240514286))).map Grid.toRows)
private def box36653_1_gram290_run8 : Option (Grid 11) := box36653_1_gram290_run8Rows.map Grid.ofRows
private theorem box36653_1_gram290_run8_eq : (box36653_1_gram290_run0.bind (run row36653Orientation.signs 6 0x80a5a083a342a04240514286)) = box36653_1_gram290_run8 := by decide +kernel

private theorem box36653_1_gram290_run : box36653_1_gram289_left.bind (run row36653Orientation.signs 14 0x80a5a083a342a04240514286a2853285546364536582a05253808250) = box36653_1_gram290_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80a5a083a342a04240514286a2853285546364536582a05253808250 box36653_1_gram290_run0_eq (box36653_1_gram290_run8_eq)

def box36653_1_gram290 : Tree 11 := .close 14 0x80a5a083a342a04240514286a2853285546364536582a05253808250
private theorem box36653_1_gram290_checked : box36653_1_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram289_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram290_run (by decide +kernel)

private def box36653_1_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram289_right.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210a285a185658253803180825081502150))).map Grid.toRows)
private def box36653_1_gram291_run0 : Option (Grid 11) := box36653_1_gram291_run0Rows.map Grid.ofRows
private theorem box36653_1_gram291_run0_eq : (box36653_1_gram289_right.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210a285a185658253803180825081502150)) = box36653_1_gram291_run0 := by decide +kernel

private def box36653_1_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram291_run0.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210))).map Grid.toRows)
private def box36653_1_gram291_run8 : Option (Grid 11) := box36653_1_gram291_run8Rows.map Grid.ofRows
private theorem box36653_1_gram291_run8_eq : (box36653_1_gram291_run0.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210)) = box36653_1_gram291_run8 := by decide +kernel

private def box36653_1_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram291_run8.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a84051))).map Grid.toRows)
private def box36653_1_gram291_run16 : Option (Grid 11) := box36653_1_gram291_run16Rows.map Grid.ofRows
private theorem box36653_1_gram291_run16_eq : (box36653_1_gram291_run8.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a84051)) = box36653_1_gram291_run16 := by decide +kernel

private def box36653_1_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram291_run16.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a08354636453615365828241))).map Grid.toRows)
private def box36653_1_gram291_run24 : Option (Grid 11) := box36653_1_gram291_run24Rows.map Grid.ofRows
private theorem box36653_1_gram291_run24_eq : (box36653_1_gram291_run16.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286a6856184a08354636453615365828241)) = box36653_1_gram291_run24 := by decide +kernel

private def box36653_1_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram291_run24.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286))).map Grid.toRows)
private def box36653_1_gram291_run32 : Option (Grid 11) := box36653_1_gram291_run32Rows.map Grid.ofRows
private theorem box36653_1_gram291_run32_eq : (box36653_1_gram291_run24.bind (run row36653Orientation.signs 8 0x40a64086a68560a46453658260524051824165314286)) = box36653_1_gram291_run32 := by decide +kernel

private def box36653_1_gram291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram291_run32.bind (run row36653Orientation.signs 3 0x40a64086a685))).map Grid.toRows)
private def box36653_1_gram291_run40 : Option (Grid 11) := box36653_1_gram291_run40Rows.map Grid.ofRows
private theorem box36653_1_gram291_run40_eq : (box36653_1_gram291_run32.bind (run row36653Orientation.signs 3 0x40a64086a685)) = box36653_1_gram291_run40 := by decide +kernel

private theorem box36653_1_gram291_run : box36653_1_gram289_right.bind (run row36653Orientation.signs 43 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210a285a185658253803180825081502150) = box36653_1_gram291_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210a285a185658253803180825081502150 box36653_1_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210 box36653_1_gram291_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a84051 box36653_1_gram291_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x40a64086a68560a46453658260524051824165314286a6856184a08354636453615365828241 box36653_1_gram291_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x40a64086a68560a46453658260524051824165314286 box36653_1_gram291_run32_eq (box36653_1_gram291_run40_eq)))))

def box36653_1_gram291 : Tree 11 := .close 43 0x40a64086a68560a46453658260524051824165314286a6856184a0835463645361536582824153a84286645342314380a34053a840513260a3406120a052605254a142103210a285a185658253803180825081502150
private theorem box36653_1_gram291_checked : box36653_1_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram289_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram291_run (by decide +kernel)

def box36653_1_gram289 : Tree 11 := .split 10 0xa08353a8a38443804210405154a1a285a1858250 0 5 (156200421425244) box36653_1_gram290 box36653_1_gram291
private theorem box36653_1_gram289_checked : box36653_1_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram288_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram289_run box36653_1_gram289_left_eq box36653_1_gram289_right_eq box36653_1_gram290_checked box36653_1_gram291_checked

private def box36653_1_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram288_right.bind (run row36653Orientation.signs 8 0x853053a8a340a0524380a2854081538082508150))).map Grid.toRows)
private def box36653_1_gram292_run0 : Option (Grid 11) := box36653_1_gram292_run0Rows.map Grid.ofRows
private theorem box36653_1_gram292_run0_eq : (box36653_1_gram288_right.bind (run row36653Orientation.signs 8 0x853053a8a340a0524380a2854081538082508150)) = box36653_1_gram292_run0 := by decide +kernel

private def box36653_1_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram292_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_1_gram292_run8 : Option (Grid 11) := box36653_1_gram292_run8Rows.map Grid.ofRows
private theorem box36653_1_gram292_run8_eq : (box36653_1_gram292_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_1_gram292_run8 := by decide +kernel

private theorem box36653_1_gram292_run : box36653_1_gram288_right.bind (run row36653Orientation.signs 10 0x853053a8a340a0524380a2854081538082508150) = box36653_1_gram292_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a340a0524380a2854081538082508150 box36653_1_gram292_run0_eq (box36653_1_gram292_run8_eq)

def box36653_1_gram292 : Tree 11 := .close 10 0x853053a8a340a0524380a2854081538082508150
private theorem box36653_1_gram292_checked : box36653_1_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram288_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram292_run (by decide +kernel)

def box36653_1_gram288 : Tree 11 := .split 4 0xa083531031808150 5 8 (-65487321938682) box36653_1_gram289 box36653_1_gram292
private theorem box36653_1_gram288_checked : box36653_1_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram287_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram288_run box36653_1_gram288_left_eq box36653_1_gram288_right_eq box36653_1_gram289_checked box36653_1_gram292_checked

private def box36653_1_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram287_right.bind (run row36653Orientation.signs 8 0x40866052405164306520541040636543605254314380534053a8a35465434051543143805340541053a8a384405143805410531040833180))).map Grid.toRows)
private def box36653_1_gram293_run0 : Option (Grid 11) := box36653_1_gram293_run0Rows.map Grid.ofRows
private theorem box36653_1_gram293_run0_eq : (box36653_1_gram287_right.bind (run row36653Orientation.signs 8 0x40866052405164306520541040636543605254314380534053a8a35465434051543143805340541053a8a384405143805410531040833180)) = box36653_1_gram293_run0 := by decide +kernel

private def box36653_1_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram293_run0.bind (run row36653Orientation.signs 8 0x40866052405164306520541040636543605254314380534053a8a354654340515431438053405410))).map Grid.toRows)
private def box36653_1_gram293_run8 : Option (Grid 11) := box36653_1_gram293_run8Rows.map Grid.ofRows
private theorem box36653_1_gram293_run8_eq : (box36653_1_gram293_run0.bind (run row36653Orientation.signs 8 0x40866052405164306520541040636543605254314380534053a8a354654340515431438053405410)) = box36653_1_gram293_run8 := by decide +kernel

private def box36653_1_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram293_run8.bind (run row36653Orientation.signs 8 0x408660524051643065205410406365436052543143805340))).map Grid.toRows)
private def box36653_1_gram293_run16 : Option (Grid 11) := box36653_1_gram293_run16Rows.map Grid.ofRows
private theorem box36653_1_gram293_run16_eq : (box36653_1_gram293_run8.bind (run row36653Orientation.signs 8 0x408660524051643065205410406365436052543143805340)) = box36653_1_gram293_run16 := by decide +kernel

private def box36653_1_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram293_run16.bind (run row36653Orientation.signs 4 0x4086605240516430))).map Grid.toRows)
private def box36653_1_gram293_run24 : Option (Grid 11) := box36653_1_gram293_run24Rows.map Grid.ofRows
private theorem box36653_1_gram293_run24_eq : (box36653_1_gram293_run16.bind (run row36653Orientation.signs 4 0x4086605240516430)) = box36653_1_gram293_run24 := by decide +kernel

private theorem box36653_1_gram293_run : box36653_1_gram287_right.bind (run row36653Orientation.signs 28 0x40866052405164306520541040636543605254314380534053a8a35465434051543143805340541053a8a384405143805410531040833180) = box36653_1_gram293_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x40866052405164306520541040636543605254314380534053a8a35465434051543143805340541053a8a384405143805410531040833180 box36653_1_gram293_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40866052405164306520541040636543605254314380534053a8a354654340515431438053405410 box36653_1_gram293_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408660524051643065205410406365436052543143805340 box36653_1_gram293_run16_eq (box36653_1_gram293_run24_eq)))

def box36653_1_gram293 : Tree 11 := .close 28 0x40866052405164306520541040636543605254314380534053a8a35465434051543143805340541053a8a384405143805410531040833180
private theorem box36653_1_gram293_checked : box36653_1_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram287_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram293_run (by decide +kernel)

def box36653_1_gram287 : Tree 11 := .split 2 0x40512150 0 8 (117323378788146) box36653_1_gram288 box36653_1_gram293
private theorem box36653_1_gram287_checked : box36653_1_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram286_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram287_run box36653_1_gram287_left_eq box36653_1_gram287_right_eq box36653_1_gram288_checked box36653_1_gram293_checked

private def box36653_1_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram286_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram294_run0 : Option (Grid 11) := box36653_1_gram294_run0Rows.map Grid.ofRows
private theorem box36653_1_gram294_run0_eq : (box36653_1_gram286_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram294_run0 := by decide +kernel

private theorem box36653_1_gram294_run : box36653_1_gram286_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram294_run0 :=
  box36653_1_gram294_run0_eq

private def box36653_1_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram294_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram294_left : Option (Grid 11) := box36653_1_gram294_leftRows.map Grid.ofRows
private theorem box36653_1_gram294_left_eq : splitChild? row36653Orientation.signs box36653_1_gram294_run0 0 0 0 8 (117323378788146) false = box36653_1_gram294_left := by decide +kernel

private def box36653_1_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram294_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram294_right : Option (Grid 11) := box36653_1_gram294_rightRows.map Grid.ofRows
private theorem box36653_1_gram294_right_eq : splitChild? row36653Orientation.signs box36653_1_gram294_run0 0 0 0 8 (117323378788146) true = box36653_1_gram294_right := by decide +kernel

private theorem box36653_1_gram295_run : box36653_1_gram294_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram294_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram294_left

private def box36653_1_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram294_left 0 0 5 8 (-65487321938682) false).map Grid.toRows)
private def box36653_1_gram295_left : Option (Grid 11) := box36653_1_gram295_leftRows.map Grid.ofRows
private theorem box36653_1_gram295_left_eq : splitChild? row36653Orientation.signs box36653_1_gram294_left 0 0 5 8 (-65487321938682) false = box36653_1_gram295_left := by decide +kernel

private def box36653_1_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram294_left 0 0 5 8 (-65487321938682) true).map Grid.toRows)
private def box36653_1_gram295_right : Option (Grid 11) := box36653_1_gram295_rightRows.map Grid.ofRows
private theorem box36653_1_gram295_right_eq : splitChild? row36653Orientation.signs box36653_1_gram294_left 0 0 5 8 (-65487321938682) true = box36653_1_gram295_right := by decide +kernel

private theorem box36653_1_gram296_run : box36653_1_gram295_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram295_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram295_left

private def box36653_1_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram295_left 0 0 0 5 (182118449849976) false).map Grid.toRows)
private def box36653_1_gram296_left : Option (Grid 11) := box36653_1_gram296_leftRows.map Grid.ofRows
private theorem box36653_1_gram296_left_eq : splitChild? row36653Orientation.signs box36653_1_gram295_left 0 0 0 5 (182118449849976) false = box36653_1_gram296_left := by decide +kernel

private def box36653_1_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram295_left 0 0 0 5 (182118449849976) true).map Grid.toRows)
private def box36653_1_gram296_right : Option (Grid 11) := box36653_1_gram296_rightRows.map Grid.ofRows
private theorem box36653_1_gram296_right_eq : splitChild? row36653Orientation.signs box36653_1_gram295_left 0 0 0 5 (182118449849976) true = box36653_1_gram296_right := by decide +kernel

private def box36653_1_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram296_left.bind (run row36653Orientation.signs 8 0x53a8a3846184648343805320612042106032405132603210318081502150))).map Grid.toRows)
private def box36653_1_gram297_run0 : Option (Grid 11) := box36653_1_gram297_run0Rows.map Grid.ofRows
private theorem box36653_1_gram297_run0_eq : (box36653_1_gram296_left.bind (run row36653Orientation.signs 8 0x53a8a3846184648343805320612042106032405132603210318081502150)) = box36653_1_gram297_run0 := by decide +kernel

private def box36653_1_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram297_run0.bind (run row36653Orientation.signs 7 0x53a8a38461846483438053206120))).map Grid.toRows)
private def box36653_1_gram297_run8 : Option (Grid 11) := box36653_1_gram297_run8Rows.map Grid.ofRows
private theorem box36653_1_gram297_run8_eq : (box36653_1_gram297_run0.bind (run row36653Orientation.signs 7 0x53a8a38461846483438053206120)) = box36653_1_gram297_run8 := by decide +kernel

private theorem box36653_1_gram297_run : box36653_1_gram296_left.bind (run row36653Orientation.signs 15 0x53a8a3846184648343805320612042106032405132603210318081502150) = box36653_1_gram297_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a8a3846184648343805320612042106032405132603210318081502150 box36653_1_gram297_run0_eq (box36653_1_gram297_run8_eq)

private def box36653_1_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram297_run8 0 0 0 8 (104364364575780) false).map Grid.toRows)
private def box36653_1_gram297_left : Option (Grid 11) := box36653_1_gram297_leftRows.map Grid.ofRows
private theorem box36653_1_gram297_left_eq : splitChild? row36653Orientation.signs box36653_1_gram297_run8 0 0 0 8 (104364364575780) false = box36653_1_gram297_left := by decide +kernel

private def box36653_1_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram297_run8 0 0 0 8 (104364364575780) true).map Grid.toRows)
private def box36653_1_gram297_right : Option (Grid 11) := box36653_1_gram297_rightRows.map Grid.ofRows
private theorem box36653_1_gram297_right_eq : splitChild? row36653Orientation.signs box36653_1_gram297_run8 0 0 0 8 (104364364575780) true = box36653_1_gram297_right := by decide +kernel

private def box36653_1_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram297_left.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a384546365824081643153804380318082508150))).map Grid.toRows)
private def box36653_1_gram298_run0 : Option (Grid 11) := box36653_1_gram298_run0Rows.map Grid.ofRows
private theorem box36653_1_gram298_run0_eq : (box36653_1_gram297_left.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a384546365824081643153804380318082508150)) = box36653_1_gram298_run0 := by decide +kernel

private def box36653_1_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram298_run0.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a3845463))).map Grid.toRows)
private def box36653_1_gram298_run8 : Option (Grid 11) := box36653_1_gram298_run8Rows.map Grid.ofRows
private theorem box36653_1_gram298_run8_eq : (box36653_1_gram298_run0.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a3845463)) = box36653_1_gram298_run8 := by decide +kernel

private def box36653_1_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram298_run8.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_1_gram298_run16 : Option (Grid 11) := box36653_1_gram298_run16Rows.map Grid.ofRows
private theorem box36653_1_gram298_run16_eq : (box36653_1_gram298_run8.bind (run row36653Orientation.signs 1 0x4251)) = box36653_1_gram298_run16 := by decide +kernel

private theorem box36653_1_gram298_run : box36653_1_gram297_left.bind (run row36653Orientation.signs 17 0x4251543143214380321053a84286a384546365824081643153804380318082508150) = box36653_1_gram298_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x4251543143214380321053a84286a384546365824081643153804380318082508150 box36653_1_gram298_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x4251543143214380321053a84286a3845463 box36653_1_gram298_run8_eq (box36653_1_gram298_run16_eq))

def box36653_1_gram298 : Tree 11 := .close 17 0x4251543143214380321053a84286a384546365824081643153804380318082508150
private theorem box36653_1_gram298_checked : box36653_1_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram297_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram298_run (by decide +kernel)

private def box36653_1_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram297_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543154805380438031808150))).map Grid.toRows)
private def box36653_1_gram299_run0 : Option (Grid 11) := box36653_1_gram299_run0Rows.map Grid.ofRows
private theorem box36653_1_gram299_run0_eq : (box36653_1_gram297_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543154805380438031808150)) = box36653_1_gram299_run0 := by decide +kernel

private def box36653_1_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram299_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_1_gram299_run8 : Option (Grid 11) := box36653_1_gram299_run8Rows.map Grid.ofRows
private theorem box36653_1_gram299_run8_eq : (box36653_1_gram299_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_1_gram299_run8 := by decide +kernel

private theorem box36653_1_gram299_run : box36653_1_gram297_right.bind (run row36653Orientation.signs 10 0x8350853053a8a354543154805380438031808150) = box36653_1_gram299_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a354543154805380438031808150 box36653_1_gram299_run0_eq (box36653_1_gram299_run8_eq)

def box36653_1_gram299 : Tree 11 := .close 10 0x8350853053a8a354543154805380438031808150
private theorem box36653_1_gram299_checked : box36653_1_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram297_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram299_run (by decide +kernel)

def box36653_1_gram297 : Tree 11 := .split 15 0x53a8a3846184648343805320612042106032405132603210318081502150 0 8 (104364364575780) box36653_1_gram298 box36653_1_gram299
private theorem box36653_1_gram297_checked : box36653_1_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram296_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram297_run box36653_1_gram297_left_eq box36653_1_gram297_right_eq box36653_1_gram298_checked box36653_1_gram299_checked

private def box36653_1_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram296_right.bind (run row36653Orientation.signs 8 0x53206120326060323210318081502150))).map Grid.toRows)
private def box36653_1_gram300_run0 : Option (Grid 11) := box36653_1_gram300_run0Rows.map Grid.ofRows
private theorem box36653_1_gram300_run0_eq : (box36653_1_gram296_right.bind (run row36653Orientation.signs 8 0x53206120326060323210318081502150)) = box36653_1_gram300_run0 := by decide +kernel

private theorem box36653_1_gram300_run : box36653_1_gram296_right.bind (run row36653Orientation.signs 8 0x53206120326060323210318081502150) = box36653_1_gram300_run0 :=
  box36653_1_gram300_run0_eq

private def box36653_1_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram300_run0 0 0 0 8 (104364364575780) false).map Grid.toRows)
private def box36653_1_gram300_left : Option (Grid 11) := box36653_1_gram300_leftRows.map Grid.ofRows
private theorem box36653_1_gram300_left_eq : splitChild? row36653Orientation.signs box36653_1_gram300_run0 0 0 0 8 (104364364575780) false = box36653_1_gram300_left := by decide +kernel

private def box36653_1_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram300_run0 0 0 0 8 (104364364575780) true).map Grid.toRows)
private def box36653_1_gram300_right : Option (Grid 11) := box36653_1_gram300_rightRows.map Grid.ofRows
private theorem box36653_1_gram300_right_eq : splitChild? row36653Orientation.signs box36653_1_gram300_run0 0 0 0 8 (104364364575780) true = box36653_1_gram300_right := by decide +kernel

private def box36653_1_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram300_left.bind (run row36653Orientation.signs 8 0x8032824132414231432132604286603232616431438061846483408143803180825081504210))).map Grid.toRows)
private def box36653_1_gram301_run0 : Option (Grid 11) := box36653_1_gram301_run0Rows.map Grid.ofRows
private theorem box36653_1_gram301_run0_eq : (box36653_1_gram300_left.bind (run row36653Orientation.signs 8 0x8032824132414231432132604286603232616431438061846483408143803180825081504210)) = box36653_1_gram301_run0 := by decide +kernel

private def box36653_1_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram301_run0.bind (run row36653Orientation.signs 8 0x80328241324142314321326042866032326164314380))).map Grid.toRows)
private def box36653_1_gram301_run8 : Option (Grid 11) := box36653_1_gram301_run8Rows.map Grid.ofRows
private theorem box36653_1_gram301_run8_eq : (box36653_1_gram301_run0.bind (run row36653Orientation.signs 8 0x80328241324142314321326042866032326164314380)) = box36653_1_gram301_run8 := by decide +kernel

private def box36653_1_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram301_run8.bind (run row36653Orientation.signs 3 0x803282413241))).map Grid.toRows)
private def box36653_1_gram301_run16 : Option (Grid 11) := box36653_1_gram301_run16Rows.map Grid.ofRows
private theorem box36653_1_gram301_run16_eq : (box36653_1_gram301_run8.bind (run row36653Orientation.signs 3 0x803282413241)) = box36653_1_gram301_run16 := by decide +kernel

private theorem box36653_1_gram301_run : box36653_1_gram300_left.bind (run row36653Orientation.signs 19 0x8032824132414231432132604286603232616431438061846483408143803180825081504210) = box36653_1_gram301_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x8032824132414231432132604286603232616431438061846483408143803180825081504210 box36653_1_gram301_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80328241324142314321326042866032326164314380 box36653_1_gram301_run8_eq (box36653_1_gram301_run16_eq))

def box36653_1_gram301 : Tree 11 := .close 19 0x8032824132414231432132604286603232616431438061846483408143803180825081504210
private theorem box36653_1_gram301_checked : box36653_1_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram300_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram301_run (by decide +kernel)

private def box36653_1_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram300_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314321538043805320321053a842866184a3546453405154315480538043803180825081504210))).map Grid.toRows)
private def box36653_1_gram302_run0 : Option (Grid 11) := box36653_1_gram302_run0Rows.map Grid.ofRows
private theorem box36653_1_gram302_run0_eq : (box36653_1_gram300_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314321538043805320321053a842866184a3546453405154315480538043803180825081504210)) = box36653_1_gram302_run0 := by decide +kernel

private def box36653_1_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram302_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314321538043805320321053a842866184a35464534051))).map Grid.toRows)
private def box36653_1_gram302_run8 : Option (Grid 11) := box36653_1_gram302_run8Rows.map Grid.ofRows
private theorem box36653_1_gram302_run8_eq : (box36653_1_gram302_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314321538043805320321053a842866184a35464534051)) = box36653_1_gram302_run8 := by decide +kernel

private def box36653_1_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram302_run8.bind (run row36653Orientation.signs 8 0x6084406364536052405165315431432153804380))).map Grid.toRows)
private def box36653_1_gram302_run16 : Option (Grid 11) := box36653_1_gram302_run16Rows.map Grid.ofRows
private theorem box36653_1_gram302_run16_eq : (box36653_1_gram302_run8.bind (run row36653Orientation.signs 8 0x6084406364536052405165315431432153804380)) = box36653_1_gram302_run16 := by decide +kernel

private def box36653_1_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram302_run16.bind (run row36653Orientation.signs 2 0x60844063))).map Grid.toRows)
private def box36653_1_gram302_run24 : Option (Grid 11) := box36653_1_gram302_run24Rows.map Grid.ofRows
private theorem box36653_1_gram302_run24_eq : (box36653_1_gram302_run16.bind (run row36653Orientation.signs 2 0x60844063)) = box36653_1_gram302_run24 := by decide +kernel

private theorem box36653_1_gram302_run : box36653_1_gram300_right.bind (run row36653Orientation.signs 26 0x60844063645360524051653154314321538043805320321053a842866184a3546453405154315480538043803180825081504210) = box36653_1_gram302_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x60844063645360524051653154314321538043805320321053a842866184a3546453405154315480538043803180825081504210 box36653_1_gram302_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x60844063645360524051653154314321538043805320321053a842866184a35464534051 box36653_1_gram302_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6084406364536052405165315431432153804380 box36653_1_gram302_run16_eq (box36653_1_gram302_run24_eq)))

def box36653_1_gram302 : Tree 11 := .close 26 0x60844063645360524051653154314321538043805320321053a842866184a3546453405154315480538043803180825081504210
private theorem box36653_1_gram302_checked : box36653_1_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram300_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram302_run (by decide +kernel)

def box36653_1_gram300 : Tree 11 := .split 8 0x53206120326060323210318081502150 0 8 (104364364575780) box36653_1_gram301 box36653_1_gram302
private theorem box36653_1_gram300_checked : box36653_1_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram296_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram300_run box36653_1_gram300_left_eq box36653_1_gram300_right_eq box36653_1_gram301_checked box36653_1_gram302_checked

def box36653_1_gram296 : Tree 11 := .split 0 0x0 0 5 (182118449849976) box36653_1_gram297 box36653_1_gram300
private theorem box36653_1_gram296_checked : box36653_1_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram295_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram296_run box36653_1_gram296_left_eq box36653_1_gram296_right_eq box36653_1_gram297_checked box36653_1_gram300_checked

private def box36653_1_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram295_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a15310a18531808150))).map Grid.toRows)
private def box36653_1_gram303_run0 : Option (Grid 11) := box36653_1_gram303_run0Rows.map Grid.ofRows
private theorem box36653_1_gram303_run0_eq : (box36653_1_gram295_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a15310a18531808150)) = box36653_1_gram303_run0 := by decide +kernel

private def box36653_1_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram303_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram303_run8 : Option (Grid 11) := box36653_1_gram303_run8Rows.map Grid.ofRows
private theorem box36653_1_gram303_run8_eq : (box36653_1_gram303_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram303_run8 := by decide +kernel

private theorem box36653_1_gram303_run : box36653_1_gram295_right.bind (run row36653Orientation.signs 9 0x53a8a3844380405154a15310a18531808150) = box36653_1_gram303_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844380405154a15310a18531808150 box36653_1_gram303_run0_eq (box36653_1_gram303_run8_eq)

private def box36653_1_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram303_run8 0 0 0 5 (182118449849976) false).map Grid.toRows)
private def box36653_1_gram303_left : Option (Grid 11) := box36653_1_gram303_leftRows.map Grid.ofRows
private theorem box36653_1_gram303_left_eq : splitChild? row36653Orientation.signs box36653_1_gram303_run8 0 0 0 5 (182118449849976) false = box36653_1_gram303_left := by decide +kernel

private def box36653_1_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram303_run8 0 0 0 5 (182118449849976) true).map Grid.toRows)
private def box36653_1_gram303_right : Option (Grid 11) := box36653_1_gram303_rightRows.map Grid.ofRows
private theorem box36653_1_gram303_right_eq : splitChild? row36653Orientation.signs box36653_1_gram303_run8 0 0 0 5 (182118449849976) true = box36653_1_gram303_right := by decide +kernel

private def box36653_1_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram303_left.bind (run row36653Orientation.signs 8 0x4321324032104286316561846453658282414231438042103210428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_1_gram304_run0 : Option (Grid 11) := box36653_1_gram304_run0Rows.map Grid.ofRows
private theorem box36653_1_gram304_run0_eq : (box36653_1_gram303_left.bind (run row36653Orientation.signs 8 0x4321324032104286316561846453658282414231438042103210428664536582408153803180825081502150)) = box36653_1_gram304_run0 := by decide +kernel

private def box36653_1_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram304_run0.bind (run row36653Orientation.signs 8 0x43213240321042863165618464536582824142314380421032104286))).map Grid.toRows)
private def box36653_1_gram304_run8 : Option (Grid 11) := box36653_1_gram304_run8Rows.map Grid.ofRows
private theorem box36653_1_gram304_run8_eq : (box36653_1_gram304_run0.bind (run row36653Orientation.signs 8 0x43213240321042863165618464536582824142314380421032104286)) = box36653_1_gram304_run8 := by decide +kernel

private def box36653_1_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram304_run8.bind (run row36653Orientation.signs 6 0x432132403210428631656184))).map Grid.toRows)
private def box36653_1_gram304_run16 : Option (Grid 11) := box36653_1_gram304_run16Rows.map Grid.ofRows
private theorem box36653_1_gram304_run16_eq : (box36653_1_gram304_run8.bind (run row36653Orientation.signs 6 0x432132403210428631656184)) = box36653_1_gram304_run16 := by decide +kernel

private theorem box36653_1_gram304_run : box36653_1_gram303_left.bind (run row36653Orientation.signs 22 0x4321324032104286316561846453658282414231438042103210428664536582408153803180825081502150) = box36653_1_gram304_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4321324032104286316561846453658282414231438042103210428664536582408153803180825081502150 box36653_1_gram304_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x43213240321042863165618464536582824142314380421032104286 box36653_1_gram304_run8_eq (box36653_1_gram304_run16_eq))

def box36653_1_gram304 : Tree 11 := .close 22 0x4321324032104286316561846453658282414231438042103210428664536582408153803180825081502150
private theorem box36653_1_gram304_checked : box36653_1_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram303_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram304_run (by decide +kernel)

private def box36653_1_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram303_right.bind (run row36653Orientation.signs 8 0x32604286645353a8a384603254a1438042103210a185658240815380825081502150))).map Grid.toRows)
private def box36653_1_gram305_run0 : Option (Grid 11) := box36653_1_gram305_run0Rows.map Grid.ofRows
private theorem box36653_1_gram305_run0_eq : (box36653_1_gram303_right.bind (run row36653Orientation.signs 8 0x32604286645353a8a384603254a1438042103210a185658240815380825081502150)) = box36653_1_gram305_run0 := by decide +kernel

private def box36653_1_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram305_run0.bind (run row36653Orientation.signs 8 0x32604286645353a8a384603254a143804210))).map Grid.toRows)
private def box36653_1_gram305_run8 : Option (Grid 11) := box36653_1_gram305_run8Rows.map Grid.ofRows
private theorem box36653_1_gram305_run8_eq : (box36653_1_gram305_run0.bind (run row36653Orientation.signs 8 0x32604286645353a8a384603254a143804210)) = box36653_1_gram305_run8 := by decide +kernel

private def box36653_1_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram305_run8.bind (run row36653Orientation.signs 1 0x3260))).map Grid.toRows)
private def box36653_1_gram305_run16 : Option (Grid 11) := box36653_1_gram305_run16Rows.map Grid.ofRows
private theorem box36653_1_gram305_run16_eq : (box36653_1_gram305_run8.bind (run row36653Orientation.signs 1 0x3260)) = box36653_1_gram305_run16 := by decide +kernel

private theorem box36653_1_gram305_run : box36653_1_gram303_right.bind (run row36653Orientation.signs 17 0x32604286645353a8a384603254a1438042103210a185658240815380825081502150) = box36653_1_gram305_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32604286645353a8a384603254a1438042103210a185658240815380825081502150 box36653_1_gram305_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x32604286645353a8a384603254a143804210 box36653_1_gram305_run8_eq (box36653_1_gram305_run16_eq))

private def box36653_1_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram305_run16 0 0 0 8 (104364364575780) false).map Grid.toRows)
private def box36653_1_gram305_left : Option (Grid 11) := box36653_1_gram305_leftRows.map Grid.ofRows
private theorem box36653_1_gram305_left_eq : splitChild? row36653Orientation.signs box36653_1_gram305_run16 0 0 0 8 (104364364575780) false = box36653_1_gram305_left := by decide +kernel

private def box36653_1_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram305_run16 0 0 0 8 (104364364575780) true).map Grid.toRows)
private def box36653_1_gram305_right : Option (Grid 11) := box36653_1_gram305_rightRows.map Grid.ofRows
private theorem box36653_1_gram305_right_eq : splitChild? row36653Orientation.signs box36653_1_gram305_run16 0 0 0 8 (104364364575780) true = box36653_1_gram305_right := by decide +kernel

private def box36653_1_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram305_left.bind (run row36653Orientation.signs 8 0x43214380321042866453658240814380318082508150))).map Grid.toRows)
private def box36653_1_gram306_run0 : Option (Grid 11) := box36653_1_gram306_run0Rows.map Grid.ofRows
private theorem box36653_1_gram306_run0_eq : (box36653_1_gram305_left.bind (run row36653Orientation.signs 8 0x43214380321042866453658240814380318082508150)) = box36653_1_gram306_run0 := by decide +kernel

private def box36653_1_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram306_run0.bind (run row36653Orientation.signs 3 0x432143803210))).map Grid.toRows)
private def box36653_1_gram306_run8 : Option (Grid 11) := box36653_1_gram306_run8Rows.map Grid.ofRows
private theorem box36653_1_gram306_run8_eq : (box36653_1_gram306_run0.bind (run row36653Orientation.signs 3 0x432143803210)) = box36653_1_gram306_run8 := by decide +kernel

private theorem box36653_1_gram306_run : box36653_1_gram305_left.bind (run row36653Orientation.signs 11 0x43214380321042866453658240814380318082508150) = box36653_1_gram306_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x43214380321042866453658240814380318082508150 box36653_1_gram306_run0_eq (box36653_1_gram306_run8_eq)

def box36653_1_gram306 : Tree 11 := .close 11 0x43214380321042866453658240814380318082508150
private theorem box36653_1_gram306_checked : box36653_1_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram305_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram306_run (by decide +kernel)

private def box36653_1_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram305_right.bind (run row36653Orientation.signs 8 0x826565845463645365828241543142314380318082508150))).map Grid.toRows)
private def box36653_1_gram307_run0 : Option (Grid 11) := box36653_1_gram307_run0Rows.map Grid.ofRows
private theorem box36653_1_gram307_run0_eq : (box36653_1_gram305_right.bind (run row36653Orientation.signs 8 0x826565845463645365828241543142314380318082508150)) = box36653_1_gram307_run0 := by decide +kernel

private def box36653_1_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram307_run0.bind (run row36653Orientation.signs 4 0x8265658454636453))).map Grid.toRows)
private def box36653_1_gram307_run8 : Option (Grid 11) := box36653_1_gram307_run8Rows.map Grid.ofRows
private theorem box36653_1_gram307_run8_eq : (box36653_1_gram307_run0.bind (run row36653Orientation.signs 4 0x8265658454636453)) = box36653_1_gram307_run8 := by decide +kernel

private theorem box36653_1_gram307_run : box36653_1_gram305_right.bind (run row36653Orientation.signs 12 0x826565845463645365828241543142314380318082508150) = box36653_1_gram307_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x826565845463645365828241543142314380318082508150 box36653_1_gram307_run0_eq (box36653_1_gram307_run8_eq)

def box36653_1_gram307 : Tree 11 := .close 12 0x826565845463645365828241543142314380318082508150
private theorem box36653_1_gram307_checked : box36653_1_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram305_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram307_run (by decide +kernel)

def box36653_1_gram305 : Tree 11 := .split 17 0x32604286645353a8a384603254a1438042103210a185658240815380825081502150 0 8 (104364364575780) box36653_1_gram306 box36653_1_gram307
private theorem box36653_1_gram305_checked : box36653_1_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram303_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram305_run box36653_1_gram305_left_eq box36653_1_gram305_right_eq box36653_1_gram306_checked box36653_1_gram307_checked

def box36653_1_gram303 : Tree 11 := .split 9 0x53a8a3844380405154a15310a18531808150 0 5 (182118449849976) box36653_1_gram304 box36653_1_gram305
private theorem box36653_1_gram303_checked : box36653_1_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram295_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram303_run box36653_1_gram303_left_eq box36653_1_gram303_right_eq box36653_1_gram304_checked box36653_1_gram305_checked

def box36653_1_gram295 : Tree 11 := .split 0 0x0 5 8 (-65487321938682) box36653_1_gram296 box36653_1_gram303
private theorem box36653_1_gram295_checked : box36653_1_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram294_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram295_run box36653_1_gram295_left_eq box36653_1_gram295_right_eq box36653_1_gram296_checked box36653_1_gram303_checked

private def box36653_1_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram294_right.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a38440514380326054103210608340833180))).map Grid.toRows)
private def box36653_1_gram308_run0 : Option (Grid 11) := box36653_1_gram308_run0Rows.map Grid.ofRows
private theorem box36653_1_gram308_run0_eq : (box36653_1_gram294_right.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a38440514380326054103210608340833180)) = box36653_1_gram308_run0 := by decide +kernel

private def box36653_1_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram308_run0.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a384))).map Grid.toRows)
private def box36653_1_gram308_run8 : Option (Grid 11) := box36653_1_gram308_run8Rows.map Grid.ofRows
private theorem box36653_1_gram308_run8_eq : (box36653_1_gram308_run0.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a384)) = box36653_1_gram308_run8 := by decide +kernel

private def box36653_1_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram308_run8.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063605240516520654360525431438053a8))).map Grid.toRows)
private def box36653_1_gram308_run16 : Option (Grid 11) := box36653_1_gram308_run16Rows.map Grid.ofRows
private theorem box36653_1_gram308_run16_eq : (box36653_1_gram308_run8.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063605240516520654360525431438053a8)) = box36653_1_gram308_run16 := by decide +kernel

private def box36653_1_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram308_run16.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063))).map Grid.toRows)
private def box36653_1_gram308_run24 : Option (Grid 11) := box36653_1_gram308_run24Rows.map Grid.ofRows
private theorem box36653_1_gram308_run24_eq : (box36653_1_gram308_run16.bind (run row36653Orientation.signs 8 0x1054546340636052405153604360652054104063)) = box36653_1_gram308_run24 := by decide +kernel

private def box36653_1_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram308_run24.bind (run row36653Orientation.signs 2 0x10545463))).map Grid.toRows)
private def box36653_1_gram308_run32 : Option (Grid 11) := box36653_1_gram308_run32Rows.map Grid.ofRows
private theorem box36653_1_gram308_run32_eq : (box36653_1_gram308_run24.bind (run row36653Orientation.signs 2 0x10545463)) = box36653_1_gram308_run32 := by decide +kernel

private theorem box36653_1_gram308_run : box36653_1_gram294_right.bind (run row36653Orientation.signs 34 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a38440514380326054103210608340833180) = box36653_1_gram308_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a38440514380326054103210608340833180 box36653_1_gram308_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a384 box36653_1_gram308_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x1054546340636052405153604360652054104063605240516520654360525431438053a8 box36653_1_gram308_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x1054546340636052405153604360652054104063 box36653_1_gram308_run24_eq (box36653_1_gram308_run32_eq))))

def box36653_1_gram308 : Tree 11 := .close 34 0x1054546340636052405153604360652054104063605240516520654360525431438053a8a3546543405154314380532053a8a38440514380326054103210608340833180
private theorem box36653_1_gram308_checked : box36653_1_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram294_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram308_run (by decide +kernel)

def box36653_1_gram294 : Tree 11 := .split 1 0x2150 0 8 (117323378788146) box36653_1_gram295 box36653_1_gram308
private theorem box36653_1_gram294_checked : box36653_1_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram286_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram294_run box36653_1_gram294_left_eq box36653_1_gram294_right_eq box36653_1_gram295_checked box36653_1_gram308_checked

def box36653_1_gram286 : Tree 11 := .split 0 0x0 0 5 (169159435637610) box36653_1_gram287 box36653_1_gram294
private theorem box36653_1_gram286_checked : box36653_1_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram285_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram286_run box36653_1_gram286_left_eq box36653_1_gram286_right_eq box36653_1_gram287_checked box36653_1_gram294_checked

private def box36653_1_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram285_right.bind (run row36653Orientation.signs 3 0x8140405154a8))).map Grid.toRows)
private def box36653_1_gram309_run0 : Option (Grid 11) := box36653_1_gram309_run0Rows.map Grid.ofRows
private theorem box36653_1_gram309_run0_eq : (box36653_1_gram285_right.bind (run row36653Orientation.signs 3 0x8140405154a8)) = box36653_1_gram309_run0 := by decide +kernel

private theorem box36653_1_gram309_run : box36653_1_gram285_right.bind (run row36653Orientation.signs 3 0x8140405154a8) = box36653_1_gram309_run0 :=
  box36653_1_gram309_run0_eq

private def box36653_1_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram309_run0 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram309_left : Option (Grid 11) := box36653_1_gram309_leftRows.map Grid.ofRows
private theorem box36653_1_gram309_left_eq : splitChild? row36653Orientation.signs box36653_1_gram309_run0 0 0 0 5 (169159435637610) false = box36653_1_gram309_left := by decide +kernel

private def box36653_1_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram309_run0 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram309_right : Option (Grid 11) := box36653_1_gram309_rightRows.map Grid.ofRows
private theorem box36653_1_gram309_right_eq : splitChild? row36653Orientation.signs box36653_1_gram309_run0 0 0 0 5 (169159435637610) true = box36653_1_gram309_right := by decide +kernel

private def box36653_1_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram309_left.bind (run row36653Orientation.signs 8 0x618464a061203260a083604360524380a3406520a083604360524051a05254a14380a285a1854051825081502150))).map Grid.toRows)
private def box36653_1_gram310_run0 : Option (Grid 11) := box36653_1_gram310_run0Rows.map Grid.ofRows
private theorem box36653_1_gram310_run0_eq : (box36653_1_gram309_left.bind (run row36653Orientation.signs 8 0x618464a061203260a083604360524380a3406520a083604360524051a05254a14380a285a1854051825081502150)) = box36653_1_gram310_run0 := by decide +kernel

private def box36653_1_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram310_run0.bind (run row36653Orientation.signs 8 0x618464a061203260a083604360524380a3406520a083604360524051a052))).map Grid.toRows)
private def box36653_1_gram310_run8 : Option (Grid 11) := box36653_1_gram310_run8Rows.map Grid.ofRows
private theorem box36653_1_gram310_run8_eq : (box36653_1_gram310_run0.bind (run row36653Orientation.signs 8 0x618464a061203260a083604360524380a3406520a083604360524051a052)) = box36653_1_gram310_run8 := by decide +kernel

private def box36653_1_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram310_run8.bind (run row36653Orientation.signs 7 0x618464a061203260a08360436052))).map Grid.toRows)
private def box36653_1_gram310_run16 : Option (Grid 11) := box36653_1_gram310_run16Rows.map Grid.ofRows
private theorem box36653_1_gram310_run16_eq : (box36653_1_gram310_run8.bind (run row36653Orientation.signs 7 0x618464a061203260a08360436052)) = box36653_1_gram310_run16 := by decide +kernel

private theorem box36653_1_gram310_run : box36653_1_gram309_left.bind (run row36653Orientation.signs 23 0x618464a061203260a083604360524380a3406520a083604360524051a05254a14380a285a1854051825081502150) = box36653_1_gram310_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x618464a061203260a083604360524380a3406520a083604360524051a05254a14380a285a1854051825081502150 box36653_1_gram310_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x618464a061203260a083604360524380a3406520a083604360524051a052 box36653_1_gram310_run8_eq (box36653_1_gram310_run16_eq))

private def box36653_1_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram310_run16 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram310_left : Option (Grid 11) := box36653_1_gram310_leftRows.map Grid.ofRows
private theorem box36653_1_gram310_left_eq : splitChild? row36653Orientation.signs box36653_1_gram310_run16 0 0 0 8 (117323378788146) false = box36653_1_gram310_left := by decide +kernel

private def box36653_1_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram310_run16 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram310_right : Option (Grid 11) := box36653_1_gram310_rightRows.map Grid.ofRows
private theorem box36653_1_gram310_right_eq : splitChild? row36653Orientation.signs box36653_1_gram310_run16 0 0 0 8 (117323378788146) true = box36653_1_gram310_right := by decide +kernel

private def box36653_1_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram310_left.bind (run row36653Orientation.signs 8 0x6184643261324231438032404210321042864051643154804380318082508150))).map Grid.toRows)
private def box36653_1_gram311_run0 : Option (Grid 11) := box36653_1_gram311_run0Rows.map Grid.ofRows
private theorem box36653_1_gram311_run0_eq : (box36653_1_gram310_left.bind (run row36653Orientation.signs 8 0x6184643261324231438032404210321042864051643154804380318082508150)) = box36653_1_gram311_run0 := by decide +kernel

private def box36653_1_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram311_run0.bind (run row36653Orientation.signs 8 0x61846432613242314380324042103210))).map Grid.toRows)
private def box36653_1_gram311_run8 : Option (Grid 11) := box36653_1_gram311_run8Rows.map Grid.ofRows
private theorem box36653_1_gram311_run8_eq : (box36653_1_gram311_run0.bind (run row36653Orientation.signs 8 0x61846432613242314380324042103210)) = box36653_1_gram311_run8 := by decide +kernel

private theorem box36653_1_gram311_run : box36653_1_gram310_left.bind (run row36653Orientation.signs 16 0x6184643261324231438032404210321042864051643154804380318082508150) = box36653_1_gram311_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6184643261324231438032404210321042864051643154804380318082508150 box36653_1_gram311_run0_eq (box36653_1_gram311_run8_eq)

def box36653_1_gram311 : Tree 11 := .close 16 0x6184643261324231438032404210321042864051643154804380318082508150
private theorem box36653_1_gram311_checked : box36653_1_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram310_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram311_run (by decide +kernel)

private def box36653_1_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram310_right.bind (run row36653Orientation.signs 8 0x60323261605163213240652061204210428640836143604364314380318082508150))).map Grid.toRows)
private def box36653_1_gram312_run0 : Option (Grid 11) := box36653_1_gram312_run0Rows.map Grid.ofRows
private theorem box36653_1_gram312_run0_eq : (box36653_1_gram310_right.bind (run row36653Orientation.signs 8 0x60323261605163213240652061204210428640836143604364314380318082508150)) = box36653_1_gram312_run0 := by decide +kernel

private def box36653_1_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram312_run0.bind (run row36653Orientation.signs 8 0x603232616051632132406520612042104286))).map Grid.toRows)
private def box36653_1_gram312_run8 : Option (Grid 11) := box36653_1_gram312_run8Rows.map Grid.ofRows
private theorem box36653_1_gram312_run8_eq : (box36653_1_gram312_run0.bind (run row36653Orientation.signs 8 0x603232616051632132406520612042104286)) = box36653_1_gram312_run8 := by decide +kernel

private def box36653_1_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram312_run8.bind (run row36653Orientation.signs 1 0x6032))).map Grid.toRows)
private def box36653_1_gram312_run16 : Option (Grid 11) := box36653_1_gram312_run16Rows.map Grid.ofRows
private theorem box36653_1_gram312_run16_eq : (box36653_1_gram312_run8.bind (run row36653Orientation.signs 1 0x6032)) = box36653_1_gram312_run16 := by decide +kernel

private theorem box36653_1_gram312_run : box36653_1_gram310_right.bind (run row36653Orientation.signs 17 0x60323261605163213240652061204210428640836143604364314380318082508150) = box36653_1_gram312_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x60323261605163213240652061204210428640836143604364314380318082508150 box36653_1_gram312_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x603232616051632132406520612042104286 box36653_1_gram312_run8_eq (box36653_1_gram312_run16_eq))

def box36653_1_gram312 : Tree 11 := .close 17 0x60323261605163213240652061204210428640836143604364314380318082508150
private theorem box36653_1_gram312_checked : box36653_1_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram310_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram312_run (by decide +kernel)

def box36653_1_gram310 : Tree 11 := .split 23 0x618464a061203260a083604360524380a3406520a083604360524051a05254a14380a285a1854051825081502150 0 8 (117323378788146) box36653_1_gram311 box36653_1_gram312
private theorem box36653_1_gram310_checked : box36653_1_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram309_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram310_run box36653_1_gram310_left_eq box36653_1_gram310_right_eq box36653_1_gram311_checked box36653_1_gram312_checked

private def box36653_1_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram309_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram313_run0 : Option (Grid 11) := box36653_1_gram313_run0Rows.map Grid.ofRows
private theorem box36653_1_gram313_run0_eq : (box36653_1_gram309_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram313_run0 := by decide +kernel

private theorem box36653_1_gram313_run : box36653_1_gram309_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram313_run0 :=
  box36653_1_gram313_run0_eq

private def box36653_1_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram313_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram313_left : Option (Grid 11) := box36653_1_gram313_leftRows.map Grid.ofRows
private theorem box36653_1_gram313_left_eq : splitChild? row36653Orientation.signs box36653_1_gram313_run0 0 0 0 8 (117323378788146) false = box36653_1_gram313_left := by decide +kernel

private def box36653_1_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram313_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram313_right : Option (Grid 11) := box36653_1_gram313_rightRows.map Grid.ofRows
private theorem box36653_1_gram313_right_eq : splitChild? row36653Orientation.signs box36653_1_gram313_run0 0 0 0 8 (117323378788146) true = box36653_1_gram313_right := by decide +kernel

private def box36653_1_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram313_left.bind (run row36653Orientation.signs 8 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1a1856483604365824380318082508150))).map Grid.toRows)
private def box36653_1_gram314_run0 : Option (Grid 11) := box36653_1_gram314_run0Rows.map Grid.ofRows
private theorem box36653_1_gram314_run0_eq : (box36653_1_gram313_left.bind (run row36653Orientation.signs 8 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1a1856483604365824380318082508150)) = box36653_1_gram314_run0 := by decide +kernel

private def box36653_1_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram314_run0.bind (run row36653Orientation.signs 8 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1))).map Grid.toRows)
private def box36653_1_gram314_run8 : Option (Grid 11) := box36653_1_gram314_run8Rows.map Grid.ofRows
private theorem box36653_1_gram314_run8_eq : (box36653_1_gram314_run0.bind (run row36653Orientation.signs 8 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1)) = box36653_1_gram314_run8 := by decide +kernel

private def box36653_1_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram314_run8.bind (run row36653Orientation.signs 8 0x60526051652061206510618460323261643161206184))).map Grid.toRows)
private def box36653_1_gram314_run16 : Option (Grid 11) := box36653_1_gram314_run16Rows.map Grid.ofRows
private theorem box36653_1_gram314_run16_eq : (box36653_1_gram314_run8.bind (run row36653Orientation.signs 8 0x60526051652061206510618460323261643161206184)) = box36653_1_gram314_run16 := by decide +kernel

private def box36653_1_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram314_run16.bind (run row36653Orientation.signs 3 0x605260516520))).map Grid.toRows)
private def box36653_1_gram314_run24 : Option (Grid 11) := box36653_1_gram314_run24Rows.map Grid.ofRows
private theorem box36653_1_gram314_run24_eq : (box36653_1_gram314_run16.bind (run row36653Orientation.signs 3 0x605260516520)) = box36653_1_gram314_run24 := by decide +kernel

private theorem box36653_1_gram314_run : box36653_1_gram313_left.bind (run row36653Orientation.signs 27 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1a1856483604365824380318082508150) = box36653_1_gram314_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1a1856483604365824380318082508150 box36653_1_gram314_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1 box36653_1_gram314_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x60526051652061206510618460323261643161206184 box36653_1_gram314_run16_eq (box36653_1_gram314_run24_eq)))

def box36653_1_gram314 : Tree 11 := .close 27 0x60526051652061206510618460323261643161206184604340516431326061206184605254a1a1856483604365824380318082508150
private theorem box36653_1_gram314_checked : box36653_1_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram313_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram314_run (by decide +kernel)

private def box36653_1_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram313_right.bind (run row36653Orientation.signs 8 0x6321615032404230652063204286826565846453614360433261405143803260652053206120541032106184648360834083604343803180825081508140))).map Grid.toRows)
private def box36653_1_gram315_run0 : Option (Grid 11) := box36653_1_gram315_run0Rows.map Grid.ofRows
private theorem box36653_1_gram315_run0_eq : (box36653_1_gram313_right.bind (run row36653Orientation.signs 8 0x6321615032404230652063204286826565846453614360433261405143803260652053206120541032106184648360834083604343803180825081508140)) = box36653_1_gram315_run0 := by decide +kernel

private def box36653_1_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram315_run0.bind (run row36653Orientation.signs 8 0x63216150324042306520632042868265658464536143604332614051438032606520532061205410321061846483))).map Grid.toRows)
private def box36653_1_gram315_run8 : Option (Grid 11) := box36653_1_gram315_run8Rows.map Grid.ofRows
private theorem box36653_1_gram315_run8_eq : (box36653_1_gram315_run0.bind (run row36653Orientation.signs 8 0x63216150324042306520632042868265658464536143604332614051438032606520532061205410321061846483)) = box36653_1_gram315_run8 := by decide +kernel

private def box36653_1_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram315_run8.bind (run row36653Orientation.signs 8 0x632161503240423065206320428682656584645361436043326140514380))).map Grid.toRows)
private def box36653_1_gram315_run16 : Option (Grid 11) := box36653_1_gram315_run16Rows.map Grid.ofRows
private theorem box36653_1_gram315_run16_eq : (box36653_1_gram315_run8.bind (run row36653Orientation.signs 8 0x632161503240423065206320428682656584645361436043326140514380)) = box36653_1_gram315_run16 := by decide +kernel

private def box36653_1_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram315_run16.bind (run row36653Orientation.signs 7 0x6321615032404230652063204286))).map Grid.toRows)
private def box36653_1_gram315_run24 : Option (Grid 11) := box36653_1_gram315_run24Rows.map Grid.ofRows
private theorem box36653_1_gram315_run24_eq : (box36653_1_gram315_run16.bind (run row36653Orientation.signs 7 0x6321615032404230652063204286)) = box36653_1_gram315_run24 := by decide +kernel

private theorem box36653_1_gram315_run : box36653_1_gram313_right.bind (run row36653Orientation.signs 31 0x6321615032404230652063204286826565846453614360433261405143803260652053206120541032106184648360834083604343803180825081508140) = box36653_1_gram315_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x6321615032404230652063204286826565846453614360433261405143803260652053206120541032106184648360834083604343803180825081508140 box36653_1_gram315_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x63216150324042306520632042868265658464536143604332614051438032606520532061205410321061846483 box36653_1_gram315_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x632161503240423065206320428682656584645361436043326140514380 box36653_1_gram315_run16_eq (box36653_1_gram315_run24_eq)))

def box36653_1_gram315 : Tree 11 := .close 31 0x6321615032404230652063204286826565846453614360433261405143803260652053206120541032106184648360834083604343803180825081508140
private theorem box36653_1_gram315_checked : box36653_1_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram313_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram315_run (by decide +kernel)

def box36653_1_gram313 : Tree 11 := .split 1 0x2150 0 8 (117323378788146) box36653_1_gram314 box36653_1_gram315
private theorem box36653_1_gram313_checked : box36653_1_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram309_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram313_run box36653_1_gram313_left_eq box36653_1_gram313_right_eq box36653_1_gram314_checked box36653_1_gram315_checked

def box36653_1_gram309 : Tree 11 := .split 3 0x8140405154a8 0 5 (169159435637610) box36653_1_gram310 box36653_1_gram313
private theorem box36653_1_gram309_checked : box36653_1_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram285_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram309_run box36653_1_gram309_left_eq box36653_1_gram309_right_eq box36653_1_gram310_checked box36653_1_gram313_checked

def box36653_1_gram285 : Tree 11 := .split 0 0x0 5 8 (-39569293513950) box36653_1_gram286 box36653_1_gram309
private theorem box36653_1_gram285_checked : box36653_1_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram284_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram285_run box36653_1_gram285_left_eq box36653_1_gram285_right_eq box36653_1_gram286_checked box36653_1_gram309_checked

private def box36653_1_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram284_right.bind (run row36653Orientation.signs 8 0x4083405143805410a384408340514380541053106083408331808130))).map Grid.toRows)
private def box36653_1_gram316_run0 : Option (Grid 11) := box36653_1_gram316_run0Rows.map Grid.ofRows
private theorem box36653_1_gram316_run0_eq : (box36653_1_gram284_right.bind (run row36653Orientation.signs 8 0x4083405143805410a384408340514380541053106083408331808130)) = box36653_1_gram316_run0 := by decide +kernel

private def box36653_1_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram316_run0.bind (run row36653Orientation.signs 6 0x4083405143805410a3844083))).map Grid.toRows)
private def box36653_1_gram316_run8 : Option (Grid 11) := box36653_1_gram316_run8Rows.map Grid.ofRows
private theorem box36653_1_gram316_run8_eq : (box36653_1_gram316_run0.bind (run row36653Orientation.signs 6 0x4083405143805410a3844083)) = box36653_1_gram316_run8 := by decide +kernel

private theorem box36653_1_gram316_run : box36653_1_gram284_right.bind (run row36653Orientation.signs 14 0x4083405143805410a384408340514380541053106083408331808130) = box36653_1_gram316_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x4083405143805410a384408340514380541053106083408331808130 box36653_1_gram316_run0_eq (box36653_1_gram316_run8_eq)

private def box36653_1_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram316_run8 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram316_left : Option (Grid 11) := box36653_1_gram316_leftRows.map Grid.ofRows
private theorem box36653_1_gram316_left_eq : splitChild? row36653Orientation.signs box36653_1_gram316_run8 0 0 5 8 (-39569293513950) false = box36653_1_gram316_left := by decide +kernel

private def box36653_1_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram316_run8 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram316_right : Option (Grid 11) := box36653_1_gram316_rightRows.map Grid.ofRows
private theorem box36653_1_gram316_right_eq : splitChild? row36653Orientation.signs box36653_1_gram316_run8 0 0 5 8 (-39569293513950) true = box36653_1_gram316_right := by decide +kernel

private def box36653_1_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram316_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram317_run0 : Option (Grid 11) := box36653_1_gram317_run0Rows.map Grid.ofRows
private theorem box36653_1_gram317_run0_eq : (box36653_1_gram316_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram317_run0 := by decide +kernel

private theorem box36653_1_gram317_run : box36653_1_gram316_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram317_run0 :=
  box36653_1_gram317_run0_eq

private def box36653_1_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram317_run0 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram317_left : Option (Grid 11) := box36653_1_gram317_leftRows.map Grid.ofRows
private theorem box36653_1_gram317_left_eq : splitChild? row36653Orientation.signs box36653_1_gram317_run0 0 0 0 5 (169159435637610) false = box36653_1_gram317_left := by decide +kernel

private def box36653_1_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram317_run0 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram317_right : Option (Grid 11) := box36653_1_gram317_rightRows.map Grid.ofRows
private theorem box36653_1_gram317_right_eq : splitChild? row36653Orientation.signs box36653_1_gram317_run0 0 0 0 5 (169159435637610) true = box36653_1_gram317_right := by decide +kernel

private def box36653_1_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram317_left.bind (run row36653Orientation.signs 8 0x5041546065204063605265206584645365436052541053a8a3546543405153405410))).map Grid.toRows)
private def box36653_1_gram318_run0 : Option (Grid 11) := box36653_1_gram318_run0Rows.map Grid.ofRows
private theorem box36653_1_gram318_run0_eq : (box36653_1_gram317_left.bind (run row36653Orientation.signs 8 0x5041546065204063605265206584645365436052541053a8a3546543405153405410)) = box36653_1_gram318_run0 := by decide +kernel

private def box36653_1_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram318_run0.bind (run row36653Orientation.signs 8 0x504154606520406360526520658464536543))).map Grid.toRows)
private def box36653_1_gram318_run8 : Option (Grid 11) := box36653_1_gram318_run8Rows.map Grid.ofRows
private theorem box36653_1_gram318_run8_eq : (box36653_1_gram318_run0.bind (run row36653Orientation.signs 8 0x504154606520406360526520658464536543)) = box36653_1_gram318_run8 := by decide +kernel

private def box36653_1_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram318_run8.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_1_gram318_run16 : Option (Grid 11) := box36653_1_gram318_run16Rows.map Grid.ofRows
private theorem box36653_1_gram318_run16_eq : (box36653_1_gram318_run8.bind (run row36653Orientation.signs 1 0x5041)) = box36653_1_gram318_run16 := by decide +kernel

private theorem box36653_1_gram318_run : box36653_1_gram317_left.bind (run row36653Orientation.signs 17 0x5041546065204063605265206584645365436052541053a8a3546543405153405410) = box36653_1_gram318_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x5041546065204063605265206584645365436052541053a8a3546543405153405410 box36653_1_gram318_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x504154606520406360526520658464536543 box36653_1_gram318_run8_eq (box36653_1_gram318_run16_eq))

def box36653_1_gram318 : Tree 11 := .close 17 0x5041546065204063605265206584645365436052541053a8a3546543405153405410
private theorem box36653_1_gram318_checked : box36653_1_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram317_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram318_run (by decide +kernel)

private def box36653_1_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram317_right.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340541053a8a35465434051534065205410))).map Grid.toRows)
private def box36653_1_gram319_run0 : Option (Grid 11) := box36653_1_gram319_run0Rows.map Grid.ofRows
private theorem box36653_1_gram319_run0_eq : (box36653_1_gram317_right.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340541053a8a35465434051534065205410)) = box36653_1_gram319_run0 := by decide +kernel

private def box36653_1_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram319_run0.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340))).map Grid.toRows)
private def box36653_1_gram319_run8 : Option (Grid 11) := box36653_1_gram319_run8Rows.map Grid.ofRows
private theorem box36653_1_gram319_run8_eq : (box36653_1_gram319_run0.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340)) = box36653_1_gram319_run8 := by decide +kernel

private def box36653_1_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram319_run8.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453536250626052438032608140652053a8))).map Grid.toRows)
private def box36653_1_gram319_run16 : Option (Grid 11) := box36653_1_gram319_run16Rows.map Grid.ofRows
private theorem box36653_1_gram319_run16_eq : (box36653_1_gram319_run8.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453536250626052438032608140652053a8)) = box36653_1_gram319_run16 := by decide +kernel

private def box36653_1_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram319_run16.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453))).map Grid.toRows)
private def box36653_1_gram319_run24 : Option (Grid 11) := box36653_1_gram319_run24Rows.map Grid.ofRows
private theorem box36653_1_gram319_run24_eq : (box36653_1_gram319_run16.bind (run row36653Orientation.signs 8 0x5431546053604360316065206120618440636453)) = box36653_1_gram319_run24 := by decide +kernel

private def box36653_1_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram319_run24.bind (run row36653Orientation.signs 2 0x54315460))).map Grid.toRows)
private def box36653_1_gram319_run32 : Option (Grid 11) := box36653_1_gram319_run32Rows.map Grid.ofRows
private theorem box36653_1_gram319_run32_eq : (box36653_1_gram319_run24.bind (run row36653Orientation.signs 2 0x54315460)) = box36653_1_gram319_run32 := by decide +kernel

private theorem box36653_1_gram319_run : box36653_1_gram317_right.bind (run row36653Orientation.signs 34 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340541053a8a35465434051534065205410) = box36653_1_gram319_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340541053a8a35465434051534065205410 box36653_1_gram319_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340 box36653_1_gram319_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x5431546053604360316065206120618440636453536250626052438032608140652053a8 box36653_1_gram319_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5431546053604360316065206120618440636453 box36653_1_gram319_run24_eq (box36653_1_gram319_run32_eq))))

def box36653_1_gram319 : Tree 11 := .close 34 0x5431546053604360316065206120618440636453536250626052438032608140652053a86584a354645365436052405143805340541053a8a35465434051534065205410
private theorem box36653_1_gram319_checked : box36653_1_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram317_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram319_run (by decide +kernel)

def box36653_1_gram317 : Tree 11 := .split 1 0x53a8 0 5 (169159435637610) box36653_1_gram318 box36653_1_gram319
private theorem box36653_1_gram317_checked : box36653_1_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram316_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram317_run box36653_1_gram317_left_eq box36653_1_gram317_right_eq box36653_1_gram318_checked box36653_1_gram319_checked

private def box36653_1_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram316_right.bind (run row36653Orientation.signs 8 0x653163213260615031406520632061204385326553a465846184a35440836453604340514380215053408140652054104385604340515041534054a853a8))).map Grid.toRows)
private def box36653_1_gram320_run0 : Option (Grid 11) := box36653_1_gram320_run0Rows.map Grid.ofRows
private theorem box36653_1_gram320_run0_eq : (box36653_1_gram316_right.bind (run row36653Orientation.signs 8 0x653163213260615031406520632061204385326553a465846184a35440836453604340514380215053408140652054104385604340515041534054a853a8)) = box36653_1_gram320_run0 := by decide +kernel

private def box36653_1_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram320_run0.bind (run row36653Orientation.signs 8 0x653163213260615031406520632061204385326553a465846184a354408364536043405143802150534081406520))).map Grid.toRows)
private def box36653_1_gram320_run8 : Option (Grid 11) := box36653_1_gram320_run8Rows.map Grid.ofRows
private theorem box36653_1_gram320_run8_eq : (box36653_1_gram320_run0.bind (run row36653Orientation.signs 8 0x653163213260615031406520632061204385326553a465846184a354408364536043405143802150534081406520)) = box36653_1_gram320_run8 := by decide +kernel

private def box36653_1_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram320_run8.bind (run row36653Orientation.signs 8 0x653163213260615031406520632061204385326553a465846184a3544083))).map Grid.toRows)
private def box36653_1_gram320_run16 : Option (Grid 11) := box36653_1_gram320_run16Rows.map Grid.ofRows
private theorem box36653_1_gram320_run16_eq : (box36653_1_gram320_run8.bind (run row36653Orientation.signs 8 0x653163213260615031406520632061204385326553a465846184a3544083)) = box36653_1_gram320_run16 := by decide +kernel

private def box36653_1_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram320_run16.bind (run row36653Orientation.signs 7 0x6531632132606150314065206320))).map Grid.toRows)
private def box36653_1_gram320_run24 : Option (Grid 11) := box36653_1_gram320_run24Rows.map Grid.ofRows
private theorem box36653_1_gram320_run24_eq : (box36653_1_gram320_run16.bind (run row36653Orientation.signs 7 0x6531632132606150314065206320)) = box36653_1_gram320_run24 := by decide +kernel

private theorem box36653_1_gram320_run : box36653_1_gram316_right.bind (run row36653Orientation.signs 31 0x653163213260615031406520632061204385326553a465846184a35440836453604340514380215053408140652054104385604340515041534054a853a8) = box36653_1_gram320_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x653163213260615031406520632061204385326553a465846184a35440836453604340514380215053408140652054104385604340515041534054a853a8 box36653_1_gram320_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x653163213260615031406520632061204385326553a465846184a354408364536043405143802150534081406520 box36653_1_gram320_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x653163213260615031406520632061204385326553a465846184a3544083 box36653_1_gram320_run16_eq (box36653_1_gram320_run24_eq)))

def box36653_1_gram320 : Tree 11 := .close 31 0x653163213260615031406520632061204385326553a465846184a35440836453604340514380215053408140652054104385604340515041534054a853a8
private theorem box36653_1_gram320_checked : box36653_1_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram316_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram320_run (by decide +kernel)

def box36653_1_gram316 : Tree 11 := .split 14 0x4083405143805410a384408340514380541053106083408331808130 5 8 (-39569293513950) box36653_1_gram317 box36653_1_gram320
private theorem box36653_1_gram316_checked : box36653_1_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram284_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram316_run box36653_1_gram316_left_eq box36653_1_gram316_right_eq box36653_1_gram317_checked box36653_1_gram320_checked

def box36653_1_gram284 : Tree 11 := .split 1 0x4051 0 8 (143241407212878) box36653_1_gram285 box36653_1_gram316
theorem box36653_1_gram284_checked : box36653_1_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram258_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram284_run box36653_1_gram284_left_eq box36653_1_gram284_right_eq box36653_1_gram285_checked box36653_1_gram316_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
