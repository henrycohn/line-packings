module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram294_left.bind (run row17503Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box17503_3_gram295_run0 : Option (Grid 11) := box17503_3_gram295_run0Rows.map Grid.ofRows
private theorem box17503_3_gram295_run0_eq : (box17503_3_gram294_left.bind (run row17503Orientation.signs 1 0x61a4)) = box17503_3_gram295_run0 := by decide +kernel

private theorem box17503_3_gram295_run : box17503_3_gram294_left.bind (run row17503Orientation.signs 1 0x61a4) = box17503_3_gram295_run0 :=
  box17503_3_gram295_run0_eq

private def box17503_3_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram295_run0 0 0 8 10 (-144482044541166) false).map Grid.toRows)
private def box17503_3_gram295_left : Option (Grid 11) := box17503_3_gram295_leftRows.map Grid.ofRows
private theorem box17503_3_gram295_left_eq : splitChild? row17503Orientation.signs box17503_3_gram295_run0 0 0 8 10 (-144482044541166) false = box17503_3_gram295_left := by decide +kernel

private def box17503_3_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram295_run0 0 0 8 10 (-144482044541166) true).map Grid.toRows)
private def box17503_3_gram295_right : Option (Grid 11) := box17503_3_gram295_rightRows.map Grid.ofRows
private theorem box17503_3_gram295_right_eq : splitChild? row17503Orientation.signs box17503_3_gram295_run0 0 0 8 10 (-144482044541166) true = box17503_3_gram295_right := by decide +kernel

private def box17503_3_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram295_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_3_gram296_run0 : Option (Grid 11) := box17503_3_gram296_run0Rows.map Grid.ofRows
private theorem box17503_3_gram296_run0_eq : (box17503_3_gram295_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285)) = box17503_3_gram296_run0 := by decide +kernel

private theorem box17503_3_gram296_run : box17503_3_gram295_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285) = box17503_3_gram296_run0 :=
  box17503_3_gram296_run0_eq

private def box17503_3_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram296_run0 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram296_left : Option (Grid 11) := box17503_3_gram296_leftRows.map Grid.ofRows
private theorem box17503_3_gram296_left_eq : splitChild? row17503Orientation.signs box17503_3_gram296_run0 0 0 1 8 (46575634123925) false = box17503_3_gram296_left := by decide +kernel

private def box17503_3_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram296_run0 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram296_right : Option (Grid 11) := box17503_3_gram296_rightRows.map Grid.ofRows
private theorem box17503_3_gram296_right_eq : splitChild? row17503Orientation.signs box17503_3_gram296_run0 0 0 1 8 (46575634123925) true = box17503_3_gram296_right := by decide +kernel

private def box17503_3_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram296_left.bind (run row17503Orientation.signs 7 0x8671612090769781708187312180))).map Grid.toRows)
private def box17503_3_gram297_run0 : Option (Grid 11) := box17503_3_gram297_run0Rows.map Grid.ofRows
private theorem box17503_3_gram297_run0_eq : (box17503_3_gram296_left.bind (run row17503Orientation.signs 7 0x8671612090769781708187312180)) = box17503_3_gram297_run0 := by decide +kernel

private theorem box17503_3_gram297_run : box17503_3_gram296_left.bind (run row17503Orientation.signs 7 0x8671612090769781708187312180) = box17503_3_gram297_run0 :=
  box17503_3_gram297_run0_eq

private def box17503_3_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram297_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram297_left : Option (Grid 11) := box17503_3_gram297_leftRows.map Grid.ofRows
private theorem box17503_3_gram297_left_eq : splitChild? row17503Orientation.signs box17503_3_gram297_run0 0 0 1 10 (118754469714581) false = box17503_3_gram297_left := by decide +kernel

private def box17503_3_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram297_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram297_right : Option (Grid 11) := box17503_3_gram297_rightRows.map Grid.ofRows
private theorem box17503_3_gram297_right_eq : splitChild? row17503Orientation.signs box17503_3_gram297_run0 0 0 1 10 (118754469714581) true = box17503_3_gram297_right := by decide +kernel

private def box17503_3_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram297_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980428042a1a081a04190414210408184a1))).map Grid.toRows)
private def box17503_3_gram298_run0 : Option (Grid 11) := box17503_3_gram298_run0Rows.map Grid.ofRows
private theorem box17503_3_gram298_run0_eq : (box17503_3_gram297_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980428042a1a081a04190414210408184a1)) = box17503_3_gram298_run0 := by decide +kernel

private def box17503_3_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram298_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980))).map Grid.toRows)
private def box17503_3_gram298_run8 : Option (Grid 11) := box17503_3_gram298_run8Rows.map Grid.ofRows
private theorem box17503_3_gram298_run8_eq : (box17503_3_gram298_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980)) = box17503_3_gram298_run8 := by decide +kernel

private def box17503_3_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram298_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a0))).map Grid.toRows)
private def box17503_3_gram298_run16 : Option (Grid 11) := box17503_3_gram298_run16Rows.map Grid.ofRows
private theorem box17503_3_gram298_run16_eq : (box17503_3_gram298_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a0)) = box17503_3_gram298_run16 := by decide +kernel

private def box17503_3_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram298_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a240))).map Grid.toRows)
private def box17503_3_gram298_run24 : Option (Grid 11) := box17503_3_gram298_run24Rows.map Grid.ofRows
private theorem box17503_3_gram298_run24_eq : (box17503_3_gram298_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a482a14280a940a240)) = box17503_3_gram298_run24 := by decide +kernel

private def box17503_3_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram298_run24.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_3_gram298_run32 : Option (Grid 11) := box17503_3_gram298_run32Rows.map Grid.ofRows
private theorem box17503_3_gram298_run32_eq : (box17503_3_gram298_run24.bind (run row17503Orientation.signs 1 0x8420)) = box17503_3_gram298_run32 := by decide +kernel

private theorem box17503_3_gram298_run : box17503_3_gram297_left.bind (run row17503Orientation.signs 33 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980428042a1a081a04190414210408184a1) = box17503_3_gram298_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980428042a1a081a04190414210408184a1 box17503_3_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980 box17503_3_gram298_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a0 box17503_3_gram298_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8420429682a5a28592a482a14280a940a240 box17503_3_gram298_run24_eq (box17503_3_gram298_run32_eq))))

def box17503_3_gram298 : Tree 11 := .close 33 0x8420429682a5a28592a482a14280a940a2406420429682a592a460849062408184a04280a240642092a46084408184a0a980428042a1a081a04190414210408184a1
private theorem box17503_3_gram298_checked : box17503_3_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram297_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram298_run (by decide +kernel)

private def box17503_3_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram297_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1))).map Grid.toRows)
private def box17503_3_gram299_run0 : Option (Grid 11) := box17503_3_gram299_run0Rows.map Grid.ofRows
private theorem box17503_3_gram299_run0_eq : (box17503_3_gram297_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1)) = box17503_3_gram299_run0 := by decide +kernel

private theorem box17503_3_gram299_run : box17503_3_gram297_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1) = box17503_3_gram299_run0 :=
  box17503_3_gram299_run0_eq

private def box17503_3_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram299_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram299_left : Option (Grid 11) := box17503_3_gram299_leftRows.map Grid.ofRows
private theorem box17503_3_gram299_left_eq : splitChild? row17503Orientation.signs box17503_3_gram299_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram299_left := by decide +kernel

private def box17503_3_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram299_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram299_right : Option (Grid 11) := box17503_3_gram299_rightRows.map Grid.ofRows
private theorem box17503_3_gram299_right_eq : splitChild? row17503Orientation.signs box17503_3_gram299_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram299_right := by decide +kernel

private def box17503_3_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram299_left.bind (run row17503Orientation.signs 8 0x429692a442806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0))).map Grid.toRows)
private def box17503_3_gram300_run0 : Option (Grid 11) := box17503_3_gram300_run0Rows.map Grid.ofRows
private theorem box17503_3_gram300_run0_eq : (box17503_3_gram299_left.bind (run row17503Orientation.signs 8 0x429692a442806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0)) = box17503_3_gram300_run0 := by decide +kernel

private def box17503_3_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram300_run0.bind (run row17503Orientation.signs 8 0x429692a442806420429692a46084408184a0a98042806420))).map Grid.toRows)
private def box17503_3_gram300_run8 : Option (Grid 11) := box17503_3_gram300_run8Rows.map Grid.ofRows
private theorem box17503_3_gram300_run8_eq : (box17503_3_gram300_run0.bind (run row17503Orientation.signs 8 0x429692a442806420429692a46084408184a0a98042806420)) = box17503_3_gram300_run8 := by decide +kernel

private def box17503_3_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram300_run8.bind (run row17503Orientation.signs 4 0x429692a442806420))).map Grid.toRows)
private def box17503_3_gram300_run16 : Option (Grid 11) := box17503_3_gram300_run16Rows.map Grid.ofRows
private theorem box17503_3_gram300_run16_eq : (box17503_3_gram300_run8.bind (run row17503Orientation.signs 4 0x429692a442806420)) = box17503_3_gram300_run16 := by decide +kernel

private theorem box17503_3_gram300_run : box17503_3_gram299_left.bind (run row17503Orientation.signs 20 0x429692a442806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0) = box17503_3_gram300_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x429692a442806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0 box17503_3_gram300_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x429692a442806420429692a46084408184a0a98042806420 box17503_3_gram300_run8_eq (box17503_3_gram300_run16_eq))

def box17503_3_gram300 : Tree 11 := .close 20 0x429692a442806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0
private theorem box17503_3_gram300_checked : box17503_3_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram299_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram300_run (by decide +kernel)

private def box17503_3_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram299_right.bind (run row17503Orientation.signs 5 0x42a14210218082a5a285))).map Grid.toRows)
private def box17503_3_gram301_run0 : Option (Grid 11) := box17503_3_gram301_run0Rows.map Grid.ofRows
private theorem box17503_3_gram301_run0_eq : (box17503_3_gram299_right.bind (run row17503Orientation.signs 5 0x42a14210218082a5a285)) = box17503_3_gram301_run0 := by decide +kernel

private theorem box17503_3_gram301_run : box17503_3_gram299_right.bind (run row17503Orientation.signs 5 0x42a14210218082a5a285) = box17503_3_gram301_run0 :=
  box17503_3_gram301_run0_eq

private def box17503_3_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram301_run0 0 0 1 8 (21682040778857) false).map Grid.toRows)
private def box17503_3_gram301_left : Option (Grid 11) := box17503_3_gram301_leftRows.map Grid.ofRows
private theorem box17503_3_gram301_left_eq : splitChild? row17503Orientation.signs box17503_3_gram301_run0 0 0 1 8 (21682040778857) false = box17503_3_gram301_left := by decide +kernel

private def box17503_3_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram301_run0 0 0 1 8 (21682040778857) true).map Grid.toRows)
private def box17503_3_gram301_right : Option (Grid 11) := box17503_3_gram301_rightRows.map Grid.ofRows
private theorem box17503_3_gram301_right_eq : splitChild? row17503Orientation.signs box17503_3_gram301_run0 0 0 1 8 (21682040778857) true = box17503_3_gram301_right := by decide +kernel

private def box17503_3_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram301_left.bind (run row17503Orientation.signs 4 0xa18787a1a8718731))).map Grid.toRows)
private def box17503_3_gram302_run0 : Option (Grid 11) := box17503_3_gram302_run0Rows.map Grid.ofRows
private theorem box17503_3_gram302_run0_eq : (box17503_3_gram301_left.bind (run row17503Orientation.signs 4 0xa18787a1a8718731)) = box17503_3_gram302_run0 := by decide +kernel

private theorem box17503_3_gram302_run : box17503_3_gram301_left.bind (run row17503Orientation.signs 4 0xa18787a1a8718731) = box17503_3_gram302_run0 :=
  box17503_3_gram302_run0_eq

def box17503_3_gram302 : Tree 11 := .close 4 0xa18787a1a8718731
private theorem box17503_3_gram302_checked : box17503_3_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram302_run (by decide +kernel)

private def box17503_3_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram301_right.bind (run row17503Orientation.signs 8 0x108381a2805282a1a28182a02180a24050a850a24281a081408180312180))).map Grid.toRows)
private def box17503_3_gram303_run0 : Option (Grid 11) := box17503_3_gram303_run0Rows.map Grid.ofRows
private theorem box17503_3_gram303_run0_eq : (box17503_3_gram301_right.bind (run row17503Orientation.signs 8 0x108381a2805282a1a28182a02180a24050a850a24281a081408180312180)) = box17503_3_gram303_run0 := by decide +kernel

private def box17503_3_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram303_run0.bind (run row17503Orientation.signs 7 0x108381a2805282a1a28182a02180))).map Grid.toRows)
private def box17503_3_gram303_run8 : Option (Grid 11) := box17503_3_gram303_run8Rows.map Grid.ofRows
private theorem box17503_3_gram303_run8_eq : (box17503_3_gram303_run0.bind (run row17503Orientation.signs 7 0x108381a2805282a1a28182a02180)) = box17503_3_gram303_run8 := by decide +kernel

private theorem box17503_3_gram303_run : box17503_3_gram301_right.bind (run row17503Orientation.signs 15 0x108381a2805282a1a28182a02180a24050a850a24281a081408180312180) = box17503_3_gram303_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x108381a2805282a1a28182a02180a24050a850a24281a081408180312180 box17503_3_gram303_run0_eq (box17503_3_gram303_run8_eq)

def box17503_3_gram303 : Tree 11 := .close 15 0x108381a2805282a1a28182a02180a24050a850a24281a081408180312180
private theorem box17503_3_gram303_checked : box17503_3_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram301_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram303_run (by decide +kernel)

def box17503_3_gram301 : Tree 11 := .split 5 0x42a14210218082a5a285 1 8 (21682040778857) box17503_3_gram302 box17503_3_gram303
private theorem box17503_3_gram301_checked : box17503_3_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram299_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram301_run box17503_3_gram301_left_eq box17503_3_gram301_right_eq box17503_3_gram302_checked box17503_3_gram303_checked

def box17503_3_gram299 : Tree 11 := .split 4 0xa041408191a484a1 8 10 (-170209619367750) box17503_3_gram300 box17503_3_gram301
private theorem box17503_3_gram299_checked : box17503_3_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram297_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram299_run box17503_3_gram299_left_eq box17503_3_gram299_right_eq box17503_3_gram300_checked box17503_3_gram301_checked

def box17503_3_gram297 : Tree 11 := .split 7 0x8671612090769781708187312180 1 10 (118754469714581) box17503_3_gram298 box17503_3_gram299
private theorem box17503_3_gram297_checked : box17503_3_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram296_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram297_run box17503_3_gram297_left_eq box17503_3_gram297_right_eq box17503_3_gram298_checked box17503_3_gram299_checked

private def box17503_3_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram296_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_3_gram304_run0 : Option (Grid 11) := box17503_3_gram304_run0Rows.map Grid.ofRows
private theorem box17503_3_gram304_run0_eq : (box17503_3_gram296_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_3_gram304_run0 := by decide +kernel

private theorem box17503_3_gram304_run : box17503_3_gram296_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_3_gram304_run0 :=
  box17503_3_gram304_run0_eq

private def box17503_3_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram304_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram304_left : Option (Grid 11) := box17503_3_gram304_leftRows.map Grid.ofRows
private theorem box17503_3_gram304_left_eq : splitChild? row17503Orientation.signs box17503_3_gram304_run0 0 0 1 10 (118754469714581) false = box17503_3_gram304_left := by decide +kernel

private def box17503_3_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram304_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram304_right : Option (Grid 11) := box17503_3_gram304_rightRows.map Grid.ofRows
private theorem box17503_3_gram304_right_eq : splitChild? row17503Orientation.signs box17503_3_gram304_run0 0 0 1 10 (118754469714581) true = box17503_3_gram304_right := by decide +kernel

private def box17503_3_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram304_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1))).map Grid.toRows)
private def box17503_3_gram305_run0 : Option (Grid 11) := box17503_3_gram305_run0Rows.map Grid.ofRows
private theorem box17503_3_gram305_run0_eq : (box17503_3_gram304_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1)) = box17503_3_gram305_run0 := by decide +kernel

private theorem box17503_3_gram305_run : box17503_3_gram304_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1) = box17503_3_gram305_run0 :=
  box17503_3_gram305_run0_eq

private def box17503_3_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram305_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram305_left : Option (Grid 11) := box17503_3_gram305_leftRows.map Grid.ofRows
private theorem box17503_3_gram305_left_eq : splitChild? row17503Orientation.signs box17503_3_gram305_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram305_left := by decide +kernel

private def box17503_3_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram305_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram305_right : Option (Grid 11) := box17503_3_gram305_rightRows.map Grid.ofRows
private theorem box17503_3_gram305_right_eq : splitChild? row17503Orientation.signs box17503_3_gram305_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram305_right := by decide +kernel

private def box17503_3_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram305_left.bind (run row17503Orientation.signs 4 0x90414280408184a0))).map Grid.toRows)
private def box17503_3_gram306_run0 : Option (Grid 11) := box17503_3_gram306_run0Rows.map Grid.ofRows
private theorem box17503_3_gram306_run0_eq : (box17503_3_gram305_left.bind (run row17503Orientation.signs 4 0x90414280408184a0)) = box17503_3_gram306_run0 := by decide +kernel

private theorem box17503_3_gram306_run : box17503_3_gram305_left.bind (run row17503Orientation.signs 4 0x90414280408184a0) = box17503_3_gram306_run0 :=
  box17503_3_gram306_run0_eq

private def box17503_3_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram306_run0 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram306_left : Option (Grid 11) := box17503_3_gram306_leftRows.map Grid.ofRows
private theorem box17503_3_gram306_left_eq : splitChild? row17503Orientation.signs box17503_3_gram306_run0 0 0 1 8 (71469227468993) false = box17503_3_gram306_left := by decide +kernel

private def box17503_3_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram306_run0 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram306_right : Option (Grid 11) := box17503_3_gram306_rightRows.map Grid.ofRows
private theorem box17503_3_gram306_right_eq : splitChild? row17503Orientation.signs box17503_3_gram306_run0 0 0 1 8 (71469227468993) true = box17503_3_gram306_right := by decide +kernel

private def box17503_3_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram306_left.bind (run row17503Orientation.signs 8 0xa852a281a271218082407296429692a497a1a9804280642091849084a08140818031))).map Grid.toRows)
private def box17503_3_gram307_run0 : Option (Grid 11) := box17503_3_gram307_run0Rows.map Grid.ofRows
private theorem box17503_3_gram307_run0_eq : (box17503_3_gram306_left.bind (run row17503Orientation.signs 8 0xa852a281a271218082407296429692a497a1a9804280642091849084a08140818031)) = box17503_3_gram307_run0 := by decide +kernel

private def box17503_3_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram307_run0.bind (run row17503Orientation.signs 8 0xa852a281a271218082407296429692a497a1))).map Grid.toRows)
private def box17503_3_gram307_run8 : Option (Grid 11) := box17503_3_gram307_run8Rows.map Grid.ofRows
private theorem box17503_3_gram307_run8_eq : (box17503_3_gram307_run0.bind (run row17503Orientation.signs 8 0xa852a281a271218082407296429692a497a1)) = box17503_3_gram307_run8 := by decide +kernel

private def box17503_3_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram307_run8.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_3_gram307_run16 : Option (Grid 11) := box17503_3_gram307_run16Rows.map Grid.ofRows
private theorem box17503_3_gram307_run16_eq : (box17503_3_gram307_run8.bind (run row17503Orientation.signs 1 0xa852)) = box17503_3_gram307_run16 := by decide +kernel

private theorem box17503_3_gram307_run : box17503_3_gram306_left.bind (run row17503Orientation.signs 17 0xa852a281a271218082407296429692a497a1a9804280642091849084a08140818031) = box17503_3_gram307_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa852a281a271218082407296429692a497a1a9804280642091849084a08140818031 box17503_3_gram307_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a281a271218082407296429692a497a1 box17503_3_gram307_run8_eq (box17503_3_gram307_run16_eq))

def box17503_3_gram307 : Tree 11 := .close 17 0xa852a281a271218082407296429692a497a1a9804280642091849084a08140818031
private theorem box17503_3_gram307_checked : box17503_3_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram306_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram307_run (by decide +kernel)

private def box17503_3_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram306_right.bind (run row17503Orientation.signs 8 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180642082a5a2859184a081408182318031))).map Grid.toRows)
private def box17503_3_gram308_run0 : Option (Grid 11) := box17503_3_gram308_run0Rows.map Grid.ofRows
private theorem box17503_3_gram308_run0_eq : (box17503_3_gram306_right.bind (run row17503Orientation.signs 8 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180642082a5a2859184a081408182318031)) = box17503_3_gram308_run0 := by decide +kernel

private def box17503_3_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram308_run0.bind (run row17503Orientation.signs 8 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180))).map Grid.toRows)
private def box17503_3_gram308_run8 : Option (Grid 11) := box17503_3_gram308_run8Rows.map Grid.ofRows
private theorem box17503_3_gram308_run8_eq : (box17503_3_gram308_run0.bind (run row17503Orientation.signs 8 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180)) = box17503_3_gram308_run8 := by decide +kernel

private def box17503_3_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram308_run8.bind (run row17503Orientation.signs 8 0xa291a271a921a9802180824072964296927682a5a28590a491a2))).map Grid.toRows)
private def box17503_3_gram308_run16 : Option (Grid 11) := box17503_3_gram308_run16Rows.map Grid.ofRows
private theorem box17503_3_gram308_run16_eq : (box17503_3_gram308_run8.bind (run row17503Orientation.signs 8 0xa291a271a921a9802180824072964296927682a5a28590a491a2)) = box17503_3_gram308_run16 := by decide +kernel

private def box17503_3_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram308_run16.bind (run row17503Orientation.signs 5 0xa291a271a921a9802180))).map Grid.toRows)
private def box17503_3_gram308_run24 : Option (Grid 11) := box17503_3_gram308_run24Rows.map Grid.ofRows
private theorem box17503_3_gram308_run24_eq : (box17503_3_gram308_run16.bind (run row17503Orientation.signs 5 0xa291a271a921a9802180)) = box17503_3_gram308_run24 := by decide +kernel

private theorem box17503_3_gram308_run : box17503_3_gram306_right.bind (run row17503Orientation.signs 29 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180642082a5a2859184a081408182318031) = box17503_3_gram308_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180642082a5a2859184a081408182318031 box17503_3_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180 box17503_3_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a271a921a9802180824072964296927682a5a28590a491a2 box17503_3_gram308_run16_eq (box17503_3_gram308_run24_eq)))

def box17503_3_gram308 : Tree 11 := .close 29 0xa291a271a921a9802180824072964296927682a5a28590a491a2a08297a192a172a1a0418231a9802180642082a5a2859184a081408182318031
private theorem box17503_3_gram308_checked : box17503_3_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram306_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram308_run (by decide +kernel)

def box17503_3_gram306 : Tree 11 := .split 4 0x90414280408184a0 1 8 (71469227468993) box17503_3_gram307 box17503_3_gram308
private theorem box17503_3_gram306_checked : box17503_3_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram305_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram306_run box17503_3_gram306_left_eq box17503_3_gram306_right_eq box17503_3_gram307_checked box17503_3_gram308_checked

private def box17503_3_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram305_right.bind (run row17503Orientation.signs 8 0x92a4a980428032109041218082a5a285))).map Grid.toRows)
private def box17503_3_gram309_run0 : Option (Grid 11) := box17503_3_gram309_run0Rows.map Grid.ofRows
private theorem box17503_3_gram309_run0_eq : (box17503_3_gram305_right.bind (run row17503Orientation.signs 8 0x92a4a980428032109041218082a5a285)) = box17503_3_gram309_run0 := by decide +kernel

private theorem box17503_3_gram309_run : box17503_3_gram305_right.bind (run row17503Orientation.signs 8 0x92a4a980428032109041218082a5a285) = box17503_3_gram309_run0 :=
  box17503_3_gram309_run0_eq

private def box17503_3_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram309_run0 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram309_left : Option (Grid 11) := box17503_3_gram309_leftRows.map Grid.ofRows
private theorem box17503_3_gram309_left_eq : splitChild? row17503Orientation.signs box17503_3_gram309_run0 0 0 1 8 (71469227468993) false = box17503_3_gram309_left := by decide +kernel

private def box17503_3_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram309_run0 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram309_right : Option (Grid 11) := box17503_3_gram309_rightRows.map Grid.ofRows
private theorem box17503_3_gram309_right_eq : splitChild? row17503Orientation.signs box17503_3_gram309_run0 0 0 1 8 (71469227468993) true = box17503_3_gram309_right := by decide +kernel

private def box17503_3_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram309_left.bind (run row17503Orientation.signs 8 0x805282a1a28182712180827070a850a8a087708350a287a17281a08187318031))).map Grid.toRows)
private def box17503_3_gram310_run0 : Option (Grid 11) := box17503_3_gram310_run0Rows.map Grid.ofRows
private theorem box17503_3_gram310_run0_eq : (box17503_3_gram309_left.bind (run row17503Orientation.signs 8 0x805282a1a28182712180827070a850a8a087708350a287a17281a08187318031)) = box17503_3_gram310_run0 := by decide +kernel

private def box17503_3_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram310_run0.bind (run row17503Orientation.signs 8 0x805282a1a28182712180827070a850a8))).map Grid.toRows)
private def box17503_3_gram310_run8 : Option (Grid 11) := box17503_3_gram310_run8Rows.map Grid.ofRows
private theorem box17503_3_gram310_run8_eq : (box17503_3_gram310_run0.bind (run row17503Orientation.signs 8 0x805282a1a28182712180827070a850a8)) = box17503_3_gram310_run8 := by decide +kernel

private theorem box17503_3_gram310_run : box17503_3_gram309_left.bind (run row17503Orientation.signs 16 0x805282a1a28182712180827070a850a8a087708350a287a17281a08187318031) = box17503_3_gram310_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x805282a1a28182712180827070a850a8a087708350a287a17281a08187318031 box17503_3_gram310_run0_eq (box17503_3_gram310_run8_eq)

def box17503_3_gram310 : Tree 11 := .close 16 0x805282a1a28182712180827070a850a8a087708350a287a17281a08187318031
private theorem box17503_3_gram310_checked : box17503_3_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram309_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram310_run (by decide +kernel)

private def box17503_3_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram309_right.bind (run row17503Orientation.signs 8 0x21a77296a285976272a1928182a0a280218082a5a285a08182318031))).map Grid.toRows)
private def box17503_3_gram311_run0 : Option (Grid 11) := box17503_3_gram311_run0Rows.map Grid.ofRows
private theorem box17503_3_gram311_run0_eq : (box17503_3_gram309_right.bind (run row17503Orientation.signs 8 0x21a77296a285976272a1928182a0a280218082a5a285a08182318031)) = box17503_3_gram311_run0 := by decide +kernel

private def box17503_3_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram311_run0.bind (run row17503Orientation.signs 6 0x21a77296a285976272a19281))).map Grid.toRows)
private def box17503_3_gram311_run8 : Option (Grid 11) := box17503_3_gram311_run8Rows.map Grid.ofRows
private theorem box17503_3_gram311_run8_eq : (box17503_3_gram311_run0.bind (run row17503Orientation.signs 6 0x21a77296a285976272a19281)) = box17503_3_gram311_run8 := by decide +kernel

private theorem box17503_3_gram311_run : box17503_3_gram309_right.bind (run row17503Orientation.signs 14 0x21a77296a285976272a1928182a0a280218082a5a285a08182318031) = box17503_3_gram311_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a285976272a1928182a0a280218082a5a285a08182318031 box17503_3_gram311_run0_eq (box17503_3_gram311_run8_eq)

def box17503_3_gram311 : Tree 11 := .close 14 0x21a77296a285976272a1928182a0a280218082a5a285a08182318031
private theorem box17503_3_gram311_checked : box17503_3_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram309_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram311_run (by decide +kernel)

def box17503_3_gram309 : Tree 11 := .split 8 0x92a4a980428032109041218082a5a285 1 8 (71469227468993) box17503_3_gram310 box17503_3_gram311
private theorem box17503_3_gram309_checked : box17503_3_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram305_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram309_run box17503_3_gram309_left_eq box17503_3_gram309_right_eq box17503_3_gram310_checked box17503_3_gram311_checked

def box17503_3_gram305 : Tree 11 := .split 5 0x42a1a0414210408184a1 8 10 (-170209619367750) box17503_3_gram306 box17503_3_gram309
private theorem box17503_3_gram305_checked : box17503_3_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram304_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram305_run box17503_3_gram305_left_eq box17503_3_gram305_right_eq box17503_3_gram306_checked box17503_3_gram309_checked

private def box17503_3_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram304_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1))).map Grid.toRows)
private def box17503_3_gram312_run0 : Option (Grid 11) := box17503_3_gram312_run0Rows.map Grid.ofRows
private theorem box17503_3_gram312_run0_eq : (box17503_3_gram304_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1)) = box17503_3_gram312_run0 := by decide +kernel

private theorem box17503_3_gram312_run : box17503_3_gram304_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1) = box17503_3_gram312_run0 :=
  box17503_3_gram312_run0_eq

private def box17503_3_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram312_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram312_left : Option (Grid 11) := box17503_3_gram312_leftRows.map Grid.ofRows
private theorem box17503_3_gram312_left_eq : splitChild? row17503Orientation.signs box17503_3_gram312_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram312_left := by decide +kernel

private def box17503_3_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram312_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram312_right : Option (Grid 11) := box17503_3_gram312_rightRows.map Grid.ofRows
private theorem box17503_3_gram312_right_eq : splitChild? row17503Orientation.signs box17503_3_gram312_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram312_right := by decide +kernel

private def box17503_3_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram312_left.bind (run row17503Orientation.signs 6 0x84a0a0419041408191a884a1))).map Grid.toRows)
private def box17503_3_gram313_run0 : Option (Grid 11) := box17503_3_gram313_run0Rows.map Grid.ofRows
private theorem box17503_3_gram313_run0_eq : (box17503_3_gram312_left.bind (run row17503Orientation.signs 6 0x84a0a0419041408191a884a1)) = box17503_3_gram313_run0 := by decide +kernel

private theorem box17503_3_gram313_run : box17503_3_gram312_left.bind (run row17503Orientation.signs 6 0x84a0a0419041408191a884a1) = box17503_3_gram313_run0 :=
  box17503_3_gram313_run0_eq

private def box17503_3_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram313_run0 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram313_left : Option (Grid 11) := box17503_3_gram313_leftRows.map Grid.ofRows
private theorem box17503_3_gram313_left_eq : splitChild? row17503Orientation.signs box17503_3_gram313_run0 0 0 1 8 (71469227468993) false = box17503_3_gram313_left := by decide +kernel

private def box17503_3_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram313_run0 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram313_right : Option (Grid 11) := box17503_3_gram313_rightRows.map Grid.ofRows
private theorem box17503_3_gram313_right_eq : splitChild? row17503Orientation.signs box17503_3_gram313_run0 0 0 1 8 (71469227468993) true = box17503_3_gram313_right := by decide +kernel

private def box17503_3_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram313_left.bind (run row17503Orientation.signs 8 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280642084a14281a0819081408180312180))).map Grid.toRows)
private def box17503_3_gram314_run0 : Option (Grid 11) := box17503_3_gram314_run0Rows.map Grid.ofRows
private theorem box17503_3_gram314_run0_eq : (box17503_3_gram313_left.bind (run row17503Orientation.signs 8 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280642084a14281a0819081408180312180)) = box17503_3_gram314_run0 := by decide +kernel

private def box17503_3_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram314_run0.bind (run row17503Orientation.signs 8 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280))).map Grid.toRows)
private def box17503_3_gram314_run8 : Option (Grid 11) := box17503_3_gram314_run8Rows.map Grid.ofRows
private theorem box17503_3_gram314_run8_eq : (box17503_3_gram314_run0.bind (run row17503Orientation.signs 8 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280)) = box17503_3_gram314_run8 := by decide +kernel

private def box17503_3_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram314_run8.bind (run row17503Orientation.signs 8 0x64926482928186718721218082408420642061207296429682a5))).map Grid.toRows)
private def box17503_3_gram314_run16 : Option (Grid 11) := box17503_3_gram314_run16Rows.map Grid.ofRows
private theorem box17503_3_gram314_run16_eq : (box17503_3_gram314_run8.bind (run row17503Orientation.signs 8 0x64926482928186718721218082408420642061207296429682a5)) = box17503_3_gram314_run16 := by decide +kernel

private def box17503_3_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram314_run16.bind (run row17503Orientation.signs 5 0x64926482928186718721))).map Grid.toRows)
private def box17503_3_gram314_run24 : Option (Grid 11) := box17503_3_gram314_run24Rows.map Grid.ofRows
private theorem box17503_3_gram314_run24_eq : (box17503_3_gram314_run16.bind (run row17503Orientation.signs 5 0x64926482928186718721)) = box17503_3_gram314_run24 := by decide +kernel

private theorem box17503_3_gram314_run : box17503_3_gram313_left.bind (run row17503Orientation.signs 29 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280642084a14281a0819081408180312180) = box17503_3_gram314_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280642084a14281a0819081408180312180 box17503_3_gram314_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280 box17503_3_gram314_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x64926482928186718721218082408420642061207296429682a5 box17503_3_gram314_run16_eq (box17503_3_gram314_run24_eq)))

def box17503_3_gram314 : Tree 11 := .close 29 0x64926482928186718721218082408420642061207296429682a5a28592a46194825454324081a9804280642084a14281a0819081408180312180
private theorem box17503_3_gram314_checked : box17503_3_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram313_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram314_run (by decide +kernel)

private def box17503_3_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram313_right.bind (run row17503Orientation.signs 8 0x2176619491a2728164806120869292a1a980218091a882a5a28582318031))).map Grid.toRows)
private def box17503_3_gram315_run0 : Option (Grid 11) := box17503_3_gram315_run0Rows.map Grid.ofRows
private theorem box17503_3_gram315_run0_eq : (box17503_3_gram313_right.bind (run row17503Orientation.signs 8 0x2176619491a2728164806120869292a1a980218091a882a5a28582318031)) = box17503_3_gram315_run0 := by decide +kernel

private def box17503_3_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram315_run0.bind (run row17503Orientation.signs 7 0x2176619491a27281648061208692))).map Grid.toRows)
private def box17503_3_gram315_run8 : Option (Grid 11) := box17503_3_gram315_run8Rows.map Grid.ofRows
private theorem box17503_3_gram315_run8_eq : (box17503_3_gram315_run0.bind (run row17503Orientation.signs 7 0x2176619491a27281648061208692)) = box17503_3_gram315_run8 := by decide +kernel

private theorem box17503_3_gram315_run : box17503_3_gram313_right.bind (run row17503Orientation.signs 15 0x2176619491a2728164806120869292a1a980218091a882a5a28582318031) = box17503_3_gram315_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x2176619491a2728164806120869292a1a980218091a882a5a28582318031 box17503_3_gram315_run0_eq (box17503_3_gram315_run8_eq)

def box17503_3_gram315 : Tree 11 := .close 15 0x2176619491a2728164806120869292a1a980218091a882a5a28582318031
private theorem box17503_3_gram315_checked : box17503_3_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram313_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram315_run (by decide +kernel)

def box17503_3_gram313 : Tree 11 := .split 6 0x84a0a0419041408191a884a1 1 8 (71469227468993) box17503_3_gram314 box17503_3_gram315
private theorem box17503_3_gram313_checked : box17503_3_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram312_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram313_run box17503_3_gram313_left_eq box17503_3_gram313_right_eq box17503_3_gram314_checked box17503_3_gram315_checked

private theorem box17503_3_gram316_run : box17503_3_gram312_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram312_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram312_right

private def box17503_3_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram312_right 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram316_left : Option (Grid 11) := box17503_3_gram316_leftRows.map Grid.ofRows
private theorem box17503_3_gram316_left_eq : splitChild? row17503Orientation.signs box17503_3_gram312_right 0 0 1 8 (71469227468993) false = box17503_3_gram316_left := by decide +kernel

private def box17503_3_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram312_right 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram316_right : Option (Grid 11) := box17503_3_gram316_rightRows.map Grid.ofRows
private theorem box17503_3_gram316_right_eq : splitChild? row17503Orientation.signs box17503_3_gram312_right 0 0 1 8 (71469227468993) true = box17503_3_gram316_right := by decide +kernel

private def box17503_3_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram316_left.bind (run row17503Orientation.signs 8 0x82618621218086408240612042966194918460529281408184a02180642050a8a0814081a041428084a140818031))).map Grid.toRows)
private def box17503_3_gram317_run0 : Option (Grid 11) := box17503_3_gram317_run0Rows.map Grid.ofRows
private theorem box17503_3_gram317_run0_eq : (box17503_3_gram316_left.bind (run row17503Orientation.signs 8 0x82618621218086408240612042966194918460529281408184a02180642050a8a0814081a041428084a140818031)) = box17503_3_gram317_run0 := by decide +kernel

private def box17503_3_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram317_run0.bind (run row17503Orientation.signs 8 0x82618621218086408240612042966194918460529281408184a021806420))).map Grid.toRows)
private def box17503_3_gram317_run8 : Option (Grid 11) := box17503_3_gram317_run8Rows.map Grid.ofRows
private theorem box17503_3_gram317_run8_eq : (box17503_3_gram317_run0.bind (run row17503Orientation.signs 8 0x82618621218086408240612042966194918460529281408184a021806420)) = box17503_3_gram317_run8 := by decide +kernel

private def box17503_3_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram317_run8.bind (run row17503Orientation.signs 7 0x8261862121808640824061204296))).map Grid.toRows)
private def box17503_3_gram317_run16 : Option (Grid 11) := box17503_3_gram317_run16Rows.map Grid.ofRows
private theorem box17503_3_gram317_run16_eq : (box17503_3_gram317_run8.bind (run row17503Orientation.signs 7 0x8261862121808640824061204296)) = box17503_3_gram317_run16 := by decide +kernel

private theorem box17503_3_gram317_run : box17503_3_gram316_left.bind (run row17503Orientation.signs 23 0x82618621218086408240612042966194918460529281408184a02180642050a8a0814081a041428084a140818031) = box17503_3_gram317_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x82618621218086408240612042966194918460529281408184a02180642050a8a0814081a041428084a140818031 box17503_3_gram317_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x82618621218086408240612042966194918460529281408184a021806420 box17503_3_gram317_run8_eq (box17503_3_gram317_run16_eq))

def box17503_3_gram317 : Tree 11 := .close 23 0x82618621218086408240612042966194918460529281408184a02180642050a8a0814081a041428084a140818031
private theorem box17503_3_gram317_checked : box17503_3_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram316_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram317_run (by decide +kernel)

private def box17503_3_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram316_right.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280218082a5a28584a1a981408182318031))).map Grid.toRows)
private def box17503_3_gram318_run0 : Option (Grid 11) := box17503_3_gram318_run0Rows.map Grid.ofRows
private theorem box17503_3_gram318_run0_eq : (box17503_3_gram316_right.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280218082a5a28584a1a981408182318031)) = box17503_3_gram318_run0 := by decide +kernel

private def box17503_3_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram318_run0.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280))).map Grid.toRows)
private def box17503_3_gram318_run8 : Option (Grid 11) := box17503_3_gram318_run8Rows.map Grid.ofRows
private theorem box17503_3_gram318_run8_eq : (box17503_3_gram318_run0.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280)) = box17503_3_gram318_run8 := by decide +kernel

private def box17503_3_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram318_run8.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a9802180642061203210))).map Grid.toRows)
private def box17503_3_gram318_run16 : Option (Grid 11) := box17503_3_gram318_run16Rows.map Grid.ofRows
private theorem box17503_3_gram318_run16_eq : (box17503_3_gram318_run8.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a9802180642061203210)) = box17503_3_gram318_run16 := by decide +kernel

private def box17503_3_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram318_run16.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a2856194))).map Grid.toRows)
private def box17503_3_gram318_run24 : Option (Grid 11) := box17503_3_gram318_run24Rows.map Grid.ofRows
private theorem box17503_3_gram318_run24_eq : (box17503_3_gram318_run16.bind (run row17503Orientation.signs 8 0x817387a271a2a85272a1a271827172612180729682a5a2856194)) = box17503_3_gram318_run24 := by decide +kernel

private def box17503_3_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram318_run24.bind (run row17503Orientation.signs 5 0x817387a271a2a85272a1))).map Grid.toRows)
private def box17503_3_gram318_run32 : Option (Grid 11) := box17503_3_gram318_run32Rows.map Grid.ofRows
private theorem box17503_3_gram318_run32_eq : (box17503_3_gram318_run24.bind (run row17503Orientation.signs 5 0x817387a271a2a85272a1)) = box17503_3_gram318_run32 := by decide +kernel

private theorem box17503_3_gram318_run : box17503_3_gram316_right.bind (run row17503Orientation.signs 37 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280218082a5a28584a1a981408182318031) = box17503_3_gram318_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280218082a5a28584a1a981408182318031 box17503_3_gram318_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280 box17503_3_gram318_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a9802180642061203210 box17503_3_gram318_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x817387a271a2a85272a1a271827172612180729682a5a2856194 box17503_3_gram318_run24_eq (box17503_3_gram318_run32_eq))))

def box17503_3_gram318 : Tree 11 := .close 37 0x817387a271a2a85272a1a271827172612180729682a5a285619491a292818231a980218064206120321082a5a28590a4a0824081a04182314280218082a5a28584a1a981408182318031
private theorem box17503_3_gram318_checked : box17503_3_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram316_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram318_run (by decide +kernel)

def box17503_3_gram316 : Tree 11 := .split 0 0x0 1 8 (71469227468993) box17503_3_gram317 box17503_3_gram318
private theorem box17503_3_gram316_checked : box17503_3_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram312_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram316_run box17503_3_gram316_left_eq box17503_3_gram316_right_eq box17503_3_gram317_checked box17503_3_gram318_checked

def box17503_3_gram312 : Tree 11 := .split 5 0x42a14210408191a484a1 8 10 (-170209619367750) box17503_3_gram313 box17503_3_gram316
private theorem box17503_3_gram312_checked : box17503_3_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram304_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram312_run box17503_3_gram312_left_eq box17503_3_gram312_right_eq box17503_3_gram313_checked box17503_3_gram316_checked

def box17503_3_gram304 : Tree 11 := .split 3 0x321021808031 1 10 (118754469714581) box17503_3_gram305 box17503_3_gram312
private theorem box17503_3_gram304_checked : box17503_3_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram296_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram304_run box17503_3_gram304_left_eq box17503_3_gram304_right_eq box17503_3_gram305_checked box17503_3_gram312_checked

def box17503_3_gram296 : Tree 11 := .split 8 0x82a5a28582a5a28582a5a28582a5a285 1 8 (46575634123925) box17503_3_gram297 box17503_3_gram304
private theorem box17503_3_gram296_checked : box17503_3_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram295_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram296_run box17503_3_gram296_left_eq box17503_3_gram296_right_eq box17503_3_gram297_checked box17503_3_gram304_checked

private theorem box17503_3_gram319_run : box17503_3_gram295_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram295_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram295_right

private def box17503_3_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram295_right 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram319_left : Option (Grid 11) := box17503_3_gram319_leftRows.map Grid.ofRows
private theorem box17503_3_gram319_left_eq : splitChild? row17503Orientation.signs box17503_3_gram295_right 0 0 1 8 (46575634123925) false = box17503_3_gram319_left := by decide +kernel

private def box17503_3_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram295_right 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram319_right : Option (Grid 11) := box17503_3_gram319_rightRows.map Grid.ofRows
private theorem box17503_3_gram319_right_eq : splitChild? row17503Orientation.signs box17503_3_gram295_right 0 0 1 8 (46575634123925) true = box17503_3_gram319_right := by decide +kernel

private def box17503_3_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram319_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731))).map Grid.toRows)
private def box17503_3_gram320_run0 : Option (Grid 11) := box17503_3_gram320_run0Rows.map Grid.ofRows
private theorem box17503_3_gram320_run0_eq : (box17503_3_gram319_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731)) = box17503_3_gram320_run0 := by decide +kernel

private theorem box17503_3_gram320_run : box17503_3_gram319_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731) = box17503_3_gram320_run0 :=
  box17503_3_gram320_run0_eq

private def box17503_3_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram320_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram320_left : Option (Grid 11) := box17503_3_gram320_leftRows.map Grid.ofRows
private theorem box17503_3_gram320_left_eq : splitChild? row17503Orientation.signs box17503_3_gram320_run0 0 0 1 10 (118754469714581) false = box17503_3_gram320_left := by decide +kernel

private def box17503_3_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram320_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram320_right : Option (Grid 11) := box17503_3_gram320_rightRows.map Grid.ofRows
private theorem box17503_3_gram320_right_eq : splitChild? row17503Orientation.signs box17503_3_gram320_run0 0 0 1 10 (118754469714581) true = box17503_3_gram320_right := by decide +kernel

private def box17503_3_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram320_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_3_gram321_run0 : Option (Grid 11) := box17503_3_gram321_run0Rows.map Grid.ofRows
private theorem box17503_3_gram321_run0_eq : (box17503_3_gram320_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_3_gram321_run0 := by decide +kernel

private theorem box17503_3_gram321_run : box17503_3_gram320_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_3_gram321_run0 :=
  box17503_3_gram321_run0_eq

def box17503_3_gram321 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_3_gram321_checked : box17503_3_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram320_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram321_run (by decide +kernel)

private def box17503_3_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram320_right.bind (run row17503Orientation.signs 8 0x82919281923182a032a0218093849184804184a0a250a310431050a850a240a1a081a071a041))).map Grid.toRows)
private def box17503_3_gram322_run0 : Option (Grid 11) := box17503_3_gram322_run0Rows.map Grid.ofRows
private theorem box17503_3_gram322_run0_eq : (box17503_3_gram320_right.bind (run row17503Orientation.signs 8 0x82919281923182a032a0218093849184804184a0a250a310431050a850a240a1a081a071a041)) = box17503_3_gram322_run0 := by decide +kernel

private def box17503_3_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram322_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a0218093849184804184a0a250))).map Grid.toRows)
private def box17503_3_gram322_run8 : Option (Grid 11) := box17503_3_gram322_run8Rows.map Grid.ofRows
private theorem box17503_3_gram322_run8_eq : (box17503_3_gram322_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a0218093849184804184a0a250)) = box17503_3_gram322_run8 := by decide +kernel

private def box17503_3_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram322_run8.bind (run row17503Orientation.signs 3 0x829192819231))).map Grid.toRows)
private def box17503_3_gram322_run16 : Option (Grid 11) := box17503_3_gram322_run16Rows.map Grid.ofRows
private theorem box17503_3_gram322_run16_eq : (box17503_3_gram322_run8.bind (run row17503Orientation.signs 3 0x829192819231)) = box17503_3_gram322_run16 := by decide +kernel

private theorem box17503_3_gram322_run : box17503_3_gram320_right.bind (run row17503Orientation.signs 19 0x82919281923182a032a0218093849184804184a0a250a310431050a850a240a1a081a071a041) = box17503_3_gram322_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82919281923182a032a0218093849184804184a0a250a310431050a850a240a1a081a071a041 box17503_3_gram322_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82919281923182a032a0218093849184804184a0a250 box17503_3_gram322_run8_eq (box17503_3_gram322_run16_eq))

def box17503_3_gram322 : Tree 11 := .close 19 0x82919281923182a032a0218093849184804184a0a250a310431050a850a240a1a081a071a041
private theorem box17503_3_gram322_checked : box17503_3_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram320_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram322_run (by decide +kernel)

def box17503_3_gram320 : Tree 11 := .split 4 0x82a57081a8718731 1 10 (118754469714581) box17503_3_gram321 box17503_3_gram322
private theorem box17503_3_gram320_checked : box17503_3_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram319_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram320_run box17503_3_gram320_left_eq box17503_3_gram320_right_eq box17503_3_gram321_checked box17503_3_gram322_checked

private def box17503_3_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram319_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram323_run0 : Option (Grid 11) := box17503_3_gram323_run0Rows.map Grid.ofRows
private theorem box17503_3_gram323_run0_eq : (box17503_3_gram319_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram323_run0 := by decide +kernel

private theorem box17503_3_gram323_run : box17503_3_gram319_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram323_run0 :=
  box17503_3_gram323_run0_eq

private def box17503_3_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram323_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram323_left : Option (Grid 11) := box17503_3_gram323_leftRows.map Grid.ofRows
private theorem box17503_3_gram323_left_eq : splitChild? row17503Orientation.signs box17503_3_gram323_run0 0 0 1 10 (118754469714581) false = box17503_3_gram323_left := by decide +kernel

private def box17503_3_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram323_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram323_right : Option (Grid 11) := box17503_3_gram323_rightRows.map Grid.ofRows
private theorem box17503_3_gram323_right_eq : splitChild? row17503Orientation.signs box17503_3_gram323_run0 0 0 1 10 (118754469714581) true = box17503_3_gram323_right := by decide +kernel

private theorem box17503_3_gram324_run : box17503_3_gram323_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram323_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram323_left

private def box17503_3_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram323_left 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram324_left : Option (Grid 11) := box17503_3_gram324_leftRows.map Grid.ofRows
private theorem box17503_3_gram324_left_eq : splitChild? row17503Orientation.signs box17503_3_gram323_left 0 0 8 10 (-118754469714583) false = box17503_3_gram324_left := by decide +kernel

private def box17503_3_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram323_left 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram324_right : Option (Grid 11) := box17503_3_gram324_rightRows.map Grid.ofRows
private theorem box17503_3_gram324_right_eq : splitChild? row17503Orientation.signs box17503_3_gram323_left 0 0 8 10 (-118754469714583) true = box17503_3_gram324_right := by decide +kernel

private def box17503_3_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram324_left.bind (run row17503Orientation.signs 8 0x918484a0408184a0a081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_3_gram325_run0 : Option (Grid 11) := box17503_3_gram325_run0Rows.map Grid.ofRows
private theorem box17503_3_gram325_run0_eq : (box17503_3_gram324_left.bind (run row17503Orientation.signs 8 0x918484a0408184a0a081a041408182a5a28584a1)) = box17503_3_gram325_run0 := by decide +kernel

private def box17503_3_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram325_run0.bind (run row17503Orientation.signs 2 0x918484a0))).map Grid.toRows)
private def box17503_3_gram325_run8 : Option (Grid 11) := box17503_3_gram325_run8Rows.map Grid.ofRows
private theorem box17503_3_gram325_run8_eq : (box17503_3_gram325_run0.bind (run row17503Orientation.signs 2 0x918484a0)) = box17503_3_gram325_run8 := by decide +kernel

private theorem box17503_3_gram325_run : box17503_3_gram324_left.bind (run row17503Orientation.signs 10 0x918484a0408184a0a081a041408182a5a28584a1) = box17503_3_gram325_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918484a0408184a0a081a041408182a5a28584a1 box17503_3_gram325_run0_eq (box17503_3_gram325_run8_eq)

private def box17503_3_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram325_run8 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram325_left : Option (Grid 11) := box17503_3_gram325_leftRows.map Grid.ofRows
private theorem box17503_3_gram325_left_eq : splitChild? row17503Orientation.signs box17503_3_gram325_run8 0 0 1 8 (71469227468993) false = box17503_3_gram325_left := by decide +kernel

private def box17503_3_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram325_run8 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram325_right : Option (Grid 11) := box17503_3_gram325_rightRows.map Grid.ofRows
private theorem box17503_3_gram325_right_eq : splitChild? row17503Orientation.signs box17503_3_gram325_run8 0 0 1 8 (71469227468993) true = box17503_3_gram325_right := by decide +kernel

private def box17503_3_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram325_left.bind (run row17503Orientation.signs 6 0x812021a8a28582a180312180))).map Grid.toRows)
private def box17503_3_gram326_run0 : Option (Grid 11) := box17503_3_gram326_run0Rows.map Grid.ofRows
private theorem box17503_3_gram326_run0_eq : (box17503_3_gram325_left.bind (run row17503Orientation.signs 6 0x812021a8a28582a180312180)) = box17503_3_gram326_run0 := by decide +kernel

private theorem box17503_3_gram326_run : box17503_3_gram325_left.bind (run row17503Orientation.signs 6 0x812021a8a28582a180312180) = box17503_3_gram326_run0 :=
  box17503_3_gram326_run0_eq

def box17503_3_gram326 : Tree 11 := .close 6 0x812021a8a28582a180312180
private theorem box17503_3_gram326_checked : box17503_3_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram326_run (by decide +kernel)

private def box17503_3_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram325_right.bind (run row17503Orientation.signs 8 0xa9212180a940824042982198a285905282a1928192418231958042804210321091849084408184a0218050a8408190418031))).map Grid.toRows)
private def box17503_3_gram327_run0 : Option (Grid 11) := box17503_3_gram327_run0Rows.map Grid.ofRows
private theorem box17503_3_gram327_run0_eq : (box17503_3_gram325_right.bind (run row17503Orientation.signs 8 0xa9212180a940824042982198a285905282a1928192418231958042804210321091849084408184a0218050a8408190418031)) = box17503_3_gram327_run0 := by decide +kernel

private def box17503_3_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram327_run0.bind (run row17503Orientation.signs 8 0xa9212180a940824042982198a285905282a192819241823195804280421032109184))).map Grid.toRows)
private def box17503_3_gram327_run8 : Option (Grid 11) := box17503_3_gram327_run8Rows.map Grid.ofRows
private theorem box17503_3_gram327_run8_eq : (box17503_3_gram327_run0.bind (run row17503Orientation.signs 8 0xa9212180a940824042982198a285905282a192819241823195804280421032109184)) = box17503_3_gram327_run8 := by decide +kernel

private def box17503_3_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram327_run8.bind (run row17503Orientation.signs 8 0xa9212180a940824042982198a285905282a1))).map Grid.toRows)
private def box17503_3_gram327_run16 : Option (Grid 11) := box17503_3_gram327_run16Rows.map Grid.ofRows
private theorem box17503_3_gram327_run16_eq : (box17503_3_gram327_run8.bind (run row17503Orientation.signs 8 0xa9212180a940824042982198a285905282a1)) = box17503_3_gram327_run16 := by decide +kernel

private def box17503_3_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram327_run16.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_3_gram327_run24 : Option (Grid 11) := box17503_3_gram327_run24Rows.map Grid.ofRows
private theorem box17503_3_gram327_run24_eq : (box17503_3_gram327_run16.bind (run row17503Orientation.signs 1 0xa921)) = box17503_3_gram327_run24 := by decide +kernel

private theorem box17503_3_gram327_run : box17503_3_gram325_right.bind (run row17503Orientation.signs 25 0xa9212180a940824042982198a285905282a1928192418231958042804210321091849084408184a0218050a8408190418031) = box17503_3_gram327_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa9212180a940824042982198a285905282a1928192418231958042804210321091849084408184a0218050a8408190418031 box17503_3_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa9212180a940824042982198a285905282a192819241823195804280421032109184 box17503_3_gram327_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa9212180a940824042982198a285905282a1 box17503_3_gram327_run16_eq (box17503_3_gram327_run24_eq)))

def box17503_3_gram327 : Tree 11 := .close 25 0xa9212180a940824042982198a285905282a1928192418231958042804210321091849084408184a0218050a8408190418031
private theorem box17503_3_gram327_checked : box17503_3_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram325_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram327_run (by decide +kernel)

def box17503_3_gram325 : Tree 11 := .split 10 0x918484a0408184a0a081a041408182a5a28584a1 1 8 (71469227468993) box17503_3_gram326 box17503_3_gram327
private theorem box17503_3_gram325_checked : box17503_3_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram324_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram325_run box17503_3_gram325_left_eq box17503_3_gram325_right_eq box17503_3_gram326_checked box17503_3_gram327_checked

private theorem box17503_3_gram328_run : box17503_3_gram324_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram324_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram324_right

private def box17503_3_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram324_right 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram328_left : Option (Grid 11) := box17503_3_gram328_leftRows.map Grid.ofRows
private theorem box17503_3_gram328_left_eq : splitChild? row17503Orientation.signs box17503_3_gram324_right 0 0 1 8 (71469227468993) false = box17503_3_gram328_left := by decide +kernel

private def box17503_3_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram324_right 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram328_right : Option (Grid 11) := box17503_3_gram328_rightRows.map Grid.ofRows
private theorem box17503_3_gram328_right_eq : splitChild? row17503Orientation.signs box17503_3_gram324_right 0 0 1 8 (71469227468993) true = box17503_3_gram328_right := by decide +kernel

private def box17503_3_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram328_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram329_run0 : Option (Grid 11) := box17503_3_gram329_run0Rows.map Grid.ofRows
private theorem box17503_3_gram329_run0_eq : (box17503_3_gram328_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram329_run0 := by decide +kernel

private theorem box17503_3_gram329_run : box17503_3_gram328_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram329_run0 :=
  box17503_3_gram329_run0_eq

def box17503_3_gram329 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram329_checked : box17503_3_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram328_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram329_run (by decide +kernel)

private def box17503_3_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram328_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_3_gram330_run0 : Option (Grid 11) := box17503_3_gram330_run0Rows.map Grid.ofRows
private theorem box17503_3_gram330_run0_eq : (box17503_3_gram328_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_3_gram330_run0 := by decide +kernel

private theorem box17503_3_gram330_run : box17503_3_gram328_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_3_gram330_run0 :=
  box17503_3_gram330_run0_eq

def box17503_3_gram330 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_3_gram330_checked : box17503_3_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram328_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram330_run (by decide +kernel)

def box17503_3_gram328 : Tree 11 := .split 0 0x0 1 8 (71469227468993) box17503_3_gram329 box17503_3_gram330
private theorem box17503_3_gram328_checked : box17503_3_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram324_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram328_run box17503_3_gram328_left_eq box17503_3_gram328_right_eq box17503_3_gram329_checked box17503_3_gram330_checked

def box17503_3_gram324 : Tree 11 := .split 0 0x0 8 10 (-118754469714583) box17503_3_gram325 box17503_3_gram328
private theorem box17503_3_gram324_checked : box17503_3_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram323_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram324_run box17503_3_gram324_left_eq box17503_3_gram324_right_eq box17503_3_gram325_checked box17503_3_gram328_checked

private theorem box17503_3_gram331_run : box17503_3_gram323_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram323_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram323_right

private def box17503_3_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram323_right 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram331_left : Option (Grid 11) := box17503_3_gram331_leftRows.map Grid.ofRows
private theorem box17503_3_gram331_left_eq : splitChild? row17503Orientation.signs box17503_3_gram323_right 0 0 8 10 (-118754469714583) false = box17503_3_gram331_left := by decide +kernel

private def box17503_3_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram323_right 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram331_right : Option (Grid 11) := box17503_3_gram331_rightRows.map Grid.ofRows
private theorem box17503_3_gram331_right_eq : splitChild? row17503Orientation.signs box17503_3_gram323_right 0 0 8 10 (-118754469714583) true = box17503_3_gram331_right := by decide +kernel

private def box17503_3_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram331_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1))).map Grid.toRows)
private def box17503_3_gram332_run0 : Option (Grid 11) := box17503_3_gram332_run0Rows.map Grid.ofRows
private theorem box17503_3_gram332_run0_eq : (box17503_3_gram331_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1)) = box17503_3_gram332_run0 := by decide +kernel

private theorem box17503_3_gram332_run : box17503_3_gram331_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1) = box17503_3_gram332_run0 :=
  box17503_3_gram332_run0_eq

private def box17503_3_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram332_run0 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram332_left : Option (Grid 11) := box17503_3_gram332_leftRows.map Grid.ofRows
private theorem box17503_3_gram332_left_eq : splitChild? row17503Orientation.signs box17503_3_gram332_run0 0 0 1 8 (71469227468993) false = box17503_3_gram332_left := by decide +kernel

private def box17503_3_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram332_run0 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram332_right : Option (Grid 11) := box17503_3_gram332_rightRows.map Grid.ofRows
private theorem box17503_3_gram332_right_eq : splitChild? row17503Orientation.signs box17503_3_gram332_run0 0 0 1 8 (71469227468993) true = box17503_3_gram332_right := by decide +kernel

private def box17503_3_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram332_left.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a9802180421070a850a89781a0814081873180312180))).map Grid.toRows)
private def box17503_3_gram333_run0 : Option (Grid 11) := box17503_3_gram333_run0Rows.map Grid.ofRows
private theorem box17503_3_gram333_run0_eq : (box17503_3_gram332_left.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a9802180421070a850a89781a0814081873180312180)) = box17503_3_gram333_run0 := by decide +kernel

private def box17503_3_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram333_run0.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a98021804210))).map Grid.toRows)
private def box17503_3_gram333_run8 : Option (Grid 11) := box17503_3_gram333_run8Rows.map Grid.ofRows
private theorem box17503_3_gram333_run8_eq : (box17503_3_gram333_run0.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a98021804210)) = box17503_3_gram333_run8 := by decide +kernel

private def box17503_3_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram333_run8.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a89076a28591848254))).map Grid.toRows)
private def box17503_3_gram333_run16 : Option (Grid 11) := box17503_3_gram333_run16Rows.map Grid.ofRows
private theorem box17503_3_gram333_run16_eq : (box17503_3_gram333_run8.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a89076a28591848254)) = box17503_3_gram333_run16 := by decide +kernel

private def box17503_3_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram333_run16.bind (run row17503Orientation.signs 2 0xa921a280))).map Grid.toRows)
private def box17503_3_gram333_run24 : Option (Grid 11) := box17503_3_gram333_run24Rows.map Grid.ofRows
private theorem box17503_3_gram333_run24_eq : (box17503_3_gram333_run16.bind (run row17503Orientation.signs 2 0xa921a280)) = box17503_3_gram333_run24 := by decide +kernel

private theorem box17503_3_gram333_run : box17503_3_gram332_left.bind (run row17503Orientation.signs 26 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a9802180421070a850a89781a0814081873180312180) = box17503_3_gram333_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a9802180421070a850a89781a0814081873180312180 box17503_3_gram333_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a98021804210 box17503_3_gram333_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa921a2802180a940821021a89076a28591848254 box17503_3_gram333_run16_eq (box17503_3_gram333_run24_eq)))

def box17503_3_gram333 : Tree 11 := .close 26 0xa921a2802180a940821021a89076a28591848254605242814081904184a0a9802180421070a850a89781a0814081873180312180
private theorem box17503_3_gram333_checked : box17503_3_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram332_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram333_run (by decide +kernel)

private def box17503_3_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram332_right.bind (run row17503Orientation.signs 8 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8a0814081a0419041218084a140818031))).map Grid.toRows)
private def box17503_3_gram334_run0 : Option (Grid 11) := box17503_3_gram334_run0Rows.map Grid.ofRows
private theorem box17503_3_gram334_run0_eq : (box17503_3_gram332_right.bind (run row17503Orientation.signs 8 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8a0814081a0419041218084a140818031)) = box17503_3_gram334_run0 := by decide +kernel

private def box17503_3_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram334_run0.bind (run row17503Orientation.signs 8 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8))).map Grid.toRows)
private def box17503_3_gram334_run8 : Option (Grid 11) := box17503_3_gram334_run8Rows.map Grid.ofRows
private theorem box17503_3_gram334_run8_eq : (box17503_3_gram334_run0.bind (run row17503Orientation.signs 8 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8)) = box17503_3_gram334_run8 := by decide +kernel

private def box17503_3_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram334_run8.bind (run row17503Orientation.signs 8 0x4296928182a06480428021806420a28592a46052))).map Grid.toRows)
private def box17503_3_gram334_run16 : Option (Grid 11) := box17503_3_gram334_run16Rows.map Grid.ofRows
private theorem box17503_3_gram334_run16_eq : (box17503_3_gram334_run8.bind (run row17503Orientation.signs 8 0x4296928182a06480428021806420a28592a46052)) = box17503_3_gram334_run16 := by decide +kernel

private def box17503_3_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram334_run16.bind (run row17503Orientation.signs 2 0x42969281))).map Grid.toRows)
private def box17503_3_gram334_run24 : Option (Grid 11) := box17503_3_gram334_run24Rows.map Grid.ofRows
private theorem box17503_3_gram334_run24_eq : (box17503_3_gram334_run16.bind (run row17503Orientation.signs 2 0x42969281)) = box17503_3_gram334_run24 := by decide +kernel

private theorem box17503_3_gram334_run : box17503_3_gram332_right.bind (run row17503Orientation.signs 26 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8a0814081a0419041218084a140818031) = box17503_3_gram334_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8a0814081a0419041218084a140818031 box17503_3_gram334_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8 box17503_3_gram334_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4296928182a06480428021806420a28592a46052 box17503_3_gram334_run16_eq (box17503_3_gram334_run24_eq)))

def box17503_3_gram334 : Tree 11 := .close 26 0x4296928182a06480428021806420a28592a4605242814081823184a0a9804210321050a8a0814081a0419041218084a140818031
private theorem box17503_3_gram334_checked : box17503_3_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram332_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram334_run (by decide +kernel)

def box17503_3_gram332 : Tree 11 := .split 4 0xa041408182a584a1 1 8 (71469227468993) box17503_3_gram333 box17503_3_gram334
private theorem box17503_3_gram332_checked : box17503_3_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram331_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram332_run box17503_3_gram332_left_eq box17503_3_gram332_right_eq box17503_3_gram333_checked box17503_3_gram334_checked

private def box17503_3_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram331_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram335_run0 : Option (Grid 11) := box17503_3_gram335_run0Rows.map Grid.ofRows
private theorem box17503_3_gram335_run0_eq : (box17503_3_gram331_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram335_run0 := by decide +kernel

private theorem box17503_3_gram335_run : box17503_3_gram331_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram335_run0 :=
  box17503_3_gram335_run0_eq

private def box17503_3_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram335_run0 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram335_left : Option (Grid 11) := box17503_3_gram335_leftRows.map Grid.ofRows
private theorem box17503_3_gram335_left_eq : splitChild? row17503Orientation.signs box17503_3_gram335_run0 0 0 1 8 (71469227468993) false = box17503_3_gram335_left := by decide +kernel

private def box17503_3_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram335_run0 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram335_right : Option (Grid 11) := box17503_3_gram335_rightRows.map Grid.ofRows
private theorem box17503_3_gram335_right_eq : splitChild? row17503Orientation.signs box17503_3_gram335_run0 0 0 1 8 (71469227468993) true = box17503_3_gram335_right := by decide +kernel

private def box17503_3_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram335_left.bind (run row17503Orientation.signs 8 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0a980a25050a850a240a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram336_run0 : Option (Grid 11) := box17503_3_gram336_run0Rows.map Grid.ofRows
private theorem box17503_3_gram336_run0_eq : (box17503_3_gram335_left.bind (run row17503Orientation.signs 8 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0a980a25050a850a240a1a381a0818031)) = box17503_3_gram336_run0 := by decide +kernel

private def box17503_3_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram336_run0.bind (run row17503Orientation.signs 8 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0))).map Grid.toRows)
private def box17503_3_gram336_run8 : Option (Grid 11) := box17503_3_gram336_run8Rows.map Grid.ofRows
private theorem box17503_3_gram336_run8_eq : (box17503_3_gram336_run0.bind (run row17503Orientation.signs 8 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0)) = box17503_3_gram336_run8 := by decide +kernel

private def box17503_3_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram336_run8.bind (run row17503Orientation.signs 8 0x928192a082a092802180a9402130a285))).map Grid.toRows)
private def box17503_3_gram336_run16 : Option (Grid 11) := box17503_3_gram336_run16Rows.map Grid.ofRows
private theorem box17503_3_gram336_run16_eq : (box17503_3_gram336_run8.bind (run row17503Orientation.signs 8 0x928192a082a092802180a9402130a285)) = box17503_3_gram336_run16 := by decide +kernel

private theorem box17503_3_gram336_run : box17503_3_gram335_left.bind (run row17503Orientation.signs 24 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0a980a25050a850a240a1a381a0818031) = box17503_3_gram336_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0a980a25050a850a240a1a381a0818031 box17503_3_gram336_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0 box17503_3_gram336_run8_eq (box17503_3_gram336_run16_eq))

def box17503_3_gram336 : Tree 11 := .close 24 0x928192a082a092802180a9402130a2859184908490524081904184a082a032a0a980a25050a850a240a1a381a0818031
private theorem box17503_3_gram336_checked : box17503_3_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram335_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram336_run (by decide +kernel)

private def box17503_3_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram335_right.bind (run row17503Orientation.signs 8 0x4081904184a051a050a8a08140818031))).map Grid.toRows)
private def box17503_3_gram337_run0 : Option (Grid 11) := box17503_3_gram337_run0Rows.map Grid.ofRows
private theorem box17503_3_gram337_run0_eq : (box17503_3_gram335_right.bind (run row17503Orientation.signs 8 0x4081904184a051a050a8a08140818031)) = box17503_3_gram337_run0 := by decide +kernel

private theorem box17503_3_gram337_run : box17503_3_gram335_right.bind (run row17503Orientation.signs 8 0x4081904184a051a050a8a08140818031) = box17503_3_gram337_run0 :=
  box17503_3_gram337_run0_eq

private def box17503_3_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram337_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram337_left : Option (Grid 11) := box17503_3_gram337_leftRows.map Grid.ofRows
private theorem box17503_3_gram337_left_eq : splitChild? row17503Orientation.signs box17503_3_gram337_run0 0 0 1 10 (131618257127873) false = box17503_3_gram337_left := by decide +kernel

private def box17503_3_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram337_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram337_right : Option (Grid 11) := box17503_3_gram337_rightRows.map Grid.ofRows
private theorem box17503_3_gram337_right_eq : splitChild? row17503Orientation.signs box17503_3_gram337_run0 0 0 1 10 (131618257127873) true = box17503_3_gram337_right := by decide +kernel

private def box17503_3_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram337_left.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a850a8a087908487a1408184a070a887a350a2a381a081))).map Grid.toRows)
private def box17503_3_gram338_run0 : Option (Grid 11) := box17503_3_gram338_run0Rows.map Grid.ofRows
private theorem box17503_3_gram338_run0_eq : (box17503_3_gram337_left.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a850a8a087908487a1408184a070a887a350a2a381a081)) = box17503_3_gram338_run0 := by decide +kernel

private def box17503_3_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram338_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a850a8a0879084))).map Grid.toRows)
private def box17503_3_gram338_run8 : Option (Grid 11) := box17503_3_gram338_run8Rows.map Grid.ofRows
private theorem box17503_3_gram338_run8_eq : (box17503_3_gram338_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a850a8a0879084)) = box17503_3_gram338_run8 := by decide +kernel

private def box17503_3_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram338_run8.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_3_gram338_run16 : Option (Grid 11) := box17503_3_gram338_run16Rows.map Grid.ofRows
private theorem box17503_3_gram338_run16_eq : (box17503_3_gram338_run8.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_3_gram338_run16 := by decide +kernel

private theorem box17503_3_gram338_run : box17503_3_gram337_left.bind (run row17503Orientation.signs 19 0x927692857285978182a09580a25075a850a8a087908487a1408184a070a887a350a2a381a081) = box17503_3_gram338_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927692857285978182a09580a25075a850a8a087908487a1408184a070a887a350a2a381a081 box17503_3_gram338_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927692857285978182a09580a25075a850a8a0879084 box17503_3_gram338_run8_eq (box17503_3_gram338_run16_eq))

def box17503_3_gram338 : Tree 11 := .close 19 0x927692857285978182a09580a25075a850a8a087908487a1408184a070a887a350a2a381a081
private theorem box17503_3_gram338_checked : box17503_3_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram337_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram338_run (by decide +kernel)

private def box17503_3_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram337_right.bind (run row17503Orientation.signs 8 0x87a3a341612043106052438184a0a381a041))).map Grid.toRows)
private def box17503_3_gram339_run0 : Option (Grid 11) := box17503_3_gram339_run0Rows.map Grid.ofRows
private theorem box17503_3_gram339_run0_eq : (box17503_3_gram337_right.bind (run row17503Orientation.signs 8 0x87a3a341612043106052438184a0a381a041)) = box17503_3_gram339_run0 := by decide +kernel

private def box17503_3_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram339_run0.bind (run row17503Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box17503_3_gram339_run8 : Option (Grid 11) := box17503_3_gram339_run8Rows.map Grid.ofRows
private theorem box17503_3_gram339_run8_eq : (box17503_3_gram339_run0.bind (run row17503Orientation.signs 1 0x87a3)) = box17503_3_gram339_run8 := by decide +kernel

private theorem box17503_3_gram339_run : box17503_3_gram337_right.bind (run row17503Orientation.signs 9 0x87a3a341612043106052438184a0a381a041) = box17503_3_gram339_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a3a341612043106052438184a0a381a041 box17503_3_gram339_run0_eq (box17503_3_gram339_run8_eq)

private def box17503_3_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram339_run8 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram339_left : Option (Grid 11) := box17503_3_gram339_leftRows.map Grid.ofRows
private theorem box17503_3_gram339_left_eq : splitChild? row17503Orientation.signs box17503_3_gram339_run8 0 0 8 10 (-105890682301291) false = box17503_3_gram339_left := by decide +kernel

private def box17503_3_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram339_run8 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram339_right : Option (Grid 11) := box17503_3_gram339_rightRows.map Grid.ofRows
private theorem box17503_3_gram339_right_eq : splitChild? row17503Orientation.signs box17503_3_gram339_run8 0 0 8 10 (-105890682301291) true = box17503_3_gram339_right := by decide +kernel

private def box17503_3_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram339_left.bind (run row17503Orientation.signs 8 0xa052a291a9812180215051a850a882a59184))).map Grid.toRows)
private def box17503_3_gram340_run0 : Option (Grid 11) := box17503_3_gram340_run0Rows.map Grid.ofRows
private theorem box17503_3_gram340_run0_eq : (box17503_3_gram339_left.bind (run row17503Orientation.signs 8 0xa052a291a9812180215051a850a882a59184)) = box17503_3_gram340_run0 := by decide +kernel

private def box17503_3_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram340_run0.bind (run row17503Orientation.signs 1 0xa052))).map Grid.toRows)
private def box17503_3_gram340_run8 : Option (Grid 11) := box17503_3_gram340_run8Rows.map Grid.ofRows
private theorem box17503_3_gram340_run8_eq : (box17503_3_gram340_run0.bind (run row17503Orientation.signs 1 0xa052)) = box17503_3_gram340_run8 := by decide +kernel

private theorem box17503_3_gram340_run : box17503_3_gram339_left.bind (run row17503Orientation.signs 9 0xa052a291a9812180215051a850a882a59184) = box17503_3_gram340_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa052a291a9812180215051a850a882a59184 box17503_3_gram340_run0_eq (box17503_3_gram340_run8_eq)

def box17503_3_gram340 : Tree 11 := .close 9 0xa052a291a9812180215051a850a882a59184
private theorem box17503_3_gram340_checked : box17503_3_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram339_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram340_run (by decide +kernel)

private def box17503_3_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram339_right.bind (run row17503Orientation.signs 8 0x8094906260524081657175a851a850a861989184718387a1a08184a0))).map Grid.toRows)
private def box17503_3_gram341_run0 : Option (Grid 11) := box17503_3_gram341_run0Rows.map Grid.ofRows
private theorem box17503_3_gram341_run0_eq : (box17503_3_gram339_right.bind (run row17503Orientation.signs 8 0x8094906260524081657175a851a850a861989184718387a1a08184a0)) = box17503_3_gram341_run0 := by decide +kernel

private def box17503_3_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram341_run0.bind (run row17503Orientation.signs 6 0x8094906260524081657175a8))).map Grid.toRows)
private def box17503_3_gram341_run8 : Option (Grid 11) := box17503_3_gram341_run8Rows.map Grid.ofRows
private theorem box17503_3_gram341_run8_eq : (box17503_3_gram341_run0.bind (run row17503Orientation.signs 6 0x8094906260524081657175a8)) = box17503_3_gram341_run8 := by decide +kernel

private theorem box17503_3_gram341_run : box17503_3_gram339_right.bind (run row17503Orientation.signs 14 0x8094906260524081657175a851a850a861989184718387a1a08184a0) = box17503_3_gram341_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094906260524081657175a851a850a861989184718387a1a08184a0 box17503_3_gram341_run0_eq (box17503_3_gram341_run8_eq)

def box17503_3_gram341 : Tree 11 := .close 14 0x8094906260524081657175a851a850a861989184718387a1a08184a0
private theorem box17503_3_gram341_checked : box17503_3_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram339_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram341_run (by decide +kernel)

def box17503_3_gram339 : Tree 11 := .split 9 0x87a3a341612043106052438184a0a381a041 8 10 (-105890682301291) box17503_3_gram340 box17503_3_gram341
private theorem box17503_3_gram339_checked : box17503_3_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram339_run box17503_3_gram339_left_eq box17503_3_gram339_right_eq box17503_3_gram340_checked box17503_3_gram341_checked

def box17503_3_gram337 : Tree 11 := .split 8 0x4081904184a051a050a8a08140818031 1 10 (131618257127873) box17503_3_gram338 box17503_3_gram339
private theorem box17503_3_gram337_checked : box17503_3_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram335_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram337_run box17503_3_gram337_left_eq box17503_3_gram337_right_eq box17503_3_gram338_checked box17503_3_gram339_checked

def box17503_3_gram335 : Tree 11 := .split 1 0xa041 1 8 (71469227468993) box17503_3_gram336 box17503_3_gram337
private theorem box17503_3_gram335_checked : box17503_3_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram331_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram335_run box17503_3_gram335_left_eq box17503_3_gram335_right_eq box17503_3_gram336_checked box17503_3_gram337_checked

def box17503_3_gram331 : Tree 11 := .split 0 0x0 8 10 (-118754469714583) box17503_3_gram332 box17503_3_gram335
private theorem box17503_3_gram331_checked : box17503_3_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram323_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram331_run box17503_3_gram331_left_eq box17503_3_gram331_right_eq box17503_3_gram332_checked box17503_3_gram335_checked

def box17503_3_gram323 : Tree 11 := .split 1 0x8031 1 10 (118754469714581) box17503_3_gram324 box17503_3_gram331
private theorem box17503_3_gram323_checked : box17503_3_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram319_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram323_run box17503_3_gram323_left_eq box17503_3_gram323_right_eq box17503_3_gram324_checked box17503_3_gram331_checked

def box17503_3_gram319 : Tree 11 := .split 0 0x0 1 8 (46575634123925) box17503_3_gram320 box17503_3_gram323
private theorem box17503_3_gram319_checked : box17503_3_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram295_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram319_run box17503_3_gram319_left_eq box17503_3_gram319_right_eq box17503_3_gram320_checked box17503_3_gram323_checked

def box17503_3_gram295 : Tree 11 := .split 1 0x61a4 8 10 (-144482044541166) box17503_3_gram296 box17503_3_gram319
theorem box17503_3_gram295_checked : box17503_3_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram294_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram295_run box17503_3_gram295_left_eq box17503_3_gram295_right_eq box17503_3_gram296_checked box17503_3_gram319_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
