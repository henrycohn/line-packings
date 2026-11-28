module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram97_right.bind (run row30328Orientation.signs 5 0xba7565b775a665a771b5))).map Grid.toRows)
private def box30328_12_gram277_run0 : Option (Grid 12) := box30328_12_gram277_run0Rows.map Grid.ofRows
private theorem box30328_12_gram277_run0_eq : (box30328_12_gram97_right.bind (run row30328Orientation.signs 5 0xba7565b775a665a771b5)) = box30328_12_gram277_run0 := by decide +kernel

private theorem box30328_12_gram277_run : box30328_12_gram97_right.bind (run row30328Orientation.signs 5 0xba7565b775a665a771b5) = box30328_12_gram277_run0 :=
  box30328_12_gram277_run0_eq

private def box30328_12_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram277_run0 0 0 0 5 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram277_left : Option (Grid 12) := box30328_12_gram277_leftRows.map Grid.ofRows
private theorem box30328_12_gram277_left_eq : splitChild? row30328Orientation.signs box30328_12_gram277_run0 0 0 0 5 (159657939421676) false = box30328_12_gram277_left := by decide +kernel

private def box30328_12_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram277_run0 0 0 0 5 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram277_right : Option (Grid 12) := box30328_12_gram277_rightRows.map Grid.ofRows
private theorem box30328_12_gram277_right_eq : splitChild? row30328Orientation.signs box30328_12_gram277_run0 0 0 0 5 (159657939421676) true = box30328_12_gram277_right := by decide +kernel

private def box30328_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram277_left.bind (run row30328Orientation.signs 30 0x65b06570b0a770a6a6b5b0a5a0516570ba607560a120a076a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a062605265706052a0512150))).map Grid.toRows)
private def box30328_12_gram278_run0 : Option (Grid 12) := box30328_12_gram278_run0Rows.map Grid.ofRows
private theorem box30328_12_gram278_run0_eq : (box30328_12_gram277_left.bind (run row30328Orientation.signs 30 0x65b06570b0a770a6a6b5b0a5a0516570ba607560a120a076a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a062605265706052a0512150)) = box30328_12_gram278_run0 := by decide +kernel

private theorem box30328_12_gram278_run : box30328_12_gram277_left.bind (run row30328Orientation.signs 30 0x65b06570b0a770a6a6b5b0a5a0516570ba607560a120a076a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a062605265706052a0512150) = box30328_12_gram278_run0 :=
  box30328_12_gram278_run0_eq

def box30328_12_gram278 : Tree 12 := .close 30 0x65b06570b0a770a6a6b5b0a5a0516570ba607560a120a076a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a062605265706052a0512150
private theorem box30328_12_gram278_checked : box30328_12_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram277_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram278_run (by decide +kernel)

private def box30328_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram277_right.bind (run row30328Orientation.signs 4 0x6120a05260522150))).map Grid.toRows)
private def box30328_12_gram279_run0 : Option (Grid 12) := box30328_12_gram279_run0Rows.map Grid.ofRows
private theorem box30328_12_gram279_run0_eq : (box30328_12_gram277_right.bind (run row30328Orientation.signs 4 0x6120a05260522150)) = box30328_12_gram279_run0 := by decide +kernel

private theorem box30328_12_gram279_run : box30328_12_gram277_right.bind (run row30328Orientation.signs 4 0x6120a05260522150) = box30328_12_gram279_run0 :=
  box30328_12_gram279_run0_eq

private def box30328_12_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram279_run0 0 0 0 7 (66595385197877) false).map Grid.toRows)
private def box30328_12_gram279_left : Option (Grid 12) := box30328_12_gram279_leftRows.map Grid.ofRows
private theorem box30328_12_gram279_left_eq : splitChild? row30328Orientation.signs box30328_12_gram279_run0 0 0 0 7 (66595385197877) false = box30328_12_gram279_left := by decide +kernel

private def box30328_12_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram279_run0 0 0 0 7 (66595385197877) true).map Grid.toRows)
private def box30328_12_gram279_right : Option (Grid 12) := box30328_12_gram279_rightRows.map Grid.ofRows
private theorem box30328_12_gram279_right_eq : splitChild? row30328Orientation.signs box30328_12_gram279_run0 0 0 0 7 (66595385197877) true = box30328_12_gram279_right := by decide +kernel

private def box30328_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram279_left.bind (run row30328Orientation.signs 12 0x60526570652060526570652075a660526570605265707130))).map Grid.toRows)
private def box30328_12_gram280_run0 : Option (Grid 12) := box30328_12_gram280_run0Rows.map Grid.ofRows
private theorem box30328_12_gram280_run0_eq : (box30328_12_gram279_left.bind (run row30328Orientation.signs 12 0x60526570652060526570652075a660526570605265707130)) = box30328_12_gram280_run0 := by decide +kernel

private theorem box30328_12_gram280_run : box30328_12_gram279_left.bind (run row30328Orientation.signs 12 0x60526570652060526570652075a660526570605265707130) = box30328_12_gram280_run0 :=
  box30328_12_gram280_run0_eq

private def box30328_12_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram280_run0 0 0 5 7 (-87744783359207) false).map Grid.toRows)
private def box30328_12_gram280_left : Option (Grid 12) := box30328_12_gram280_leftRows.map Grid.ofRows
private theorem box30328_12_gram280_left_eq : splitChild? row30328Orientation.signs box30328_12_gram280_run0 0 0 5 7 (-87744783359207) false = box30328_12_gram280_left := by decide +kernel

private def box30328_12_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram280_run0 0 0 5 7 (-87744783359207) true).map Grid.toRows)
private def box30328_12_gram280_right : Option (Grid 12) := box30328_12_gram280_rightRows.map Grid.ofRows
private theorem box30328_12_gram280_right_eq : splitChild? row30328Orientation.signs box30328_12_gram280_run0 0 0 5 7 (-87744783359207) true = box30328_12_gram280_right := by decide +kernel

private def box30328_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram280_left.bind (run row30328Orientation.signs 30 0x705272a0725050766075726570656572a05172a0a165a05161707120a07672b571a5a165657061706520b2a6a6b571a5ba75a1656052657061706520))).map Grid.toRows)
private def box30328_12_gram281_run0 : Option (Grid 12) := box30328_12_gram281_run0Rows.map Grid.ofRows
private theorem box30328_12_gram281_run0_eq : (box30328_12_gram280_left.bind (run row30328Orientation.signs 30 0x705272a0725050766075726570656572a05172a0a165a05161707120a07672b571a5a165657061706520b2a6a6b571a5ba75a1656052657061706520)) = box30328_12_gram281_run0 := by decide +kernel

private theorem box30328_12_gram281_run : box30328_12_gram280_left.bind (run row30328Orientation.signs 30 0x705272a0725050766075726570656572a05172a0a165a05161707120a07672b571a5a165657061706520b2a6a6b571a5ba75a1656052657061706520) = box30328_12_gram281_run0 :=
  box30328_12_gram281_run0_eq

def box30328_12_gram281 : Tree 12 := .close 30 0x705272a0725050766075726570656572a05172a0a165a05161707120a07672b571a5a165657061706520b2a6a6b571a5ba75a1656052657061706520
private theorem box30328_12_gram281_checked : box30328_12_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram280_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram281_run (by decide +kernel)

private def box30328_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram280_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_12_gram282_run0 : Option (Grid 12) := box30328_12_gram282_run0Rows.map Grid.ofRows
private theorem box30328_12_gram282_run0_eq : (box30328_12_gram280_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_12_gram282_run0 := by decide +kernel

private theorem box30328_12_gram282_run : box30328_12_gram280_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_12_gram282_run0 :=
  box30328_12_gram282_run0_eq

def box30328_12_gram282 : Tree 12 := .close 3 0x706550626570
private theorem box30328_12_gram282_checked : box30328_12_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram280_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram282_run (by decide +kernel)

def box30328_12_gram280 : Tree 12 := .split 12 0x60526570652060526570652075a660526570605265707130 5 7 (-87744783359207) box30328_12_gram281 box30328_12_gram282
private theorem box30328_12_gram280_checked : box30328_12_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram279_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram280_run box30328_12_gram280_left_eq box30328_12_gram280_right_eq box30328_12_gram281_checked box30328_12_gram282_checked

private def box30328_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram279_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_12_gram283_run0 : Option (Grid 12) := box30328_12_gram283_run0Rows.map Grid.ofRows
private theorem box30328_12_gram283_run0_eq : (box30328_12_gram279_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_12_gram283_run0 := by decide +kernel

private theorem box30328_12_gram283_run : box30328_12_gram279_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_12_gram283_run0 :=
  box30328_12_gram283_run0_eq

private def box30328_12_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram283_run0 0 0 5 7 (-77689531302234) false).map Grid.toRows)
private def box30328_12_gram283_left : Option (Grid 12) := box30328_12_gram283_leftRows.map Grid.ofRows
private theorem box30328_12_gram283_left_eq : splitChild? row30328Orientation.signs box30328_12_gram283_run0 0 0 5 7 (-77689531302234) false = box30328_12_gram283_left := by decide +kernel

private def box30328_12_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram283_run0 0 0 5 7 (-77689531302234) true).map Grid.toRows)
private def box30328_12_gram283_right : Option (Grid 12) := box30328_12_gram283_rightRows.map Grid.ofRows
private theorem box30328_12_gram283_right_eq : splitChild? row30328Orientation.signs box30328_12_gram283_run0 0 0 5 7 (-77689531302234) true = box30328_12_gram283_right := by decide +kernel

private def box30328_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram283_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_12_gram284_run0 : Option (Grid 12) := box30328_12_gram284_run0Rows.map Grid.ofRows
private theorem box30328_12_gram284_run0_eq : (box30328_12_gram283_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a687b5a6b5ba75)) = box30328_12_gram284_run0 := by decide +kernel

private theorem box30328_12_gram284_run : box30328_12_gram283_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a687b5a6b5ba75) = box30328_12_gram284_run0 :=
  box30328_12_gram284_run0_eq

private def box30328_12_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram284_run0 0 0 0 5 (182923577977626) false).map Grid.toRows)
private def box30328_12_gram284_left : Option (Grid 12) := box30328_12_gram284_leftRows.map Grid.ofRows
private theorem box30328_12_gram284_left_eq : splitChild? row30328Orientation.signs box30328_12_gram284_run0 0 0 0 5 (182923577977626) false = box30328_12_gram284_left := by decide +kernel

private def box30328_12_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram284_run0 0 0 0 5 (182923577977626) true).map Grid.toRows)
private def box30328_12_gram284_right : Option (Grid 12) := box30328_12_gram284_rightRows.map Grid.ofRows
private theorem box30328_12_gram284_right_eq : splitChild? row30328Orientation.signs box30328_12_gram284_run0 0 0 0 5 (182923577977626) true = box30328_12_gram284_right := by decide +kernel

private def box30328_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram284_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_12_gram285_run0 : Option (Grid 12) := box30328_12_gram285_run0Rows.map Grid.ofRows
private theorem box30328_12_gram285_run0_eq : (box30328_12_gram284_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_12_gram285_run0 := by decide +kernel

private theorem box30328_12_gram285_run : box30328_12_gram284_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_12_gram285_run0 :=
  box30328_12_gram285_run0_eq

private def box30328_12_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram285_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram285_left : Option (Grid 12) := box30328_12_gram285_leftRows.map Grid.ofRows
private theorem box30328_12_gram285_left_eq : splitChild? row30328Orientation.signs box30328_12_gram285_run0 0 0 0 7 (89861023753827) false = box30328_12_gram285_left := by decide +kernel

private def box30328_12_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram285_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram285_right : Option (Grid 12) := box30328_12_gram285_rightRows.map Grid.ofRows
private theorem box30328_12_gram285_right_eq : splitChild? row30328Orientation.signs box30328_12_gram285_run0 0 0 0 7 (89861023753827) true = box30328_12_gram285_right := by decide +kernel

private def box30328_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram285_left.bind (run row30328Orientation.signs 11 0xa075a05175607650a1506520a120a076a6b560526570))).map Grid.toRows)
private def box30328_12_gram286_run0 : Option (Grid 12) := box30328_12_gram286_run0Rows.map Grid.ofRows
private theorem box30328_12_gram286_run0_eq : (box30328_12_gram285_left.bind (run row30328Orientation.signs 11 0xa075a05175607650a1506520a120a076a6b560526570)) = box30328_12_gram286_run0 := by decide +kernel

private theorem box30328_12_gram286_run : box30328_12_gram285_left.bind (run row30328Orientation.signs 11 0xa075a05175607650a1506520a120a076a6b560526570) = box30328_12_gram286_run0 :=
  box30328_12_gram286_run0_eq

def box30328_12_gram286 : Tree 12 := .close 11 0xa075a05175607650a1506520a120a076a6b560526570
private theorem box30328_12_gram286_checked : box30328_12_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram286_run (by decide +kernel)

private def box30328_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram285_right.bind (run row30328Orientation.signs 8 0x80528230327082b672a08670a0738073))).map Grid.toRows)
private def box30328_12_gram287_run0 : Option (Grid 12) := box30328_12_gram287_run0Rows.map Grid.ofRows
private theorem box30328_12_gram287_run0_eq : (box30328_12_gram285_right.bind (run row30328Orientation.signs 8 0x80528230327082b672a08670a0738073)) = box30328_12_gram287_run0 := by decide +kernel

private theorem box30328_12_gram287_run : box30328_12_gram285_right.bind (run row30328Orientation.signs 8 0x80528230327082b672a08670a0738073) = box30328_12_gram287_run0 :=
  box30328_12_gram287_run0_eq

private def box30328_12_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram287_run0 0 0 5 7 (-97849640145475) false).map Grid.toRows)
private def box30328_12_gram287_left : Option (Grid 12) := box30328_12_gram287_leftRows.map Grid.ofRows
private theorem box30328_12_gram287_left_eq : splitChild? row30328Orientation.signs box30328_12_gram287_run0 0 0 5 7 (-97849640145475) false = box30328_12_gram287_left := by decide +kernel

private def box30328_12_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram287_run0 0 0 5 7 (-97849640145475) true).map Grid.toRows)
private def box30328_12_gram287_right : Option (Grid 12) := box30328_12_gram287_rightRows.map Grid.ofRows
private theorem box30328_12_gram287_right_eq : splitChild? row30328Orientation.signs box30328_12_gram287_run0 0 0 5 7 (-97849640145475) true = box30328_12_gram287_right := by decide +kernel

private def box30328_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram287_left.bind (run row30328Orientation.signs 22 0x607363b8b37686706370873063b863728052605282a072a0a8b765b7b3a782b6b2a6a076a6b5a2b572b5ba75))).map Grid.toRows)
private def box30328_12_gram288_run0 : Option (Grid 12) := box30328_12_gram288_run0Rows.map Grid.ofRows
private theorem box30328_12_gram288_run0_eq : (box30328_12_gram287_left.bind (run row30328Orientation.signs 22 0x607363b8b37686706370873063b863728052605282a072a0a8b765b7b3a782b6b2a6a076a6b5a2b572b5ba75)) = box30328_12_gram288_run0 := by decide +kernel

private theorem box30328_12_gram288_run : box30328_12_gram287_left.bind (run row30328Orientation.signs 22 0x607363b8b37686706370873063b863728052605282a072a0a8b765b7b3a782b6b2a6a076a6b5a2b572b5ba75) = box30328_12_gram288_run0 :=
  box30328_12_gram288_run0_eq

def box30328_12_gram288 : Tree 12 := .close 22 0x607363b8b37686706370873063b863728052605282a072a0a8b765b7b3a782b6b2a6a076a6b5a2b572b5ba75
private theorem box30328_12_gram288_checked : box30328_12_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram287_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram288_run (by decide +kernel)

private def box30328_12_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram287_right.bind (run row30328Orientation.signs 11 0x8760873080b6b0a6a076a6b5ba75b065657260526570))).map Grid.toRows)
private def box30328_12_gram289_run0 : Option (Grid 12) := box30328_12_gram289_run0Rows.map Grid.ofRows
private theorem box30328_12_gram289_run0_eq : (box30328_12_gram287_right.bind (run row30328Orientation.signs 11 0x8760873080b6b0a6a076a6b5ba75b065657260526570)) = box30328_12_gram289_run0 := by decide +kernel

private theorem box30328_12_gram289_run : box30328_12_gram287_right.bind (run row30328Orientation.signs 11 0x8760873080b6b0a6a076a6b5ba75b065657260526570) = box30328_12_gram289_run0 :=
  box30328_12_gram289_run0_eq

def box30328_12_gram289 : Tree 12 := .close 11 0x8760873080b6b0a6a076a6b5ba75b065657260526570
private theorem box30328_12_gram289_checked : box30328_12_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram287_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram289_run (by decide +kernel)

def box30328_12_gram287 : Tree 12 := .split 8 0x80528230327082b672a08670a0738073 5 7 (-97849640145475) box30328_12_gram288 box30328_12_gram289
private theorem box30328_12_gram287_checked : box30328_12_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram287_run box30328_12_gram287_left_eq box30328_12_gram287_right_eq box30328_12_gram288_checked box30328_12_gram289_checked

def box30328_12_gram285 : Tree 12 := .split 3 0xb05260522150 0 7 (89861023753827) box30328_12_gram286 box30328_12_gram287
private theorem box30328_12_gram285_checked : box30328_12_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram285_run box30328_12_gram285_left_eq box30328_12_gram285_right_eq box30328_12_gram286_checked box30328_12_gram287_checked

private def box30328_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram284_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_12_gram290_run0 : Option (Grid 12) := box30328_12_gram290_run0Rows.map Grid.ofRows
private theorem box30328_12_gram290_run0_eq : (box30328_12_gram284_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_12_gram290_run0 := by decide +kernel

private theorem box30328_12_gram290_run : box30328_12_gram284_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_12_gram290_run0 :=
  box30328_12_gram290_run0_eq

private def box30328_12_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram290_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram290_left : Option (Grid 12) := box30328_12_gram290_leftRows.map Grid.ofRows
private theorem box30328_12_gram290_left_eq : splitChild? row30328Orientation.signs box30328_12_gram290_run0 0 0 0 7 (89861023753827) false = box30328_12_gram290_left := by decide +kernel

private def box30328_12_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram290_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram290_right : Option (Grid 12) := box30328_12_gram290_rightRows.map Grid.ofRows
private theorem box30328_12_gram290_right_eq : splitChild? row30328Orientation.signs box30328_12_gram290_run0 0 0 0 7 (89861023753827) true = box30328_12_gram290_right := by decide +kernel

private def box30328_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram290_left.bind (run row30328Orientation.signs 3 0x652060526520))).map Grid.toRows)
private def box30328_12_gram291_run0 : Option (Grid 12) := box30328_12_gram291_run0Rows.map Grid.ofRows
private theorem box30328_12_gram291_run0_eq : (box30328_12_gram290_left.bind (run row30328Orientation.signs 3 0x652060526520)) = box30328_12_gram291_run0 := by decide +kernel

private theorem box30328_12_gram291_run : box30328_12_gram290_left.bind (run row30328Orientation.signs 3 0x652060526520) = box30328_12_gram291_run0 :=
  box30328_12_gram291_run0_eq

private def box30328_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram291_run0 0 0 5 7 (-97849640145475) false).map Grid.toRows)
private def box30328_12_gram291_left : Option (Grid 12) := box30328_12_gram291_leftRows.map Grid.ofRows
private theorem box30328_12_gram291_left_eq : splitChild? row30328Orientation.signs box30328_12_gram291_run0 0 0 5 7 (-97849640145475) false = box30328_12_gram291_left := by decide +kernel

private def box30328_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram291_run0 0 0 5 7 (-97849640145475) true).map Grid.toRows)
private def box30328_12_gram291_right : Option (Grid 12) := box30328_12_gram291_rightRows.map Grid.ofRows
private theorem box30328_12_gram291_right_eq : splitChild? row30328Orientation.signs box30328_12_gram291_run0 0 0 5 7 (-97849640145475) true = box30328_12_gram291_right := by decide +kernel

private def box30328_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram291_left.bind (run row30328Orientation.signs 16 0xb1a58765a152605272a032706520a2b572b5605272a065b7b3a7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_12_gram292_run0 : Option (Grid 12) := box30328_12_gram292_run0Rows.map Grid.ofRows
private theorem box30328_12_gram292_run0_eq : (box30328_12_gram291_left.bind (run row30328Orientation.signs 16 0xb1a58765a152605272a032706520a2b572b5605272a065b7b3a7b2a6a6b5ba75)) = box30328_12_gram292_run0 := by decide +kernel

private theorem box30328_12_gram292_run : box30328_12_gram291_left.bind (run row30328Orientation.signs 16 0xb1a58765a152605272a032706520a2b572b5605272a065b7b3a7b2a6a6b5ba75) = box30328_12_gram292_run0 :=
  box30328_12_gram292_run0_eq

private def box30328_12_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram292_run0 0 0 0 5 (194556397255601) false).map Grid.toRows)
private def box30328_12_gram292_left : Option (Grid 12) := box30328_12_gram292_leftRows.map Grid.ofRows
private theorem box30328_12_gram292_left_eq : splitChild? row30328Orientation.signs box30328_12_gram292_run0 0 0 0 5 (194556397255601) false = box30328_12_gram292_left := by decide +kernel

private def box30328_12_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram292_run0 0 0 0 5 (194556397255601) true).map Grid.toRows)
private def box30328_12_gram292_right : Option (Grid 12) := box30328_12_gram292_rightRows.map Grid.ofRows
private theorem box30328_12_gram292_right_eq : splitChild? row30328Orientation.signs box30328_12_gram292_run0 0 0 0 5 (194556397255601) true = box30328_12_gram292_right := by decide +kernel

private def box30328_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram292_left.bind (run row30328Orientation.signs 15 0x70656572765260527251657021707150712072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_12_gram293_run0 : Option (Grid 12) := box30328_12_gram293_run0Rows.map Grid.ofRows
private theorem box30328_12_gram293_run0_eq : (box30328_12_gram292_left.bind (run row30328Orientation.signs 15 0x70656572765260527251657021707150712072b571a5a1526052b2512150)) = box30328_12_gram293_run0 := by decide +kernel

private theorem box30328_12_gram293_run : box30328_12_gram292_left.bind (run row30328Orientation.signs 15 0x70656572765260527251657021707150712072b571a5a1526052b2512150) = box30328_12_gram293_run0 :=
  box30328_12_gram293_run0_eq

def box30328_12_gram293 : Tree 12 := .close 15 0x70656572765260527251657021707150712072b571a5a1526052b2512150
private theorem box30328_12_gram293_checked : box30328_12_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram292_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram293_run (by decide +kernel)

private def box30328_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram292_right.bind (run row30328Orientation.signs 32 0x6083867380736072805282a07680637087608730763063b8a8b782b6807360728052a05182a0867087608730b310a8b782b672b58675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520))).map Grid.toRows)
private def box30328_12_gram294_run0 : Option (Grid 12) := box30328_12_gram294_run0Rows.map Grid.ofRows
private theorem box30328_12_gram294_run0_eq : (box30328_12_gram292_right.bind (run row30328Orientation.signs 32 0x6083867380736072805282a07680637087608730763063b8a8b782b6807360728052a05182a0867087608730b310a8b782b672b58675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520)) = box30328_12_gram294_run0 := by decide +kernel

private def box30328_12_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram294_run0.bind (run row30328Orientation.signs 28 0x6083867380736072805282a07680637087608730763063b8a8b782b6807360728052a05182a0867087608730b310a8b782b672b58675a175))).map Grid.toRows)
private def box30328_12_gram294_run32 : Option (Grid 12) := box30328_12_gram294_run32Rows.map Grid.ofRows
private theorem box30328_12_gram294_run32_eq : (box30328_12_gram294_run0.bind (run row30328Orientation.signs 28 0x6083867380736072805282a07680637087608730763063b8a8b782b6807360728052a05182a0867087608730b310a8b782b672b58675a175)) = box30328_12_gram294_run32 := by decide +kernel

private theorem box30328_12_gram294_run : box30328_12_gram292_right.bind (run row30328Orientation.signs 60 0x6083867380736072805282a07680637087608730763063b8a8b782b6807360728052a05182a0867087608730b310a8b782b672b58675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520) = box30328_12_gram294_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x6083867380736072805282a07680637087608730763063b8a8b782b6807360728052a05182a0867087608730b310a8b782b672b58675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520 box30328_12_gram294_run0_eq (box30328_12_gram294_run32_eq)

def box30328_12_gram294 : Tree 12 := .close 60 0x6083867380736072805282a07680637087608730763063b8a8b782b6807360728052a05182a0867087608730b310a8b782b672b58675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520
private theorem box30328_12_gram294_checked : box30328_12_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram292_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram294_run (by decide +kernel)

def box30328_12_gram292 : Tree 12 := .split 16 0xb1a58765a152605272a032706520a2b572b5605272a065b7b3a7b2a6a6b5ba75 0 5 (194556397255601) box30328_12_gram293 box30328_12_gram294
private theorem box30328_12_gram292_checked : box30328_12_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram291_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram292_run box30328_12_gram292_left_eq box30328_12_gram292_right_eq box30328_12_gram293_checked box30328_12_gram294_checked

private def box30328_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram291_right.bind (run row30328Orientation.signs 18 0x8760873080b6b0a5867580735062b052605265706520b0a7a07687b5a6b5ba7560526570))).map Grid.toRows)
private def box30328_12_gram295_run0 : Option (Grid 12) := box30328_12_gram295_run0Rows.map Grid.ofRows
private theorem box30328_12_gram295_run0_eq : (box30328_12_gram291_right.bind (run row30328Orientation.signs 18 0x8760873080b6b0a5867580735062b052605265706520b0a7a07687b5a6b5ba7560526570)) = box30328_12_gram295_run0 := by decide +kernel

private theorem box30328_12_gram295_run : box30328_12_gram291_right.bind (run row30328Orientation.signs 18 0x8760873080b6b0a5867580735062b052605265706520b0a7a07687b5a6b5ba7560526570) = box30328_12_gram295_run0 :=
  box30328_12_gram295_run0_eq

def box30328_12_gram295 : Tree 12 := .close 18 0x8760873080b6b0a5867580735062b052605265706520b0a7a07687b5a6b5ba7560526570
private theorem box30328_12_gram295_checked : box30328_12_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram295_run (by decide +kernel)

def box30328_12_gram291 : Tree 12 := .split 3 0x652060526520 5 7 (-97849640145475) box30328_12_gram292 box30328_12_gram295
private theorem box30328_12_gram291_checked : box30328_12_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram290_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram291_run box30328_12_gram291_left_eq box30328_12_gram291_right_eq box30328_12_gram292_checked box30328_12_gram295_checked

private def box30328_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram290_right.bind (run row30328Orientation.signs 6 0x72a06520a073807360526520))).map Grid.toRows)
private def box30328_12_gram296_run0 : Option (Grid 12) := box30328_12_gram296_run0Rows.map Grid.ofRows
private theorem box30328_12_gram296_run0_eq : (box30328_12_gram290_right.bind (run row30328Orientation.signs 6 0x72a06520a073807360526520)) = box30328_12_gram296_run0 := by decide +kernel

private theorem box30328_12_gram296_run : box30328_12_gram290_right.bind (run row30328Orientation.signs 6 0x72a06520a073807360526520) = box30328_12_gram296_run0 :=
  box30328_12_gram296_run0_eq

private def box30328_12_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram296_run0 0 0 5 7 (-97849640145475) false).map Grid.toRows)
private def box30328_12_gram296_left : Option (Grid 12) := box30328_12_gram296_leftRows.map Grid.ofRows
private theorem box30328_12_gram296_left_eq : splitChild? row30328Orientation.signs box30328_12_gram296_run0 0 0 5 7 (-97849640145475) false = box30328_12_gram296_left := by decide +kernel

private def box30328_12_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram296_run0 0 0 5 7 (-97849640145475) true).map Grid.toRows)
private def box30328_12_gram296_right : Option (Grid 12) := box30328_12_gram296_rightRows.map Grid.ofRows
private theorem box30328_12_gram296_right_eq : splitChild? row30328Orientation.signs box30328_12_gram296_run0 0 0 5 7 (-97849640145475) true = box30328_12_gram296_right := by decide +kernel

private def box30328_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram296_left.bind (run row30328Orientation.signs 21 0x652065b76073763063b8b376605286706370652063b88073637260528670327065b7b3a772b5ba758765))).map Grid.toRows)
private def box30328_12_gram297_run0 : Option (Grid 12) := box30328_12_gram297_run0Rows.map Grid.ofRows
private theorem box30328_12_gram297_run0_eq : (box30328_12_gram296_left.bind (run row30328Orientation.signs 21 0x652065b76073763063b8b376605286706370652063b88073637260528670327065b7b3a772b5ba758765)) = box30328_12_gram297_run0 := by decide +kernel

private theorem box30328_12_gram297_run : box30328_12_gram296_left.bind (run row30328Orientation.signs 21 0x652065b76073763063b8b376605286706370652063b88073637260528670327065b7b3a772b5ba758765) = box30328_12_gram297_run0 :=
  box30328_12_gram297_run0_eq

def box30328_12_gram297 : Tree 12 := .close 21 0x652065b76073763063b8b376605286706370652063b88073637260528670327065b7b3a772b5ba758765
private theorem box30328_12_gram297_checked : box30328_12_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram296_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram297_run (by decide +kernel)

private def box30328_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram296_right.bind (run row30328Orientation.signs 16 0x76808760873080738052605282a0a8b782b6b2a6a076a6b5ba75867587656572))).map Grid.toRows)
private def box30328_12_gram298_run0 : Option (Grid 12) := box30328_12_gram298_run0Rows.map Grid.ofRows
private theorem box30328_12_gram298_run0_eq : (box30328_12_gram296_right.bind (run row30328Orientation.signs 16 0x76808760873080738052605282a0a8b782b6b2a6a076a6b5ba75867587656572)) = box30328_12_gram298_run0 := by decide +kernel

private theorem box30328_12_gram298_run : box30328_12_gram296_right.bind (run row30328Orientation.signs 16 0x76808760873080738052605282a0a8b782b6b2a6a076a6b5ba75867587656572) = box30328_12_gram298_run0 :=
  box30328_12_gram298_run0_eq

def box30328_12_gram298 : Tree 12 := .close 16 0x76808760873080738052605282a0a8b782b6b2a6a076a6b5ba75867587656572
private theorem box30328_12_gram298_checked : box30328_12_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram296_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram298_run (by decide +kernel)

def box30328_12_gram296 : Tree 12 := .split 6 0x72a06520a073807360526520 5 7 (-97849640145475) box30328_12_gram297 box30328_12_gram298
private theorem box30328_12_gram296_checked : box30328_12_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram290_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram296_run box30328_12_gram296_left_eq box30328_12_gram296_right_eq box30328_12_gram297_checked box30328_12_gram298_checked

def box30328_12_gram290 : Tree 12 := .split 2 0xa0522150 0 7 (89861023753827) box30328_12_gram291 box30328_12_gram296
private theorem box30328_12_gram290_checked : box30328_12_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram284_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram290_run box30328_12_gram290_left_eq box30328_12_gram290_right_eq box30328_12_gram291_checked box30328_12_gram296_checked

def box30328_12_gram284 : Tree 12 := .split 6 0x72b565b7b2a687b5a6b5ba75 0 5 (182923577977626) box30328_12_gram285 box30328_12_gram290
private theorem box30328_12_gram284_checked : box30328_12_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram283_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram284_run box30328_12_gram284_left_eq box30328_12_gram284_right_eq box30328_12_gram285_checked box30328_12_gram290_checked

private def box30328_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram283_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_12_gram299_run0 : Option (Grid 12) := box30328_12_gram299_run0Rows.map Grid.ofRows
private theorem box30328_12_gram299_run0_eq : (box30328_12_gram283_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_12_gram299_run0 := by decide +kernel

private theorem box30328_12_gram299_run : box30328_12_gram283_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_12_gram299_run0 :=
  box30328_12_gram299_run0_eq

def box30328_12_gram299 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_12_gram299_checked : box30328_12_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram299_run (by decide +kernel)

def box30328_12_gram283 : Tree 12 := .split 1 0xa073 5 7 (-77689531302234) box30328_12_gram284 box30328_12_gram299
private theorem box30328_12_gram283_checked : box30328_12_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram279_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram283_run box30328_12_gram283_left_eq box30328_12_gram283_right_eq box30328_12_gram284_checked box30328_12_gram299_checked

def box30328_12_gram279 : Tree 12 := .split 4 0x6120a05260522150 0 7 (66595385197877) box30328_12_gram280 box30328_12_gram283
private theorem box30328_12_gram279_checked : box30328_12_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram277_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram279_run box30328_12_gram279_left_eq box30328_12_gram279_right_eq box30328_12_gram280_checked box30328_12_gram283_checked

def box30328_12_gram277 : Tree 12 := .split 5 0xba7565b775a665a771b5 0 5 (159657939421676) box30328_12_gram278 box30328_12_gram279
theorem box30328_12_gram277_checked : box30328_12_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram277_run box30328_12_gram277_left_eq box30328_12_gram277_right_eq box30328_12_gram278_checked box30328_12_gram279_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
