module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram282_run : box36653_9_gram281_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram281_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram281_left

private def box36653_9_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram281_left 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram282_left : Option (Grid 11) := box36653_9_gram282_leftRows.map Grid.ofRows
private theorem box36653_9_gram282_left_eq : splitChild? row36653Orientation.signs box36653_9_gram281_left 0 0 0 8 (47626367285479) false = box36653_9_gram282_left := by decide +kernel

private def box36653_9_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram281_left 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram282_right : Option (Grid 11) := box36653_9_gram282_rightRows.map Grid.ofRows
private theorem box36653_9_gram282_right_eq : splitChild? row36653Orientation.signs box36653_9_gram281_left 0 0 0 8 (47626367285479) true = box36653_9_gram282_right := by decide +kernel

private theorem box36653_9_gram283_run : box36653_9_gram282_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram282_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram282_left

private def box36653_9_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram282_left 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram283_left : Option (Grid 11) := box36653_9_gram283_leftRows.map Grid.ofRows
private theorem box36653_9_gram283_left_eq : splitChild? row36653Orientation.signs box36653_9_gram282_left 0 0 0 5 (173368048372834) false = box36653_9_gram283_left := by decide +kernel

private def box36653_9_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram282_left 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram283_right : Option (Grid 11) := box36653_9_gram283_rightRows.map Grid.ofRows
private theorem box36653_9_gram283_right_eq : splitChild? row36653Orientation.signs box36653_9_gram282_left 0 0 0 5 (173368048372834) true = box36653_9_gram283_right := by decide +kernel

private def box36653_9_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram283_left.bind (run row36653Orientation.signs 8 0xa05253103210a28565823180825081502150))).map Grid.toRows)
private def box36653_9_gram284_run0 : Option (Grid 11) := box36653_9_gram284_run0Rows.map Grid.ofRows
private theorem box36653_9_gram284_run0_eq : (box36653_9_gram283_left.bind (run row36653Orientation.signs 8 0xa05253103210a28565823180825081502150)) = box36653_9_gram284_run0 := by decide +kernel

private def box36653_9_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram284_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_9_gram284_run8 : Option (Grid 11) := box36653_9_gram284_run8Rows.map Grid.ofRows
private theorem box36653_9_gram284_run8_eq : (box36653_9_gram284_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_9_gram284_run8 := by decide +kernel

private theorem box36653_9_gram284_run : box36653_9_gram283_left.bind (run row36653Orientation.signs 9 0xa05253103210a28565823180825081502150) = box36653_9_gram284_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05253103210a28565823180825081502150 box36653_9_gram284_run0_eq (box36653_9_gram284_run8_eq)

private def box36653_9_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram284_run8 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram284_left : Option (Grid 11) := box36653_9_gram284_leftRows.map Grid.ofRows
private theorem box36653_9_gram284_left_eq : splitChild? row36653Orientation.signs box36653_9_gram284_run8 0 0 5 8 (-72774703502951) false = box36653_9_gram284_left := by decide +kernel

private def box36653_9_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram284_run8 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram284_right : Option (Grid 11) := box36653_9_gram284_rightRows.map Grid.ofRows
private theorem box36653_9_gram284_right_eq : splitChild? row36653Orientation.signs box36653_9_gram284_run8 0 0 5 8 (-72774703502951) true = box36653_9_gram284_right := by decide +kernel

private def box36653_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram284_left.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a1806520612053a8a386a685a0856085658260528250))).map Grid.toRows)
private def box36653_9_gram285_run0 : Option (Grid 11) := box36653_9_gram285_run0Rows.map Grid.ofRows
private theorem box36653_9_gram285_run0_eq : (box36653_9_gram284_left.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a1806520612053a8a386a685a0856085658260528250)) = box36653_9_gram285_run0 := by decide +kernel

private def box36653_9_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram285_run0.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a18065206120))).map Grid.toRows)
private def box36653_9_gram285_run8 : Option (Grid 11) := box36653_9_gram285_run8Rows.map Grid.ofRows
private theorem box36653_9_gram285_run8_eq : (box36653_9_gram285_run0.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a18065206120)) = box36653_9_gram285_run8 := by decide +kernel

private def box36653_9_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram285_run8.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365))).map Grid.toRows)
private def box36653_9_gram285_run16 : Option (Grid 11) := box36653_9_gram285_run16Rows.map Grid.ofRows
private theorem box36653_9_gram285_run16_eq : (box36653_9_gram285_run8.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365)) = box36653_9_gram285_run16 := by decide +kernel

private def box36653_9_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram285_run16.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a6856184))).map Grid.toRows)
private def box36653_9_gram285_run24 : Option (Grid 11) := box36653_9_gram285_run24Rows.map Grid.ofRows
private theorem box36653_9_gram285_run24_eq : (box36653_9_gram285_run16.bind (run row36653Orientation.signs 8 0x542054104286408660a46451405164a854a640a6a6856184)) = box36653_9_gram285_run24 := by decide +kernel

private def box36653_9_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram285_run24.bind (run row36653Orientation.signs 4 0x5420541042864086))).map Grid.toRows)
private def box36653_9_gram285_run32 : Option (Grid 11) := box36653_9_gram285_run32Rows.map Grid.ofRows
private theorem box36653_9_gram285_run32_eq : (box36653_9_gram285_run24.bind (run row36653Orientation.signs 4 0x5420541042864086)) = box36653_9_gram285_run32 := by decide +kernel

private theorem box36653_9_gram285_run : box36653_9_gram284_left.bind (run row36653Orientation.signs 36 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a1806520612053a8a386a685a0856085658260528250) = box36653_9_gram285_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a1806520612053a8a386a685a0856085658260528250 box36653_9_gram285_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a18065206120 box36653_9_gram285_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365 box36653_9_gram285_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x542054104286408660a46451405164a854a640a6a6856184 box36653_9_gram285_run24_eq (box36653_9_gram285_run32_eq))))

def box36653_9_gram285 : Tree 11 := .close 36 0x542054104286408660a46451405164a854a640a6a68561846453605265326132325053a8a385a365653253a8a36554a1a680a1806520612053a8a386a685a0856085658260528250
private theorem box36653_9_gram285_checked : box36653_9_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram284_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram285_run (by decide +kernel)

private def box36653_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram284_right.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a68054806520a685a08560856582605240515480))).map Grid.toRows)
private def box36653_9_gram286_run0 : Option (Grid 11) := box36653_9_gram286_run0Rows.map Grid.ofRows
private theorem box36653_9_gram286_run0_eq : (box36653_9_gram284_right.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a68054806520a685a08560856582605240515480)) = box36653_9_gram286_run0 := by decide +kernel

private def box36653_9_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram286_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a6805480))).map Grid.toRows)
private def box36653_9_gram286_run8 : Option (Grid 11) := box36653_9_gram286_run8Rows.map Grid.ofRows
private theorem box36653_9_gram286_run8_eq : (box36653_9_gram286_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a6805480)) = box36653_9_gram286_run8 := by decide +kernel

private def box36653_9_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram286_run8.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_9_gram286_run16 : Option (Grid 11) := box36653_9_gram286_run16Rows.map Grid.ofRows
private theorem box36653_9_gram286_run16_eq : (box36653_9_gram286_run8.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_9_gram286_run16 := by decide +kernel

private theorem box36653_9_gram286_run : box36653_9_gram284_right.bind (run row36653Orientation.signs 18 0x542054104286408660846052405164a0a68054806520a685a08560856582605240515480) = box36653_9_gram286_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x542054104286408660846052405164a0a68054806520a685a08560856582605240515480 box36653_9_gram286_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x542054104286408660846052405164a0a6805480 box36653_9_gram286_run8_eq (box36653_9_gram286_run16_eq))

def box36653_9_gram286 : Tree 11 := .close 18 0x542054104286408660846052405164a0a68054806520a685a08560856582605240515480
private theorem box36653_9_gram286_checked : box36653_9_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram284_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram286_run (by decide +kernel)

def box36653_9_gram284 : Tree 11 := .split 9 0xa05253103210a28565823180825081502150 5 8 (-72774703502951) box36653_9_gram285 box36653_9_gram286
private theorem box36653_9_gram284_checked : box36653_9_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram283_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram284_run box36653_9_gram284_left_eq box36653_9_gram284_right_eq box36653_9_gram285_checked box36653_9_gram286_checked

private def box36653_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram283_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_9_gram287_run0 : Option (Grid 11) := box36653_9_gram287_run0Rows.map Grid.ofRows
private theorem box36653_9_gram287_run0_eq : (box36653_9_gram283_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_9_gram287_run0 := by decide +kernel

private theorem box36653_9_gram287_run : box36653_9_gram283_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_9_gram287_run0 :=
  box36653_9_gram287_run0_eq

private def box36653_9_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram287_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram287_left : Option (Grid 11) := box36653_9_gram287_leftRows.map Grid.ofRows
private theorem box36653_9_gram287_left_eq : splitChild? row36653Orientation.signs box36653_9_gram287_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram287_left := by decide +kernel

private def box36653_9_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram287_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram287_right : Option (Grid 11) := box36653_9_gram287_rightRows.map Grid.ofRows
private theorem box36653_9_gram287_right_eq : splitChild? row36653Orientation.signs box36653_9_gram287_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram287_right := by decide +kernel

private def box36653_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram287_left.bind (run row36653Orientation.signs 7 0xa085a0526052a685a28565828250))).map Grid.toRows)
private def box36653_9_gram288_run0 : Option (Grid 11) := box36653_9_gram288_run0Rows.map Grid.ofRows
private theorem box36653_9_gram288_run0_eq : (box36653_9_gram287_left.bind (run row36653Orientation.signs 7 0xa085a0526052a685a28565828250)) = box36653_9_gram288_run0 := by decide +kernel

private theorem box36653_9_gram288_run : box36653_9_gram287_left.bind (run row36653Orientation.signs 7 0xa085a0526052a685a28565828250) = box36653_9_gram288_run0 :=
  box36653_9_gram288_run0_eq

private def box36653_9_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram288_run0 0 0 0 8 (22478031068008) false).map Grid.toRows)
private def box36653_9_gram288_left : Option (Grid 11) := box36653_9_gram288_leftRows.map Grid.ofRows
private theorem box36653_9_gram288_left_eq : splitChild? row36653Orientation.signs box36653_9_gram288_run0 0 0 0 8 (22478031068008) false = box36653_9_gram288_left := by decide +kernel

private def box36653_9_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram288_run0 0 0 0 8 (22478031068008) true).map Grid.toRows)
private def box36653_9_gram288_right : Option (Grid 11) := box36653_9_gram288_rightRows.map Grid.ofRows
private theorem box36653_9_gram288_right_eq : splitChild? row36653Orientation.signs box36653_9_gram288_run0 0 0 0 8 (22478031068008) true = box36653_9_gram288_right := by decide +kernel

private def box36653_9_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram288_left.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a680548040a6a0856582605265324081a6805380328082508150))).map Grid.toRows)
private def box36653_9_gram289_run0 : Option (Grid 11) := box36653_9_gram289_run0Rows.map Grid.ofRows
private theorem box36653_9_gram289_run0_eq : (box36653_9_gram288_left.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a680548040a6a0856582605265324081a6805380328082508150)) = box36653_9_gram289_run0 := by decide +kernel

private def box36653_9_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram289_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a680548040a6a0856582))).map Grid.toRows)
private def box36653_9_gram289_run8 : Option (Grid 11) := box36653_9_gram289_run8Rows.map Grid.ofRows
private theorem box36653_9_gram289_run8_eq : (box36653_9_gram289_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a680548040a6a0856582)) = box36653_9_gram289_run8 := by decide +kernel

private def box36653_9_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram289_run8.bind (run row36653Orientation.signs 5 0x54205410428640866084))).map Grid.toRows)
private def box36653_9_gram289_run16 : Option (Grid 11) := box36653_9_gram289_run16Rows.map Grid.ofRows
private theorem box36653_9_gram289_run16_eq : (box36653_9_gram289_run8.bind (run row36653Orientation.signs 5 0x54205410428640866084)) = box36653_9_gram289_run16 := by decide +kernel

private theorem box36653_9_gram289_run : box36653_9_gram288_left.bind (run row36653Orientation.signs 21 0x542054104286408660846052405164a0a680548040a6a0856582605265324081a6805380328082508150) = box36653_9_gram289_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x542054104286408660846052405164a0a680548040a6a0856582605265324081a6805380328082508150 box36653_9_gram289_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x542054104286408660846052405164a0a680548040a6a0856582 box36653_9_gram289_run8_eq (box36653_9_gram289_run16_eq))

def box36653_9_gram289 : Tree 11 := .close 21 0x542054104286408660846052405164a0a680548040a6a0856582605265324081a6805380328082508150
private theorem box36653_9_gram289_checked : box36653_9_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram288_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram289_run (by decide +kernel)

private def box36653_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram288_right.bind (run row36653Orientation.signs 8 0xa08364a0a365a083a680a3656052a680a085658253808250))).map Grid.toRows)
private def box36653_9_gram290_run0 : Option (Grid 11) := box36653_9_gram290_run0Rows.map Grid.ofRows
private theorem box36653_9_gram290_run0_eq : (box36653_9_gram288_right.bind (run row36653Orientation.signs 8 0xa08364a0a365a083a680a3656052a680a085658253808250)) = box36653_9_gram290_run0 := by decide +kernel

private def box36653_9_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram290_run0.bind (run row36653Orientation.signs 4 0xa08364a0a365a083))).map Grid.toRows)
private def box36653_9_gram290_run8 : Option (Grid 11) := box36653_9_gram290_run8Rows.map Grid.ofRows
private theorem box36653_9_gram290_run8_eq : (box36653_9_gram290_run0.bind (run row36653Orientation.signs 4 0xa08364a0a365a083)) = box36653_9_gram290_run8 := by decide +kernel

private theorem box36653_9_gram290_run : box36653_9_gram288_right.bind (run row36653Orientation.signs 12 0xa08364a0a365a083a680a3656052a680a085658253808250) = box36653_9_gram290_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa08364a0a365a083a680a3656052a680a085658253808250 box36653_9_gram290_run0_eq (box36653_9_gram290_run8_eq)

private def box36653_9_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram290_run8 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram290_left : Option (Grid 11) := box36653_9_gram290_leftRows.map Grid.ofRows
private theorem box36653_9_gram290_left_eq : splitChild? row36653Orientation.signs box36653_9_gram290_run8 0 0 0 5 (185942216481569) false = box36653_9_gram290_left := by decide +kernel

private def box36653_9_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram290_run8 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram290_right : Option (Grid 11) := box36653_9_gram290_rightRows.map Grid.ofRows
private theorem box36653_9_gram290_right_eq : splitChild? row36653Orientation.signs box36653_9_gram290_run8 0 0 0 5 (185942216481569) true = box36653_9_gram290_right := by decide +kernel

private def box36653_9_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram290_left.bind (run row36653Orientation.signs 8 0x6510618481626052653261326051652164a065206120321053a8a36560a461846582408153803180825081502150))).map Grid.toRows)
private def box36653_9_gram291_run0 : Option (Grid 11) := box36653_9_gram291_run0Rows.map Grid.ofRows
private theorem box36653_9_gram291_run0_eq : (box36653_9_gram290_left.bind (run row36653Orientation.signs 8 0x6510618481626052653261326051652164a065206120321053a8a36560a461846582408153803180825081502150)) = box36653_9_gram291_run0 := by decide +kernel

private def box36653_9_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram291_run0.bind (run row36653Orientation.signs 8 0x6510618481626052653261326051652164a065206120321053a8a36560a4))).map Grid.toRows)
private def box36653_9_gram291_run8 : Option (Grid 11) := box36653_9_gram291_run8Rows.map Grid.ofRows
private theorem box36653_9_gram291_run8_eq : (box36653_9_gram291_run0.bind (run row36653Orientation.signs 8 0x6510618481626052653261326051652164a065206120321053a8a36560a4)) = box36653_9_gram291_run8 := by decide +kernel

private def box36653_9_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram291_run8.bind (run row36653Orientation.signs 7 0x6510618481626052653261326051))).map Grid.toRows)
private def box36653_9_gram291_run16 : Option (Grid 11) := box36653_9_gram291_run16Rows.map Grid.ofRows
private theorem box36653_9_gram291_run16_eq : (box36653_9_gram291_run8.bind (run row36653Orientation.signs 7 0x6510618481626052653261326051)) = box36653_9_gram291_run16 := by decide +kernel

private theorem box36653_9_gram291_run : box36653_9_gram290_left.bind (run row36653Orientation.signs 23 0x6510618481626052653261326051652164a065206120321053a8a36560a461846582408153803180825081502150) = box36653_9_gram291_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x6510618481626052653261326051652164a065206120321053a8a36560a461846582408153803180825081502150 box36653_9_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x6510618481626052653261326051652164a065206120321053a8a36560a4 box36653_9_gram291_run8_eq (box36653_9_gram291_run16_eq))

def box36653_9_gram291 : Tree 11 := .close 23 0x6510618481626052653261326051652164a065206120321053a8a36560a461846582408153803180825081502150
private theorem box36653_9_gram291_checked : box36653_9_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram290_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram291_run (by decide +kernel)

private def box36653_9_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram290_right.bind (run row36653Orientation.signs 8 0x632132106184816231626120321060a461844081318081502150))).map Grid.toRows)
private def box36653_9_gram292_run0 : Option (Grid 11) := box36653_9_gram292_run0Rows.map Grid.ofRows
private theorem box36653_9_gram292_run0_eq : (box36653_9_gram290_right.bind (run row36653Orientation.signs 8 0x632132106184816231626120321060a461844081318081502150)) = box36653_9_gram292_run0 := by decide +kernel

private def box36653_9_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram292_run0.bind (run row36653Orientation.signs 5 0x63213210618481623162))).map Grid.toRows)
private def box36653_9_gram292_run8 : Option (Grid 11) := box36653_9_gram292_run8Rows.map Grid.ofRows
private theorem box36653_9_gram292_run8_eq : (box36653_9_gram292_run0.bind (run row36653Orientation.signs 5 0x63213210618481623162)) = box36653_9_gram292_run8 := by decide +kernel

private theorem box36653_9_gram292_run : box36653_9_gram290_right.bind (run row36653Orientation.signs 13 0x632132106184816231626120321060a461844081318081502150) = box36653_9_gram292_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x632132106184816231626120321060a461844081318081502150 box36653_9_gram292_run0_eq (box36653_9_gram292_run8_eq)

def box36653_9_gram292 : Tree 11 := .close 13 0x632132106184816231626120321060a461844081318081502150
private theorem box36653_9_gram292_checked : box36653_9_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram290_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram292_run (by decide +kernel)

def box36653_9_gram290 : Tree 11 := .split 12 0xa08364a0a365a083a680a3656052a680a085658253808250 0 5 (185942216481569) box36653_9_gram291 box36653_9_gram292
private theorem box36653_9_gram290_checked : box36653_9_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram288_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram290_run box36653_9_gram290_left_eq box36653_9_gram290_right_eq box36653_9_gram291_checked box36653_9_gram292_checked

def box36653_9_gram288 : Tree 11 := .split 7 0xa085a0526052a685a28565828250 0 8 (22478031068008) box36653_9_gram289 box36653_9_gram290
private theorem box36653_9_gram288_checked : box36653_9_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram287_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram288_run box36653_9_gram288_left_eq box36653_9_gram288_right_eq box36653_9_gram289_checked box36653_9_gram290_checked

private def box36653_9_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram287_right.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a68054806520a685a0856085a0526052405154806520a28560856582405154808250))).map Grid.toRows)
private def box36653_9_gram293_run0 : Option (Grid 11) := box36653_9_gram293_run0Rows.map Grid.ofRows
private theorem box36653_9_gram293_run0_eq : (box36653_9_gram287_right.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a68054806520a685a0856085a0526052405154806520a28560856582405154808250)) = box36653_9_gram293_run0 := by decide +kernel

private def box36653_9_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram293_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a68054806520a685a0856085a05260524051))).map Grid.toRows)
private def box36653_9_gram293_run8 : Option (Grid 11) := box36653_9_gram293_run8Rows.map Grid.ofRows
private theorem box36653_9_gram293_run8_eq : (box36653_9_gram293_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a68054806520a685a0856085a05260524051)) = box36653_9_gram293_run8 := by decide +kernel

private def box36653_9_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram293_run8.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a680))).map Grid.toRows)
private def box36653_9_gram293_run16 : Option (Grid 11) := box36653_9_gram293_run16Rows.map Grid.ofRows
private theorem box36653_9_gram293_run16_eq : (box36653_9_gram293_run8.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a680)) = box36653_9_gram293_run16 := by decide +kernel

private def box36653_9_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram293_run16.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_9_gram293_run24 : Option (Grid 11) := box36653_9_gram293_run24Rows.map Grid.ofRows
private theorem box36653_9_gram293_run24_eq : (box36653_9_gram293_run16.bind (run row36653Orientation.signs 1 0x5420)) = box36653_9_gram293_run24 := by decide +kernel

private theorem box36653_9_gram293_run : box36653_9_gram287_right.bind (run row36653Orientation.signs 25 0x542054104286408660846052405164a0a68054806520a685a0856085a0526052405154806520a28560856582405154808250) = box36653_9_gram293_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x542054104286408660846052405164a0a68054806520a685a0856085a0526052405154806520a28560856582405154808250 box36653_9_gram293_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x542054104286408660846052405164a0a68054806520a685a0856085a05260524051 box36653_9_gram293_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x542054104286408660846052405164a0a680 box36653_9_gram293_run16_eq (box36653_9_gram293_run24_eq)))

def box36653_9_gram293 : Tree 11 := .close 25 0x542054104286408660846052405164a0a68054806520a685a0856085a0526052405154806520a28560856582405154808250
private theorem box36653_9_gram293_checked : box36653_9_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram287_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram293_run (by decide +kernel)

def box36653_9_gram287 : Tree 11 := .split 3 0x531031808150 5 8 (-72774703502951) box36653_9_gram288 box36653_9_gram293
private theorem box36653_9_gram287_checked : box36653_9_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram283_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram287_run box36653_9_gram287_left_eq box36653_9_gram287_right_eq box36653_9_gram288_checked box36653_9_gram293_checked

def box36653_9_gram283 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram284 box36653_9_gram287
private theorem box36653_9_gram283_checked : box36653_9_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram282_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram283_run box36653_9_gram283_left_eq box36653_9_gram283_right_eq box36653_9_gram284_checked box36653_9_gram287_checked

private theorem box36653_9_gram294_run : box36653_9_gram282_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram282_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram282_right

private def box36653_9_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram282_right 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram294_left : Option (Grid 11) := box36653_9_gram294_leftRows.map Grid.ofRows
private theorem box36653_9_gram294_left_eq : splitChild? row36653Orientation.signs box36653_9_gram282_right 0 0 0 5 (173368048372834) false = box36653_9_gram294_left := by decide +kernel

private def box36653_9_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram282_right 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram294_right : Option (Grid 11) := box36653_9_gram294_rightRows.map Grid.ofRows
private theorem box36653_9_gram294_right_eq : splitChild? row36653Orientation.signs box36653_9_gram282_right 0 0 0 5 (173368048372834) true = box36653_9_gram294_right := by decide +kernel

private def box36653_9_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram294_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram295_run0 : Option (Grid 11) := box36653_9_gram295_run0Rows.map Grid.ofRows
private theorem box36653_9_gram295_run0_eq : (box36653_9_gram294_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram295_run0 := by decide +kernel

private theorem box36653_9_gram295_run : box36653_9_gram294_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram295_run0 :=
  box36653_9_gram295_run0_eq

private def box36653_9_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram295_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram295_left : Option (Grid 11) := box36653_9_gram295_leftRows.map Grid.ofRows
private theorem box36653_9_gram295_left_eq : splitChild? row36653Orientation.signs box36653_9_gram295_run0 0 0 0 8 (72774703502950) false = box36653_9_gram295_left := by decide +kernel

private def box36653_9_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram295_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram295_right : Option (Grid 11) := box36653_9_gram295_rightRows.map Grid.ofRows
private theorem box36653_9_gram295_right_eq : splitChild? row36653Orientation.signs box36653_9_gram295_run0 0 0 0 8 (72774703502950) true = box36653_9_gram295_right := by decide +kernel

private def box36653_9_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram295_left.bind (run row36653Orientation.signs 5 0x60325310a08331808150))).map Grid.toRows)
private def box36653_9_gram296_run0 : Option (Grid 11) := box36653_9_gram296_run0Rows.map Grid.ofRows
private theorem box36653_9_gram296_run0_eq : (box36653_9_gram295_left.bind (run row36653Orientation.signs 5 0x60325310a08331808150)) = box36653_9_gram296_run0 := by decide +kernel

private theorem box36653_9_gram296_run : box36653_9_gram295_left.bind (run row36653Orientation.signs 5 0x60325310a08331808150) = box36653_9_gram296_run0 :=
  box36653_9_gram296_run0_eq

private def box36653_9_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram296_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram296_left : Option (Grid 11) := box36653_9_gram296_leftRows.map Grid.ofRows
private theorem box36653_9_gram296_left_eq : splitChild? row36653Orientation.signs box36653_9_gram296_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram296_left := by decide +kernel

private def box36653_9_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram296_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram296_right : Option (Grid 11) := box36653_9_gram296_rightRows.map Grid.ofRows
private theorem box36653_9_gram296_right_eq : splitChild? row36653Orientation.signs box36653_9_gram296_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram296_right := by decide +kernel

private def box36653_9_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram296_left.bind (run row36653Orientation.signs 7 0x43804051a085a052a28553808250))).map Grid.toRows)
private def box36653_9_gram297_run0 : Option (Grid 11) := box36653_9_gram297_run0Rows.map Grid.ofRows
private theorem box36653_9_gram297_run0_eq : (box36653_9_gram296_left.bind (run row36653Orientation.signs 7 0x43804051a085a052a28553808250)) = box36653_9_gram297_run0 := by decide +kernel

private theorem box36653_9_gram297_run : box36653_9_gram296_left.bind (run row36653Orientation.signs 7 0x43804051a085a052a28553808250) = box36653_9_gram297_run0 :=
  box36653_9_gram297_run0_eq

private def box36653_9_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram297_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram297_left : Option (Grid 11) := box36653_9_gram297_leftRows.map Grid.ofRows
private theorem box36653_9_gram297_left_eq : splitChild? row36653Orientation.signs box36653_9_gram297_run0 0 0 0 5 (160793880264098) false = box36653_9_gram297_left := by decide +kernel

private def box36653_9_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram297_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram297_right : Option (Grid 11) := box36653_9_gram297_rightRows.map Grid.ofRows
private theorem box36653_9_gram297_right_eq : splitChild? row36653Orientation.signs box36653_9_gram297_run0 0 0 0 5 (160793880264098) true = box36653_9_gram297_right := by decide +kernel

private def box36653_9_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram297_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a386a685a0856582408182508150))).map Grid.toRows)
private def box36653_9_gram298_run0 : Option (Grid 11) := box36653_9_gram298_run0Rows.map Grid.ofRows
private theorem box36653_9_gram298_run0_eq : (box36653_9_gram297_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a386a685a0856582408182508150)) = box36653_9_gram298_run0 := by decide +kernel

private def box36653_9_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram298_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_9_gram298_run8 : Option (Grid 11) := box36653_9_gram298_run8Rows.map Grid.ofRows
private theorem box36653_9_gram298_run8_eq : (box36653_9_gram298_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_9_gram298_run8 := by decide +kernel

private theorem box36653_9_gram298_run : box36653_9_gram297_left.bind (run row36653Orientation.signs 10 0x80a5a083a340a386a685a0856582408182508150) = box36653_9_gram298_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a386a685a0856582408182508150 box36653_9_gram298_run0_eq (box36653_9_gram298_run8_eq)

def box36653_9_gram298 : Tree 11 := .close 10 0x80a5a083a340a386a685a0856582408182508150
private theorem box36653_9_gram298_checked : box36653_9_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram297_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram298_run (by decide +kernel)

private def box36653_9_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram297_right.bind (run row36653Orientation.signs 8 0x613232616321325053a8a3656184613264a061203210a685a0856085a083658240813180a350825081502150))).map Grid.toRows)
private def box36653_9_gram299_run0 : Option (Grid 11) := box36653_9_gram299_run0Rows.map Grid.ofRows
private theorem box36653_9_gram299_run0_eq : (box36653_9_gram297_right.bind (run row36653Orientation.signs 8 0x613232616321325053a8a3656184613264a061203210a685a0856085a083658240813180a350825081502150)) = box36653_9_gram299_run0 := by decide +kernel

private def box36653_9_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram299_run0.bind (run row36653Orientation.signs 8 0x613232616321325053a8a3656184613264a061203210a685a0856085))).map Grid.toRows)
private def box36653_9_gram299_run8 : Option (Grid 11) := box36653_9_gram299_run8Rows.map Grid.ofRows
private theorem box36653_9_gram299_run8_eq : (box36653_9_gram299_run0.bind (run row36653Orientation.signs 8 0x613232616321325053a8a3656184613264a061203210a685a0856085)) = box36653_9_gram299_run8 := by decide +kernel

private def box36653_9_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram299_run8.bind (run row36653Orientation.signs 6 0x613232616321325053a8a365))).map Grid.toRows)
private def box36653_9_gram299_run16 : Option (Grid 11) := box36653_9_gram299_run16Rows.map Grid.ofRows
private theorem box36653_9_gram299_run16_eq : (box36653_9_gram299_run8.bind (run row36653Orientation.signs 6 0x613232616321325053a8a365)) = box36653_9_gram299_run16 := by decide +kernel

private theorem box36653_9_gram299_run : box36653_9_gram297_right.bind (run row36653Orientation.signs 22 0x613232616321325053a8a3656184613264a061203210a685a0856085a083658240813180a350825081502150) = box36653_9_gram299_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x613232616321325053a8a3656184613264a061203210a685a0856085a083658240813180a350825081502150 box36653_9_gram299_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x613232616321325053a8a3656184613264a061203210a685a0856085 box36653_9_gram299_run8_eq (box36653_9_gram299_run16_eq))

def box36653_9_gram299 : Tree 11 := .close 22 0x613232616321325053a8a3656184613264a061203210a685a0856085a083658240813180a350825081502150
private theorem box36653_9_gram299_checked : box36653_9_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram297_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram299_run (by decide +kernel)

def box36653_9_gram297 : Tree 11 := .split 7 0x43804051a085a052a28553808250 0 5 (160793880264098) box36653_9_gram298 box36653_9_gram299
private theorem box36653_9_gram297_checked : box36653_9_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram296_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram297_run box36653_9_gram297_left_eq box36653_9_gram297_right_eq box36653_9_gram298_checked box36653_9_gram299_checked

private def box36653_9_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram296_right.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380a285a185658240515480538082508150))).map Grid.toRows)
private def box36653_9_gram300_run0 : Option (Grid 11) := box36653_9_gram300_run0Rows.map Grid.ofRows
private theorem box36653_9_gram300_run0_eq : (box36653_9_gram296_right.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380a285a185658240515480538082508150)) = box36653_9_gram300_run0 := by decide +kernel

private def box36653_9_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram300_run0.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380))).map Grid.toRows)
private def box36653_9_gram300_run8 : Option (Grid 11) := box36653_9_gram300_run8Rows.map Grid.ofRows
private theorem box36653_9_gram300_run8_eq : (box36653_9_gram300_run0.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380)) = box36653_9_gram300_run8 := by decide +kernel

private def box36653_9_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram300_run8.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453))).map Grid.toRows)
private def box36653_9_gram300_run16 : Option (Grid 11) := box36653_9_gram300_run16Rows.map Grid.ofRows
private theorem box36653_9_gram300_run16_eq : (box36653_9_gram300_run8.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453)) = box36653_9_gram300_run16 := by decide +kernel

private def box36653_9_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram300_run16.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a0835463426365324051))).map Grid.toRows)
private def box36653_9_gram300_run24 : Option (Grid 11) := box36653_9_gram300_run24Rows.map Grid.ofRows
private theorem box36653_9_gram300_run24_eq : (box36653_9_gram300_run16.bind (run row36653Orientation.signs 8 0x421040a6a68521a4a154a0835463426365324051)) = box36653_9_gram300_run24 := by decide +kernel

private def box36653_9_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram300_run24.bind (run row36653Orientation.signs 2 0x421040a6))).map Grid.toRows)
private def box36653_9_gram300_run32 : Option (Grid 11) := box36653_9_gram300_run32Rows.map Grid.ofRows
private theorem box36653_9_gram300_run32_eq : (box36653_9_gram300_run24.bind (run row36653Orientation.signs 2 0x421040a6)) = box36653_9_gram300_run32 := by decide +kernel

private theorem box36653_9_gram300_run : box36653_9_gram296_right.bind (run row36653Orientation.signs 34 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380a285a185658240515480538082508150) = box36653_9_gram300_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380a285a185658240515480538082508150 box36653_9_gram300_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380 box36653_9_gram300_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453 box36653_9_gram300_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x421040a6a68521a4a154a0835463426365324051 box36653_9_gram300_run24_eq (box36653_9_gram300_run32_eq))))

def box36653_9_gram300 : Tree 11 := .close 34 0x421040a6a68521a4a154a08354634263653240514380a3403240542053a84286a3846453a643a052605254a14251405154804380a285a185658240515480538082508150
private theorem box36653_9_gram300_checked : box36653_9_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram296_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram300_run (by decide +kernel)

def box36653_9_gram296 : Tree 11 := .split 5 0x60325310a08331808150 5 8 (-72774703502951) box36653_9_gram297 box36653_9_gram300
private theorem box36653_9_gram296_checked : box36653_9_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram295_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram296_run box36653_9_gram296_left_eq box36653_9_gram296_right_eq box36653_9_gram297_checked box36653_9_gram300_checked

private def box36653_9_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram295_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_9_gram301_run0 : Option (Grid 11) := box36653_9_gram301_run0Rows.map Grid.ofRows
private theorem box36653_9_gram301_run0_eq : (box36653_9_gram295_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_9_gram301_run0 := by decide +kernel

private theorem box36653_9_gram301_run : box36653_9_gram295_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_9_gram301_run0 :=
  box36653_9_gram301_run0_eq

private def box36653_9_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram301_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram301_left : Option (Grid 11) := box36653_9_gram301_leftRows.map Grid.ofRows
private theorem box36653_9_gram301_left_eq : splitChild? row36653Orientation.signs box36653_9_gram301_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram301_left := by decide +kernel

private def box36653_9_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram301_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram301_right : Option (Grid 11) := box36653_9_gram301_rightRows.map Grid.ofRows
private theorem box36653_9_gram301_right_eq : splitChild? row36653Orientation.signs box36653_9_gram301_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram301_right := by decide +kernel

private def box36653_9_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram301_left.bind (run row36653Orientation.signs 4 0xa0834380a2858250))).map Grid.toRows)
private def box36653_9_gram302_run0 : Option (Grid 11) := box36653_9_gram302_run0Rows.map Grid.ofRows
private theorem box36653_9_gram302_run0_eq : (box36653_9_gram301_left.bind (run row36653Orientation.signs 4 0xa0834380a2858250)) = box36653_9_gram302_run0 := by decide +kernel

private theorem box36653_9_gram302_run : box36653_9_gram301_left.bind (run row36653Orientation.signs 4 0xa0834380a2858250) = box36653_9_gram302_run0 :=
  box36653_9_gram302_run0_eq

private def box36653_9_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram302_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram302_left : Option (Grid 11) := box36653_9_gram302_leftRows.map Grid.ofRows
private theorem box36653_9_gram302_left_eq : splitChild? row36653Orientation.signs box36653_9_gram302_run0 0 0 0 5 (160793880264098) false = box36653_9_gram302_left := by decide +kernel

private def box36653_9_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram302_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram302_right : Option (Grid 11) := box36653_9_gram302_rightRows.map Grid.ofRows
private theorem box36653_9_gram302_right_eq : splitChild? row36653Orientation.signs box36653_9_gram302_run0 0 0 0 5 (160793880264098) true = box36653_9_gram302_right := by decide +kernel

private def box36653_9_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram302_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a386a685a0856582a052408182508150))).map Grid.toRows)
private def box36653_9_gram303_run0 : Option (Grid 11) := box36653_9_gram303_run0Rows.map Grid.ofRows
private theorem box36653_9_gram303_run0_eq : (box36653_9_gram302_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a386a685a0856582a052408182508150)) = box36653_9_gram303_run0 := by decide +kernel

private def box36653_9_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram303_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_9_gram303_run8 : Option (Grid 11) := box36653_9_gram303_run8Rows.map Grid.ofRows
private theorem box36653_9_gram303_run8_eq : (box36653_9_gram303_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_9_gram303_run8 := by decide +kernel

private theorem box36653_9_gram303_run : box36653_9_gram302_left.bind (run row36653Orientation.signs 11 0x80a5a083a340a386a685a0856582a052408182508150) = box36653_9_gram303_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a386a685a0856582a052408182508150 box36653_9_gram303_run0_eq (box36653_9_gram303_run8_eq)

def box36653_9_gram303 : Tree 11 := .close 11 0x80a5a083a340a386a685a0856582a052408182508150
private theorem box36653_9_gram303_checked : box36653_9_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram302_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram303_run (by decide +kernel)

private def box36653_9_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram302_right.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_9_gram304_run0 : Option (Grid 11) := box36653_9_gram304_run0Rows.map Grid.ofRows
private theorem box36653_9_gram304_run0_eq : (box36653_9_gram302_right.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a083a350a085a052a28553808250)) = box36653_9_gram304_run0 := by decide +kernel

private def box36653_9_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram304_run0.bind (run row36653Orientation.signs 3 0x85a080a5a083))).map Grid.toRows)
private def box36653_9_gram304_run8 : Option (Grid 11) := box36653_9_gram304_run8Rows.map Grid.ofRows
private theorem box36653_9_gram304_run8_eq : (box36653_9_gram304_run0.bind (run row36653Orientation.signs 3 0x85a080a5a083)) = box36653_9_gram304_run8 := by decide +kernel

private theorem box36653_9_gram304_run : box36653_9_gram302_right.bind (run row36653Orientation.signs 11 0x85a080a5a083a340a083a350a085a052a28553808250) = box36653_9_gram304_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x85a080a5a083a340a083a350a085a052a28553808250 box36653_9_gram304_run0_eq (box36653_9_gram304_run8_eq)

def box36653_9_gram304 : Tree 11 := .close 11 0x85a080a5a083a340a083a350a085a052a28553808250
private theorem box36653_9_gram304_checked : box36653_9_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram302_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram304_run (by decide +kernel)

def box36653_9_gram302 : Tree 11 := .split 4 0xa0834380a2858250 0 5 (160793880264098) box36653_9_gram303 box36653_9_gram304
private theorem box36653_9_gram302_checked : box36653_9_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram301_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram302_run box36653_9_gram302_left_eq box36653_9_gram302_right_eq box36653_9_gram303_checked box36653_9_gram304_checked

private def box36653_9_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram301_right.bind (run row36653Orientation.signs 4 0xa0524380a2858250))).map Grid.toRows)
private def box36653_9_gram305_run0 : Option (Grid 11) := box36653_9_gram305_run0Rows.map Grid.ofRows
private theorem box36653_9_gram305_run0_eq : (box36653_9_gram301_right.bind (run row36653Orientation.signs 4 0xa0524380a2858250)) = box36653_9_gram305_run0 := by decide +kernel

private theorem box36653_9_gram305_run : box36653_9_gram301_right.bind (run row36653Orientation.signs 4 0xa0524380a2858250) = box36653_9_gram305_run0 :=
  box36653_9_gram305_run0_eq

private def box36653_9_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram305_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram305_left : Option (Grid 11) := box36653_9_gram305_leftRows.map Grid.ofRows
private theorem box36653_9_gram305_left_eq : splitChild? row36653Orientation.signs box36653_9_gram305_run0 0 0 0 5 (160793880264098) false = box36653_9_gram305_left := by decide +kernel

private def box36653_9_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram305_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram305_right : Option (Grid 11) := box36653_9_gram305_rightRows.map Grid.ofRows
private theorem box36653_9_gram305_right_eq : splitChild? row36653Orientation.signs box36653_9_gram305_run0 0 0 0 5 (160793880264098) true = box36653_9_gram305_right := by decide +kernel

private def box36653_9_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram305_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a08540515480))).map Grid.toRows)
private def box36653_9_gram306_run0 : Option (Grid 11) := box36653_9_gram306_run0Rows.map Grid.ofRows
private theorem box36653_9_gram306_run0_eq : (box36653_9_gram305_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a08540515480)) = box36653_9_gram306_run0 := by decide +kernel

private theorem box36653_9_gram306_run : box36653_9_gram305_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a08540515480) = box36653_9_gram306_run0 :=
  box36653_9_gram306_run0_eq

def box36653_9_gram306 : Tree 11 := .close 6 0x80a5a083a340a08540515480
private theorem box36653_9_gram306_checked : box36653_9_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram305_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram306_run (by decide +kernel)

private def box36653_9_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram305_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540818150))).map Grid.toRows)
private def box36653_9_gram307_run0 : Option (Grid 11) := box36653_9_gram307_run0Rows.map Grid.ofRows
private theorem box36653_9_gram307_run0_eq : (box36653_9_gram305_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540818150)) = box36653_9_gram307_run0 := by decide +kernel

private theorem box36653_9_gram307_run : box36653_9_gram305_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540818150) = box36653_9_gram307_run0 :=
  box36653_9_gram307_run0_eq

def box36653_9_gram307 : Tree 11 := .close 7 0x80a5a083a3404380a08540818150
private theorem box36653_9_gram307_checked : box36653_9_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram305_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram307_run (by decide +kernel)

def box36653_9_gram305 : Tree 11 := .split 4 0xa0524380a2858250 0 5 (160793880264098) box36653_9_gram306 box36653_9_gram307
private theorem box36653_9_gram305_checked : box36653_9_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram301_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram305_run box36653_9_gram305_left_eq box36653_9_gram305_right_eq box36653_9_gram306_checked box36653_9_gram307_checked

def box36653_9_gram301 : Tree 11 := .split 3 0x531031808150 5 8 (-72774703502951) box36653_9_gram302 box36653_9_gram305
private theorem box36653_9_gram301_checked : box36653_9_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram295_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram301_run box36653_9_gram301_left_eq box36653_9_gram301_right_eq box36653_9_gram302_checked box36653_9_gram305_checked

def box36653_9_gram295 : Tree 11 := .split 1 0x2150 0 8 (72774703502950) box36653_9_gram296 box36653_9_gram301
private theorem box36653_9_gram295_checked : box36653_9_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram294_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram295_run box36653_9_gram295_left_eq box36653_9_gram295_right_eq box36653_9_gram296_checked box36653_9_gram301_checked

private theorem box36653_9_gram308_run : box36653_9_gram294_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram294_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram294_right

private def box36653_9_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram294_right 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram308_left : Option (Grid 11) := box36653_9_gram308_leftRows.map Grid.ofRows
private theorem box36653_9_gram308_left_eq : splitChild? row36653Orientation.signs box36653_9_gram294_right 0 0 0 8 (72774703502950) false = box36653_9_gram308_left := by decide +kernel

private def box36653_9_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram294_right 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram308_right : Option (Grid 11) := box36653_9_gram308_rightRows.map Grid.ofRows
private theorem box36653_9_gram308_right_eq : splitChild? row36653Orientation.signs box36653_9_gram294_right 0 0 0 8 (72774703502950) true = box36653_9_gram308_right := by decide +kernel

private def box36653_9_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram308_left.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_9_gram309_run0 : Option (Grid 11) := box36653_9_gram309_run0Rows.map Grid.ofRows
private theorem box36653_9_gram309_run0_eq : (box36653_9_gram308_left.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_9_gram309_run0 := by decide +kernel

private theorem box36653_9_gram309_run : box36653_9_gram308_left.bind (run row36653Orientation.signs 2 0x31808150) = box36653_9_gram309_run0 :=
  box36653_9_gram309_run0_eq

private def box36653_9_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram309_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram309_left : Option (Grid 11) := box36653_9_gram309_leftRows.map Grid.ofRows
private theorem box36653_9_gram309_left_eq : splitChild? row36653Orientation.signs box36653_9_gram309_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram309_left := by decide +kernel

private def box36653_9_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram309_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram309_right : Option (Grid 11) := box36653_9_gram309_rightRows.map Grid.ofRows
private theorem box36653_9_gram309_right_eq : splitChild? row36653Orientation.signs box36653_9_gram309_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram309_right := by decide +kernel

private def box36653_9_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram309_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_9_gram310_run0 : Option (Grid 11) := box36653_9_gram310_run0Rows.map Grid.ofRows
private theorem box36653_9_gram310_run0_eq : (box36653_9_gram309_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_9_gram310_run0 := by decide +kernel

private theorem box36653_9_gram310_run : box36653_9_gram309_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_9_gram310_run0 :=
  box36653_9_gram310_run0_eq

private def box36653_9_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram310_run0 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram310_left : Option (Grid 11) := box36653_9_gram310_leftRows.map Grid.ofRows
private theorem box36653_9_gram310_left_eq : splitChild? row36653Orientation.signs box36653_9_gram310_run0 0 0 0 5 (185942216481569) false = box36653_9_gram310_left := by decide +kernel

private def box36653_9_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram310_run0 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram310_right : Option (Grid 11) := box36653_9_gram310_rightRows.map Grid.ofRows
private theorem box36653_9_gram310_right_eq : splitChild? row36653Orientation.signs box36653_9_gram310_run0 0 0 0 5 (185942216481569) true = box36653_9_gram310_right := by decide +kernel

private def box36653_9_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram310_left.bind (run row36653Orientation.signs 8 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582a0524081538031808250815021505310))).map Grid.toRows)
private def box36653_9_gram311_run0 : Option (Grid 11) := box36653_9_gram311_run0Rows.map Grid.ofRows
private theorem box36653_9_gram311_run0_eq : (box36653_9_gram310_left.bind (run row36653Orientation.signs 8 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582a0524081538031808250815021505310)) = box36653_9_gram311_run0 := by decide +kernel

private def box36653_9_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram311_run0.bind (run row36653Orientation.signs 8 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582))).map Grid.toRows)
private def box36653_9_gram311_run8 : Option (Grid 11) := box36653_9_gram311_run8Rows.map Grid.ofRows
private theorem box36653_9_gram311_run8_eq : (box36653_9_gram311_run0.bind (run row36653Orientation.signs 8 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582)) = box36653_9_gram311_run8 := by decide +kernel

private def box36653_9_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram311_run8.bind (run row36653Orientation.signs 8 0x632132106184316264a0612060a46184a083))).map Grid.toRows)
private def box36653_9_gram311_run16 : Option (Grid 11) := box36653_9_gram311_run16Rows.map Grid.ofRows
private theorem box36653_9_gram311_run16_eq : (box36653_9_gram311_run8.bind (run row36653Orientation.signs 8 0x632132106184316264a0612060a46184a083)) = box36653_9_gram311_run16 := by decide +kernel

private def box36653_9_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram311_run16.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_9_gram311_run24 : Option (Grid 11) := box36653_9_gram311_run24Rows.map Grid.ofRows
private theorem box36653_9_gram311_run24_eq : (box36653_9_gram311_run16.bind (run row36653Orientation.signs 1 0x6321)) = box36653_9_gram311_run24 := by decide +kernel

private theorem box36653_9_gram311_run : box36653_9_gram310_left.bind (run row36653Orientation.signs 25 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582a0524081538031808250815021505310) = box36653_9_gram311_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582a0524081538031808250815021505310 box36653_9_gram311_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582 box36653_9_gram311_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x632132106184316264a0612060a46184a083 box36653_9_gram311_run16_eq (box36653_9_gram311_run24_eq)))

def box36653_9_gram311 : Tree 11 := .close 25 0x632132106184316264a0612060a46184a083645353a8a36543803210a685a0856582a0524081538031808250815021505310
private theorem box36653_9_gram311_checked : box36653_9_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram310_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram311_run (by decide +kernel)

private def box36653_9_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram310_right.bind (run row36653Orientation.signs 8 0xa05254a1a285a1858250815021505310))).map Grid.toRows)
private def box36653_9_gram312_run0 : Option (Grid 11) := box36653_9_gram312_run0Rows.map Grid.ofRows
private theorem box36653_9_gram312_run0_eq : (box36653_9_gram310_right.bind (run row36653Orientation.signs 8 0xa05254a1a285a1858250815021505310)) = box36653_9_gram312_run0 := by decide +kernel

private theorem box36653_9_gram312_run : box36653_9_gram310_right.bind (run row36653Orientation.signs 8 0xa05254a1a285a1858250815021505310) = box36653_9_gram312_run0 :=
  box36653_9_gram312_run0_eq

private def box36653_9_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram312_run0 0 0 0 8 (60200535394214) false).map Grid.toRows)
private def box36653_9_gram312_left : Option (Grid 11) := box36653_9_gram312_leftRows.map Grid.ofRows
private theorem box36653_9_gram312_left_eq : splitChild? row36653Orientation.signs box36653_9_gram312_run0 0 0 0 8 (60200535394214) false = box36653_9_gram312_left := by decide +kernel

private def box36653_9_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram312_run0 0 0 0 8 (60200535394214) true).map Grid.toRows)
private def box36653_9_gram312_right : Option (Grid 11) := box36653_9_gram312_rightRows.map Grid.ofRows
private theorem box36653_9_gram312_right_eq : splitChild? row36653Orientation.signs box36653_9_gram312_run0 0 0 0 8 (60200535394214) true = box36653_9_gram312_right := by decide +kernel

private def box36653_9_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram312_left.bind (run row36653Orientation.signs 8 0x408660a4a0836032326164a0a34061203210a685a0856184608464536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram313_run0 : Option (Grid 11) := box36653_9_gram313_run0Rows.map Grid.ofRows
private theorem box36653_9_gram313_run0_eq : (box36653_9_gram312_left.bind (run row36653Orientation.signs 8 0x408660a4a0836032326164a0a34061203210a685a0856184608464536582408153804380318082508150)) = box36653_9_gram313_run0 := by decide +kernel

private def box36653_9_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram313_run0.bind (run row36653Orientation.signs 8 0x408660a4a0836032326164a0a34061203210a685a08561846084))).map Grid.toRows)
private def box36653_9_gram313_run8 : Option (Grid 11) := box36653_9_gram313_run8Rows.map Grid.ofRows
private theorem box36653_9_gram313_run8_eq : (box36653_9_gram313_run0.bind (run row36653Orientation.signs 8 0x408660a4a0836032326164a0a34061203210a685a08561846084)) = box36653_9_gram313_run8 := by decide +kernel

private def box36653_9_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram313_run8.bind (run row36653Orientation.signs 5 0x408660a4a08360323261))).map Grid.toRows)
private def box36653_9_gram313_run16 : Option (Grid 11) := box36653_9_gram313_run16Rows.map Grid.ofRows
private theorem box36653_9_gram313_run16_eq : (box36653_9_gram313_run8.bind (run row36653Orientation.signs 5 0x408660a4a08360323261)) = box36653_9_gram313_run16 := by decide +kernel

private theorem box36653_9_gram313_run : box36653_9_gram312_left.bind (run row36653Orientation.signs 21 0x408660a4a0836032326164a0a34061203210a685a0856184608464536582408153804380318082508150) = box36653_9_gram313_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x408660a4a0836032326164a0a34061203210a685a0856184608464536582408153804380318082508150 box36653_9_gram313_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x408660a4a0836032326164a0a34061203210a685a08561846084 box36653_9_gram313_run8_eq (box36653_9_gram313_run16_eq))

def box36653_9_gram313 : Tree 11 := .close 21 0x408660a4a0836032326164a0a34061203210a685a0856184608464536582408153804380318082508150
private theorem box36653_9_gram313_checked : box36653_9_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram312_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram313_run (by decide +kernel)

private def box36653_9_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram312_right.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866453825365826032326182306120618464536032326154804380612042103210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram314_run0 : Option (Grid 11) := box36653_9_gram314_run0Rows.map Grid.ofRows
private theorem box36653_9_gram314_run0_eq : (box36653_9_gram312_right.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866453825365826032326182306120618464536032326154804380612042103210618464536582408153804380318082508150)) = box36653_9_gram314_run0 := by decide +kernel

private def box36653_9_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram314_run0.bind (run row36653Orientation.signs 8 0x803282618241324142314321813061203120428664538253658260323261823061206184645360323261548043806120421032106184))).map Grid.toRows)
private def box36653_9_gram314_run8 : Option (Grid 11) := box36653_9_gram314_run8Rows.map Grid.ofRows
private theorem box36653_9_gram314_run8_eq : (box36653_9_gram314_run0.bind (run row36653Orientation.signs 8 0x803282618241324142314321813061203120428664538253658260323261823061206184645360323261548043806120421032106184)) = box36653_9_gram314_run8 := by decide +kernel

private def box36653_9_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram314_run8.bind (run row36653Orientation.signs 8 0x8032826182413241423143218130612031204286645382536582603232618230612061846453))).map Grid.toRows)
private def box36653_9_gram314_run16 : Option (Grid 11) := box36653_9_gram314_run16Rows.map Grid.ofRows
private theorem box36653_9_gram314_run16_eq : (box36653_9_gram314_run8.bind (run row36653Orientation.signs 8 0x8032826182413241423143218130612031204286645382536582603232618230612061846453)) = box36653_9_gram314_run16 := by decide +kernel

private def box36653_9_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram314_run16.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866453))).map Grid.toRows)
private def box36653_9_gram314_run24 : Option (Grid 11) := box36653_9_gram314_run24Rows.map Grid.ofRows
private theorem box36653_9_gram314_run24_eq : (box36653_9_gram314_run16.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866453)) = box36653_9_gram314_run24 := by decide +kernel

private def box36653_9_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram314_run24.bind (run row36653Orientation.signs 3 0x803282618241))).map Grid.toRows)
private def box36653_9_gram314_run32 : Option (Grid 11) := box36653_9_gram314_run32Rows.map Grid.ofRows
private theorem box36653_9_gram314_run32_eq : (box36653_9_gram314_run24.bind (run row36653Orientation.signs 3 0x803282618241)) = box36653_9_gram314_run32 := by decide +kernel

private theorem box36653_9_gram314_run : box36653_9_gram312_right.bind (run row36653Orientation.signs 35 0x80328261824132414231432181306120312042866453825365826032326182306120618464536032326154804380612042103210618464536582408153804380318082508150) = box36653_9_gram314_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x80328261824132414231432181306120312042866453825365826032326182306120618464536032326154804380612042103210618464536582408153804380318082508150 box36653_9_gram314_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x803282618241324142314321813061203120428664538253658260323261823061206184645360323261548043806120421032106184 box36653_9_gram314_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x8032826182413241423143218130612031204286645382536582603232618230612061846453 box36653_9_gram314_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x80328261824132414231432181306120312042866453 box36653_9_gram314_run24_eq (box36653_9_gram314_run32_eq))))

def box36653_9_gram314 : Tree 11 := .close 35 0x80328261824132414231432181306120312042866453825365826032326182306120618464536032326154804380612042103210618464536582408153804380318082508150
private theorem box36653_9_gram314_checked : box36653_9_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram312_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram314_run (by decide +kernel)

def box36653_9_gram312 : Tree 11 := .split 8 0xa05254a1a285a1858250815021505310 0 8 (60200535394214) box36653_9_gram313 box36653_9_gram314
private theorem box36653_9_gram312_checked : box36653_9_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram310_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram312_run box36653_9_gram312_left_eq box36653_9_gram312_right_eq box36653_9_gram313_checked box36653_9_gram314_checked

def box36653_9_gram310 : Tree 11 := .split 2 0xa2858250 0 5 (185942216481569) box36653_9_gram311 box36653_9_gram312
private theorem box36653_9_gram310_checked : box36653_9_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram309_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram310_run box36653_9_gram310_left_eq box36653_9_gram310_right_eq box36653_9_gram311_checked box36653_9_gram312_checked

private def box36653_9_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram309_right.bind (run row36653Orientation.signs 6 0x4380a05254a1a285a1858250))).map Grid.toRows)
private def box36653_9_gram315_run0 : Option (Grid 11) := box36653_9_gram315_run0Rows.map Grid.ofRows
private theorem box36653_9_gram315_run0_eq : (box36653_9_gram309_right.bind (run row36653Orientation.signs 6 0x4380a05254a1a285a1858250)) = box36653_9_gram315_run0 := by decide +kernel

private theorem box36653_9_gram315_run : box36653_9_gram309_right.bind (run row36653Orientation.signs 6 0x4380a05254a1a285a1858250) = box36653_9_gram315_run0 :=
  box36653_9_gram315_run0_eq

private def box36653_9_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram315_run0 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram315_left : Option (Grid 11) := box36653_9_gram315_leftRows.map Grid.ofRows
private theorem box36653_9_gram315_left_eq : splitChild? row36653Orientation.signs box36653_9_gram315_run0 0 0 0 5 (185942216481569) false = box36653_9_gram315_left := by decide +kernel

private def box36653_9_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram315_run0 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram315_right : Option (Grid 11) := box36653_9_gram315_rightRows.map Grid.ofRows
private theorem box36653_9_gram315_right_eq : splitChild? row36653Orientation.signs box36653_9_gram315_run0 0 0 0 5 (185942216481569) true = box36653_9_gram315_right := by decide +kernel

private def box36653_9_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram315_left.bind (run row36653Orientation.signs 8 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340a685a085658240515480825081502150))).map Grid.toRows)
private def box36653_9_gram316_run0 : Option (Grid 11) := box36653_9_gram316_run0Rows.map Grid.ofRows
private theorem box36653_9_gram316_run0_eq : (box36653_9_gram315_left.bind (run row36653Orientation.signs 8 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340a685a085658240515480825081502150)) = box36653_9_gram316_run0 := by decide +kernel

private def box36653_9_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram316_run0.bind (run row36653Orientation.signs 8 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340))).map Grid.toRows)
private def box36653_9_gram316_run8 : Option (Grid 11) := box36653_9_gram316_run8Rows.map Grid.ofRows
private theorem box36653_9_gram316_run8_eq : (box36653_9_gram316_run0.bind (run row36653Orientation.signs 8 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340)) = box36653_9_gram316_run8 := by decide +kernel

private def box36653_9_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram316_run8.bind (run row36653Orientation.signs 8 0x40866084406260526451425160514051652054206120428660a46184))).map Grid.toRows)
private def box36653_9_gram316_run16 : Option (Grid 11) := box36653_9_gram316_run16Rows.map Grid.ofRows
private theorem box36653_9_gram316_run16_eq : (box36653_9_gram316_run8.bind (run row36653Orientation.signs 8 0x40866084406260526451425160514051652054206120428660a46184)) = box36653_9_gram316_run16 := by decide +kernel

private def box36653_9_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram316_run16.bind (run row36653Orientation.signs 6 0x408660844062605264514251))).map Grid.toRows)
private def box36653_9_gram316_run24 : Option (Grid 11) := box36653_9_gram316_run24Rows.map Grid.ofRows
private theorem box36653_9_gram316_run24_eq : (box36653_9_gram316_run16.bind (run row36653Orientation.signs 6 0x408660844062605264514251)) = box36653_9_gram316_run24 := by decide +kernel

private theorem box36653_9_gram316_run : box36653_9_gram315_left.bind (run row36653Orientation.signs 30 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340a685a085658240515480825081502150) = box36653_9_gram316_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340a685a085658240515480825081502150 box36653_9_gram316_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340 box36653_9_gram316_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084406260526451425160514051652054206120428660a46184 box36653_9_gram316_run16_eq (box36653_9_gram316_run24_eq)))

def box36653_9_gram316 : Tree 11 := .close 30 0x40866084406260526451425160514051652054206120428660a46184a083605254a1405164a05480a180a340a685a085658240515480825081502150
private theorem box36653_9_gram316_checked : box36653_9_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram315_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram316_run (by decide +kernel)

private def box36653_9_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram315_right.bind (run row36653Orientation.signs 8 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a08565824081538031808250815021505310))).map Grid.toRows)
private def box36653_9_gram317_run0 : Option (Grid 11) := box36653_9_gram317_run0Rows.map Grid.ofRows
private theorem box36653_9_gram317_run0_eq : (box36653_9_gram315_right.bind (run row36653Orientation.signs 8 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a08565824081538031808250815021505310)) = box36653_9_gram317_run0 := by decide +kernel

private def box36653_9_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram317_run0.bind (run row36653Orientation.signs 8 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a085))).map Grid.toRows)
private def box36653_9_gram317_run8 : Option (Grid 11) := box36653_9_gram317_run8Rows.map Grid.ofRows
private theorem box36653_9_gram317_run8_eq : (box36653_9_gram317_run0.bind (run row36653Orientation.signs 8 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a085)) = box36653_9_gram317_run8 := by decide +kernel

private def box36653_9_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram317_run8.bind (run row36653Orientation.signs 8 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120))).map Grid.toRows)
private def box36653_9_gram317_run16 : Option (Grid 11) := box36653_9_gram317_run16Rows.map Grid.ofRows
private theorem box36653_9_gram317_run16_eq : (box36653_9_gram317_run8.bind (run row36653Orientation.signs 8 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120)) = box36653_9_gram317_run16 := by decide +kernel

private def box36653_9_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram317_run16.bind (run row36653Orientation.signs 8 0x43214380431040a64286a685316260526532))).map Grid.toRows)
private def box36653_9_gram317_run24 : Option (Grid 11) := box36653_9_gram317_run24Rows.map Grid.ofRows
private theorem box36653_9_gram317_run24_eq : (box36653_9_gram317_run16.bind (run row36653Orientation.signs 8 0x43214380431040a64286a685316260526532)) = box36653_9_gram317_run24 := by decide +kernel

private def box36653_9_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram317_run24.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_9_gram317_run32 : Option (Grid 11) := box36653_9_gram317_run32Rows.map Grid.ofRows
private theorem box36653_9_gram317_run32_eq : (box36653_9_gram317_run24.bind (run row36653Orientation.signs 1 0x4321)) = box36653_9_gram317_run32 := by decide +kernel

private theorem box36653_9_gram317_run : box36653_9_gram315_right.bind (run row36653Orientation.signs 33 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a08565824081538031808250815021505310) = box36653_9_gram317_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a08565824081538031808250815021505310 box36653_9_gram317_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a085 box36653_9_gram317_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120 box36653_9_gram317_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x43214380431040a64286a685316260526532 box36653_9_gram317_run24_eq (box36653_9_gram317_run32_eq))))

def box36653_9_gram317 : Tree 11 := .close 33 0x43214380431040a64286a6853162605265325310421032106184a083316264a06120a36560a46184605264a03210a685a08565824081538031808250815021505310
private theorem box36653_9_gram317_checked : box36653_9_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram315_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram317_run (by decide +kernel)

def box36653_9_gram315 : Tree 11 := .split 6 0x4380a05254a1a285a1858250 0 5 (185942216481569) box36653_9_gram316 box36653_9_gram317
private theorem box36653_9_gram315_checked : box36653_9_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram309_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram315_run box36653_9_gram315_left_eq box36653_9_gram315_right_eq box36653_9_gram316_checked box36653_9_gram317_checked

def box36653_9_gram309 : Tree 11 := .split 2 0x31808150 5 8 (-72774703502951) box36653_9_gram310 box36653_9_gram315
private theorem box36653_9_gram309_checked : box36653_9_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram308_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram309_run box36653_9_gram309_left_eq box36653_9_gram309_right_eq box36653_9_gram310_checked box36653_9_gram315_checked

private theorem box36653_9_gram318_run : box36653_9_gram308_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram308_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram308_right

private def box36653_9_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram308_right 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram318_left : Option (Grid 11) := box36653_9_gram318_leftRows.map Grid.ofRows
private theorem box36653_9_gram318_left_eq : splitChild? row36653Orientation.signs box36653_9_gram308_right 0 0 5 8 (-72774703502951) false = box36653_9_gram318_left := by decide +kernel

private def box36653_9_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram308_right 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram318_right : Option (Grid 11) := box36653_9_gram318_rightRows.map Grid.ofRows
private theorem box36653_9_gram318_right_eq : splitChild? row36653Orientation.signs box36653_9_gram308_right 0 0 5 8 (-72774703502951) true = box36653_9_gram318_right := by decide +kernel

private theorem box36653_9_gram319_run : box36653_9_gram318_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram318_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram318_left

private def box36653_9_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram318_left 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram319_left : Option (Grid 11) := box36653_9_gram319_leftRows.map Grid.ofRows
private theorem box36653_9_gram319_left_eq : splitChild? row36653Orientation.signs box36653_9_gram318_left 0 0 0 5 (185942216481569) false = box36653_9_gram319_left := by decide +kernel

private def box36653_9_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram318_left 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram319_right : Option (Grid 11) := box36653_9_gram319_rightRows.map Grid.ofRows
private theorem box36653_9_gram319_right_eq : splitChild? row36653Orientation.signs box36653_9_gram318_left 0 0 0 5 (185942216481569) true = box36653_9_gram319_right := by decide +kernel

private def box36653_9_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram319_left.bind (run row36653Orientation.signs 8 0x54a1612053104210a185318081502150))).map Grid.toRows)
private def box36653_9_gram320_run0 : Option (Grid 11) := box36653_9_gram320_run0Rows.map Grid.ofRows
private theorem box36653_9_gram320_run0_eq : (box36653_9_gram319_left.bind (run row36653Orientation.signs 8 0x54a1612053104210a185318081502150)) = box36653_9_gram320_run0 := by decide +kernel

private theorem box36653_9_gram320_run : box36653_9_gram319_left.bind (run row36653Orientation.signs 8 0x54a1612053104210a185318081502150) = box36653_9_gram320_run0 :=
  box36653_9_gram320_run0_eq

private def box36653_9_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram320_run0 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram320_left : Option (Grid 11) := box36653_9_gram320_leftRows.map Grid.ofRows
private theorem box36653_9_gram320_left_eq : splitChild? row36653Orientation.signs box36653_9_gram320_run0 0 0 0 8 (85348871611685) false = box36653_9_gram320_left := by decide +kernel

private def box36653_9_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram320_run0 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram320_right : Option (Grid 11) := box36653_9_gram320_rightRows.map Grid.ofRows
private theorem box36653_9_gram320_right_eq : splitChild? row36653Orientation.signs box36653_9_gram320_run0 0 0 0 8 (85348871611685) true = box36653_9_gram320_right := by decide +kernel

private def box36653_9_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram320_left.bind (run row36653Orientation.signs 8 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram321_run0 : Option (Grid 11) := box36653_9_gram321_run0Rows.map Grid.ofRows
private theorem box36653_9_gram321_run0_eq : (box36653_9_gram320_left.bind (run row36653Orientation.signs 8 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a285618464536582408153804380318082508150)) = box36653_9_gram321_run0 := by decide +kernel

private def box36653_9_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram321_run0.bind (run row36653Orientation.signs 8 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a2856184))).map Grid.toRows)
private def box36653_9_gram321_run8 : Option (Grid 11) := box36653_9_gram321_run8Rows.map Grid.ofRows
private theorem box36653_9_gram321_run8_eq : (box36653_9_gram321_run0.bind (run row36653Orientation.signs 8 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a2856184)) = box36653_9_gram321_run8 := by decide +kernel

private def box36653_9_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram321_run8.bind (run row36653Orientation.signs 8 0x652165206120651060a46184a0836453a052a34260323261))).map Grid.toRows)
private def box36653_9_gram321_run16 : Option (Grid 11) := box36653_9_gram321_run16Rows.map Grid.ofRows
private theorem box36653_9_gram321_run16_eq : (box36653_9_gram321_run8.bind (run row36653Orientation.signs 8 0x652165206120651060a46184a0836453a052a34260323261)) = box36653_9_gram321_run16 := by decide +kernel

private def box36653_9_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram321_run16.bind (run row36653Orientation.signs 4 0x6521652061206510))).map Grid.toRows)
private def box36653_9_gram321_run24 : Option (Grid 11) := box36653_9_gram321_run24Rows.map Grid.ofRows
private theorem box36653_9_gram321_run24_eq : (box36653_9_gram321_run16.bind (run row36653Orientation.signs 4 0x6521652061206510)) = box36653_9_gram321_run24 := by decide +kernel

private theorem box36653_9_gram321_run : box36653_9_gram320_left.bind (run row36653Orientation.signs 28 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a285618464536582408153804380318082508150) = box36653_9_gram321_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a285618464536582408153804380318082508150 box36653_9_gram321_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a2856184 box36653_9_gram321_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x652165206120651060a46184a0836453a052a34260323261 box36653_9_gram321_run16_eq (box36653_9_gram321_run24_eq)))

def box36653_9_gram321 : Tree 11 := .close 28 0x652165206120651060a46184a0836453a052a3426032326142315480438032104286a685a285618464536582408153804380318082508150
private theorem box36653_9_gram321_checked : box36653_9_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram320_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram321_run (by decide +kernel)

private def box36653_9_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram320_right.bind (run row36653Orientation.signs 8 0x504240515431432153a84286a3845463645365823261824142315480438032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram322_run0 : Option (Grid 11) := box36653_9_gram322_run0Rows.map Grid.ofRows
private theorem box36653_9_gram322_run0_eq : (box36653_9_gram320_right.bind (run row36653Orientation.signs 8 0x504240515431432153a84286a3845463645365823261824142315480438032104286618464536582408153804380318082508150)) = box36653_9_gram322_run0 := by decide +kernel

private def box36653_9_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram322_run0.bind (run row36653Orientation.signs 8 0x504240515431432153a84286a38454636453658232618241423154804380321042866184))).map Grid.toRows)
private def box36653_9_gram322_run8 : Option (Grid 11) := box36653_9_gram322_run8Rows.map Grid.ofRows
private theorem box36653_9_gram322_run8_eq : (box36653_9_gram322_run0.bind (run row36653Orientation.signs 8 0x504240515431432153a84286a38454636453658232618241423154804380321042866184)) = box36653_9_gram322_run8 := by decide +kernel

private def box36653_9_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram322_run8.bind (run row36653Orientation.signs 8 0x504240515431432153a84286a384546364536582))).map Grid.toRows)
private def box36653_9_gram322_run16 : Option (Grid 11) := box36653_9_gram322_run16Rows.map Grid.ofRows
private theorem box36653_9_gram322_run16_eq : (box36653_9_gram322_run8.bind (run row36653Orientation.signs 8 0x504240515431432153a84286a384546364536582)) = box36653_9_gram322_run16 := by decide +kernel

private def box36653_9_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram322_run16.bind (run row36653Orientation.signs 2 0x50424051))).map Grid.toRows)
private def box36653_9_gram322_run24 : Option (Grid 11) := box36653_9_gram322_run24Rows.map Grid.ofRows
private theorem box36653_9_gram322_run24_eq : (box36653_9_gram322_run16.bind (run row36653Orientation.signs 2 0x50424051)) = box36653_9_gram322_run24 := by decide +kernel

private theorem box36653_9_gram322_run : box36653_9_gram320_right.bind (run row36653Orientation.signs 26 0x504240515431432153a84286a3845463645365823261824142315480438032104286618464536582408153804380318082508150) = box36653_9_gram322_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x504240515431432153a84286a3845463645365823261824142315480438032104286618464536582408153804380318082508150 box36653_9_gram322_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x504240515431432153a84286a38454636453658232618241423154804380321042866184 box36653_9_gram322_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x504240515431432153a84286a384546364536582 box36653_9_gram322_run16_eq (box36653_9_gram322_run24_eq)))

def box36653_9_gram322 : Tree 11 := .close 26 0x504240515431432153a84286a3845463645365823261824142315480438032104286618464536582408153804380318082508150
private theorem box36653_9_gram322_checked : box36653_9_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram320_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram322_run (by decide +kernel)

def box36653_9_gram320 : Tree 11 := .split 8 0x54a1612053104210a185318081502150 0 8 (85348871611685) box36653_9_gram321 box36653_9_gram322
private theorem box36653_9_gram320_checked : box36653_9_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram319_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram320_run box36653_9_gram320_left_eq box36653_9_gram320_right_eq box36653_9_gram321_checked box36653_9_gram322_checked

private def box36653_9_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram319_right.bind (run row36653Orientation.signs 8 0x61204210603253103210318081502150))).map Grid.toRows)
private def box36653_9_gram323_run0 : Option (Grid 11) := box36653_9_gram323_run0Rows.map Grid.ofRows
private theorem box36653_9_gram323_run0_eq : (box36653_9_gram319_right.bind (run row36653Orientation.signs 8 0x61204210603253103210318081502150)) = box36653_9_gram323_run0 := by decide +kernel

private theorem box36653_9_gram323_run : box36653_9_gram319_right.bind (run row36653Orientation.signs 8 0x61204210603253103210318081502150) = box36653_9_gram323_run0 :=
  box36653_9_gram323_run0_eq

private def box36653_9_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram323_run0 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram323_left : Option (Grid 11) := box36653_9_gram323_leftRows.map Grid.ofRows
private theorem box36653_9_gram323_left_eq : splitChild? row36653Orientation.signs box36653_9_gram323_run0 0 0 0 8 (85348871611685) false = box36653_9_gram323_left := by decide +kernel

private def box36653_9_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram323_run0 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram323_right : Option (Grid 11) := box36653_9_gram323_rightRows.map Grid.ofRows
private theorem box36653_9_gram323_right_eq : splitChild? row36653Orientation.signs box36653_9_gram323_run0 0 0 0 8 (85348871611685) true = box36653_9_gram323_right := by decide +kernel

private def box36653_9_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram323_left.bind (run row36653Orientation.signs 5 0x43805310408131808150))).map Grid.toRows)
private def box36653_9_gram324_run0 : Option (Grid 11) := box36653_9_gram324_run0Rows.map Grid.ofRows
private theorem box36653_9_gram324_run0_eq : (box36653_9_gram323_left.bind (run row36653Orientation.signs 5 0x43805310408131808150)) = box36653_9_gram324_run0 := by decide +kernel

private theorem box36653_9_gram324_run : box36653_9_gram323_left.bind (run row36653Orientation.signs 5 0x43805310408131808150) = box36653_9_gram324_run0 :=
  box36653_9_gram324_run0_eq

private def box36653_9_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram324_run0 0 0 5 8 (-85348871611687) false).map Grid.toRows)
private def box36653_9_gram324_left : Option (Grid 11) := box36653_9_gram324_leftRows.map Grid.ofRows
private theorem box36653_9_gram324_left_eq : splitChild? row36653Orientation.signs box36653_9_gram324_run0 0 0 5 8 (-85348871611687) false = box36653_9_gram324_left := by decide +kernel

private def box36653_9_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram324_run0 0 0 5 8 (-85348871611687) true).map Grid.toRows)
private def box36653_9_gram324_right : Option (Grid 11) := box36653_9_gram324_rightRows.map Grid.ofRows
private theorem box36653_9_gram324_right_eq : splitChild? row36653Orientation.signs box36653_9_gram324_run0 0 0 5 8 (-85348871611687) true = box36653_9_gram324_right := by decide +kernel

private def box36653_9_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram324_left.bind (run row36653Orientation.signs 8 0x42515431432154204286645365824081543142315380318082508150))).map Grid.toRows)
private def box36653_9_gram325_run0 : Option (Grid 11) := box36653_9_gram325_run0Rows.map Grid.ofRows
private theorem box36653_9_gram325_run0_eq : (box36653_9_gram324_left.bind (run row36653Orientation.signs 8 0x42515431432154204286645365824081543142315380318082508150)) = box36653_9_gram325_run0 := by decide +kernel

private def box36653_9_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram325_run0.bind (run row36653Orientation.signs 6 0x425154314321542042866453))).map Grid.toRows)
private def box36653_9_gram325_run8 : Option (Grid 11) := box36653_9_gram325_run8Rows.map Grid.ofRows
private theorem box36653_9_gram325_run8_eq : (box36653_9_gram325_run0.bind (run row36653Orientation.signs 6 0x425154314321542042866453)) = box36653_9_gram325_run8 := by decide +kernel

private theorem box36653_9_gram325_run : box36653_9_gram324_left.bind (run row36653Orientation.signs 14 0x42515431432154204286645365824081543142315380318082508150) = box36653_9_gram325_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42515431432154204286645365824081543142315380318082508150 box36653_9_gram325_run0_eq (box36653_9_gram325_run8_eq)

def box36653_9_gram325 : Tree 11 := .close 14 0x42515431432154204286645365824081543142315380318082508150
private theorem box36653_9_gram325_checked : box36653_9_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram324_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram325_run (by decide +kernel)

private def box36653_9_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram324_right.bind (run row36653Orientation.signs 8 0x324143214380321043a64286a68531656184645365824081538082508150))).map Grid.toRows)
private def box36653_9_gram326_run0 : Option (Grid 11) := box36653_9_gram326_run0Rows.map Grid.ofRows
private theorem box36653_9_gram326_run0_eq : (box36653_9_gram324_right.bind (run row36653Orientation.signs 8 0x324143214380321043a64286a68531656184645365824081538082508150)) = box36653_9_gram326_run0 := by decide +kernel

private def box36653_9_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram326_run0.bind (run row36653Orientation.signs 7 0x324143214380321043a64286a685))).map Grid.toRows)
private def box36653_9_gram326_run8 : Option (Grid 11) := box36653_9_gram326_run8Rows.map Grid.ofRows
private theorem box36653_9_gram326_run8_eq : (box36653_9_gram326_run0.bind (run row36653Orientation.signs 7 0x324143214380321043a64286a685)) = box36653_9_gram326_run8 := by decide +kernel

private theorem box36653_9_gram326_run : box36653_9_gram324_right.bind (run row36653Orientation.signs 15 0x324143214380321043a64286a68531656184645365824081538082508150) = box36653_9_gram326_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x324143214380321043a64286a68531656184645365824081538082508150 box36653_9_gram326_run0_eq (box36653_9_gram326_run8_eq)

def box36653_9_gram326 : Tree 11 := .close 15 0x324143214380321043a64286a68531656184645365824081538082508150
private theorem box36653_9_gram326_checked : box36653_9_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram324_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram326_run (by decide +kernel)

def box36653_9_gram324 : Tree 11 := .split 5 0x43805310408131808150 5 8 (-85348871611687) box36653_9_gram325 box36653_9_gram326
private theorem box36653_9_gram324_checked : box36653_9_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram323_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram324_run box36653_9_gram324_left_eq box36653_9_gram324_right_eq box36653_9_gram325_checked box36653_9_gram326_checked

private def box36653_9_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram323_right.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a3846184648340515431548053804380318082508150))).map Grid.toRows)
private def box36653_9_gram327_run0 : Option (Grid 11) := box36653_9_gram327_run0Rows.map Grid.ofRows
private theorem box36653_9_gram327_run0_eq : (box36653_9_gram323_right.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a3846184648340515431548053804380318082508150)) = box36653_9_gram327_run0 := by decide +kernel

private def box36653_9_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram327_run0.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a38461846483))).map Grid.toRows)
private def box36653_9_gram327_run8 : Option (Grid 11) := box36653_9_gram327_run8Rows.map Grid.ofRows
private theorem box36653_9_gram327_run8_eq : (box36653_9_gram327_run0.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a38461846483)) = box36653_9_gram327_run8 := by decide +kernel

private def box36653_9_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram327_run8.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321652053a842866184a354603264315431))).map Grid.toRows)
private def box36653_9_gram327_run16 : Option (Grid 11) := box36653_9_gram327_run16Rows.map Grid.ofRows
private theorem box36653_9_gram327_run16_eq : (box36653_9_gram327_run8.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321652053a842866184a354603264315431)) = box36653_9_gram327_run16 := by decide +kernel

private def box36653_9_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram327_run16.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321))).map Grid.toRows)
private def box36653_9_gram327_run24 : Option (Grid 11) := box36653_9_gram327_run24Rows.map Grid.ofRows
private theorem box36653_9_gram327_run24_eq : (box36653_9_gram327_run16.bind (run row36653Orientation.signs 8 0x6120618460844063645360524051653154314321)) = box36653_9_gram327_run24 := by decide +kernel

private def box36653_9_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram327_run24.bind (run row36653Orientation.signs 2 0x61206184))).map Grid.toRows)
private def box36653_9_gram327_run32 : Option (Grid 11) := box36653_9_gram327_run32Rows.map Grid.ofRows
private theorem box36653_9_gram327_run32_eq : (box36653_9_gram327_run24.bind (run row36653Orientation.signs 2 0x61206184)) = box36653_9_gram327_run32 := by decide +kernel

private theorem box36653_9_gram327_run : box36653_9_gram323_right.bind (run row36653Orientation.signs 34 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a3846184648340515431548053804380318082508150) = box36653_9_gram327_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a3846184648340515431548053804380318082508150 box36653_9_gram327_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a38461846483 box36653_9_gram327_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x6120618460844063645360524051653154314321652053a842866184a354603264315431 box36653_9_gram327_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x6120618460844063645360524051653154314321 box36653_9_gram327_run24_eq (box36653_9_gram327_run32_eq))))

def box36653_9_gram327 : Tree 11 := .close 34 0x6120618460844063645360524051653154314321652053a842866184a35460326431543142315380438053103210a3846184648340515431548053804380318082508150
private theorem box36653_9_gram327_checked : box36653_9_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram323_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram327_run (by decide +kernel)

def box36653_9_gram323 : Tree 11 := .split 8 0x61204210603253103210318081502150 0 8 (85348871611685) box36653_9_gram324 box36653_9_gram327
private theorem box36653_9_gram323_checked : box36653_9_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram319_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram323_run box36653_9_gram323_left_eq box36653_9_gram323_right_eq box36653_9_gram324_checked box36653_9_gram327_checked

def box36653_9_gram319 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram320 box36653_9_gram323
private theorem box36653_9_gram319_checked : box36653_9_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram318_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram319_run box36653_9_gram319_left_eq box36653_9_gram319_right_eq box36653_9_gram320_checked box36653_9_gram323_checked

private theorem box36653_9_gram328_run : box36653_9_gram318_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram318_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram318_right

private def box36653_9_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram318_right 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram328_left : Option (Grid 11) := box36653_9_gram328_leftRows.map Grid.ofRows
private theorem box36653_9_gram328_left_eq : splitChild? row36653Orientation.signs box36653_9_gram318_right 0 0 0 5 (185942216481569) false = box36653_9_gram328_left := by decide +kernel

private def box36653_9_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram318_right 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram328_right : Option (Grid 11) := box36653_9_gram328_rightRows.map Grid.ofRows
private theorem box36653_9_gram328_right_eq : splitChild? row36653Orientation.signs box36653_9_gram318_right 0 0 0 5 (185942216481569) true = box36653_9_gram328_right := by decide +kernel

private def box36653_9_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram328_left.bind (run row36653Orientation.signs 6 0x531040814251318081502150))).map Grid.toRows)
private def box36653_9_gram329_run0 : Option (Grid 11) := box36653_9_gram329_run0Rows.map Grid.ofRows
private theorem box36653_9_gram329_run0_eq : (box36653_9_gram328_left.bind (run row36653Orientation.signs 6 0x531040814251318081502150)) = box36653_9_gram329_run0 := by decide +kernel

private theorem box36653_9_gram329_run : box36653_9_gram328_left.bind (run row36653Orientation.signs 6 0x531040814251318081502150) = box36653_9_gram329_run0 :=
  box36653_9_gram329_run0_eq

private def box36653_9_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram329_run0 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram329_left : Option (Grid 11) := box36653_9_gram329_leftRows.map Grid.ofRows
private theorem box36653_9_gram329_left_eq : splitChild? row36653Orientation.signs box36653_9_gram329_run0 0 0 0 8 (85348871611685) false = box36653_9_gram329_left := by decide +kernel

private def box36653_9_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram329_run0 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram329_right : Option (Grid 11) := box36653_9_gram329_rightRows.map Grid.ofRows
private theorem box36653_9_gram329_right_eq : splitChild? row36653Orientation.signs box36653_9_gram329_run0 0 0 0 8 (85348871611685) true = box36653_9_gram329_right := by decide +kernel

private def box36653_9_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram329_left.bind (run row36653Orientation.signs 8 0x32613241423143214380612032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram330_run0 : Option (Grid 11) := box36653_9_gram330_run0Rows.map Grid.ofRows
private theorem box36653_9_gram330_run0_eq : (box36653_9_gram329_left.bind (run row36653Orientation.signs 8 0x32613241423143214380612032104286618464536582408153804380318082508150)) = box36653_9_gram330_run0 := by decide +kernel

private def box36653_9_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram330_run0.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184))).map Grid.toRows)
private def box36653_9_gram330_run8 : Option (Grid 11) := box36653_9_gram330_run8Rows.map Grid.ofRows
private theorem box36653_9_gram330_run8_eq : (box36653_9_gram330_run0.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184)) = box36653_9_gram330_run8 := by decide +kernel

private def box36653_9_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram330_run8.bind (run row36653Orientation.signs 1 0x3261))).map Grid.toRows)
private def box36653_9_gram330_run16 : Option (Grid 11) := box36653_9_gram330_run16Rows.map Grid.ofRows
private theorem box36653_9_gram330_run16_eq : (box36653_9_gram330_run8.bind (run row36653Orientation.signs 1 0x3261)) = box36653_9_gram330_run16 := by decide +kernel

private theorem box36653_9_gram330_run : box36653_9_gram329_left.bind (run row36653Orientation.signs 17 0x32613241423143214380612032104286618464536582408153804380318082508150) = box36653_9_gram330_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32613241423143214380612032104286618464536582408153804380318082508150 box36653_9_gram330_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x326132414231432143806120321042866184 box36653_9_gram330_run8_eq (box36653_9_gram330_run16_eq))

def box36653_9_gram330 : Tree 11 := .close 17 0x32613241423143214380612032104286618464536582408153804380318082508150
private theorem box36653_9_gram330_checked : box36653_9_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram329_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram330_run (by decide +kernel)

private def box36653_9_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram329_right.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram331_run0 : Option (Grid 11) := box36653_9_gram331_run0Rows.map Grid.ofRows
private theorem box36653_9_gram331_run0_eq : (box36653_9_gram329_right.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150)) = box36653_9_gram331_run0 := by decide +kernel

private def box36653_9_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram331_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286))).map Grid.toRows)
private def box36653_9_gram331_run8 : Option (Grid 11) := box36653_9_gram331_run8Rows.map Grid.ofRows
private theorem box36653_9_gram331_run8_eq : (box36653_9_gram331_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286)) = box36653_9_gram331_run8 := by decide +kernel

private theorem box36653_9_gram331_run : box36653_9_gram329_right.bind (run row36653Orientation.signs 14 0x32414321438032403210428664536582408153804380318082508150) = box36653_9_gram331_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32414321438032403210428664536582408153804380318082508150 box36653_9_gram331_run0_eq (box36653_9_gram331_run8_eq)

def box36653_9_gram331 : Tree 11 := .close 14 0x32414321438032403210428664536582408153804380318082508150
private theorem box36653_9_gram331_checked : box36653_9_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram329_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram331_run (by decide +kernel)

def box36653_9_gram329 : Tree 11 := .split 6 0x531040814251318081502150 0 8 (85348871611685) box36653_9_gram330 box36653_9_gram331
private theorem box36653_9_gram329_checked : box36653_9_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram328_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram329_run box36653_9_gram329_left_eq box36653_9_gram329_right_eq box36653_9_gram330_checked box36653_9_gram331_checked

private def box36653_9_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram328_right.bind (run row36653Orientation.signs 5 0x53104210318081502150))).map Grid.toRows)
private def box36653_9_gram332_run0 : Option (Grid 11) := box36653_9_gram332_run0Rows.map Grid.ofRows
private theorem box36653_9_gram332_run0_eq : (box36653_9_gram328_right.bind (run row36653Orientation.signs 5 0x53104210318081502150)) = box36653_9_gram332_run0 := by decide +kernel

private theorem box36653_9_gram332_run : box36653_9_gram328_right.bind (run row36653Orientation.signs 5 0x53104210318081502150) = box36653_9_gram332_run0 :=
  box36653_9_gram332_run0_eq

private def box36653_9_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram332_run0 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram332_left : Option (Grid 11) := box36653_9_gram332_leftRows.map Grid.ofRows
private theorem box36653_9_gram332_left_eq : splitChild? row36653Orientation.signs box36653_9_gram332_run0 0 0 0 8 (85348871611685) false = box36653_9_gram332_left := by decide +kernel

private def box36653_9_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram332_run0 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram332_right : Option (Grid 11) := box36653_9_gram332_rightRows.map Grid.ofRows
private theorem box36653_9_gram332_right_eq : splitChild? row36653Orientation.signs box36653_9_gram332_run0 0 0 0 8 (85348871611685) true = box36653_9_gram332_right := by decide +kernel

private def box36653_9_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram332_left.bind (run row36653Orientation.signs 8 0x4321312032104286645331423261423143806120421032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram333_run0 : Option (Grid 11) := box36653_9_gram333_run0Rows.map Grid.ofRows
private theorem box36653_9_gram333_run0_eq : (box36653_9_gram332_left.bind (run row36653Orientation.signs 8 0x4321312032104286645331423261423143806120421032104286618464536582408153804380318082508150)) = box36653_9_gram333_run0 := by decide +kernel

private def box36653_9_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram333_run0.bind (run row36653Orientation.signs 8 0x43213120321042866453314232614231438061204210321042866184))).map Grid.toRows)
private def box36653_9_gram333_run8 : Option (Grid 11) := box36653_9_gram333_run8Rows.map Grid.ofRows
private theorem box36653_9_gram333_run8_eq : (box36653_9_gram333_run0.bind (run row36653Orientation.signs 8 0x43213120321042866453314232614231438061204210321042866184)) = box36653_9_gram333_run8 := by decide +kernel

private def box36653_9_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram333_run8.bind (run row36653Orientation.signs 6 0x432131203210428664533142))).map Grid.toRows)
private def box36653_9_gram333_run16 : Option (Grid 11) := box36653_9_gram333_run16Rows.map Grid.ofRows
private theorem box36653_9_gram333_run16_eq : (box36653_9_gram333_run8.bind (run row36653Orientation.signs 6 0x432131203210428664533142)) = box36653_9_gram333_run16 := by decide +kernel

private theorem box36653_9_gram333_run : box36653_9_gram332_left.bind (run row36653Orientation.signs 22 0x4321312032104286645331423261423143806120421032104286618464536582408153804380318082508150) = box36653_9_gram333_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4321312032104286645331423261423143806120421032104286618464536582408153804380318082508150 box36653_9_gram333_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x43213120321042866453314232614231438061204210321042866184 box36653_9_gram333_run8_eq (box36653_9_gram333_run16_eq))

def box36653_9_gram333 : Tree 11 := .close 22 0x4321312032104286645331423261423143806120421032104286618464536582408153804380318082508150
private theorem box36653_9_gram333_checked : box36653_9_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram332_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram333_run (by decide +kernel)

private def box36653_9_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram332_right.bind (run row36653Orientation.signs 8 0x43213120321042863165618464536582615282413241423143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram334_run0 : Option (Grid 11) := box36653_9_gram334_run0Rows.map Grid.ofRows
private theorem box36653_9_gram334_run0_eq : (box36653_9_gram332_right.bind (run row36653Orientation.signs 8 0x43213120321042863165618464536582615282413241423143803210428664536582408153804380318082508150)) = box36653_9_gram334_run0 := by decide +kernel

private def box36653_9_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram334_run0.bind (run row36653Orientation.signs 8 0x432131203210428631656184645365826152824132414231438032104286))).map Grid.toRows)
private def box36653_9_gram334_run8 : Option (Grid 11) := box36653_9_gram334_run8Rows.map Grid.ofRows
private theorem box36653_9_gram334_run8_eq : (box36653_9_gram334_run0.bind (run row36653Orientation.signs 8 0x432131203210428631656184645365826152824132414231438032104286)) = box36653_9_gram334_run8 := by decide +kernel

private def box36653_9_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram334_run8.bind (run row36653Orientation.signs 7 0x4321312032104286316561846453))).map Grid.toRows)
private def box36653_9_gram334_run16 : Option (Grid 11) := box36653_9_gram334_run16Rows.map Grid.ofRows
private theorem box36653_9_gram334_run16_eq : (box36653_9_gram334_run8.bind (run row36653Orientation.signs 7 0x4321312032104286316561846453)) = box36653_9_gram334_run16 := by decide +kernel

private theorem box36653_9_gram334_run : box36653_9_gram332_right.bind (run row36653Orientation.signs 23 0x43213120321042863165618464536582615282413241423143803210428664536582408153804380318082508150) = box36653_9_gram334_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x43213120321042863165618464536582615282413241423143803210428664536582408153804380318082508150 box36653_9_gram334_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x432131203210428631656184645365826152824132414231438032104286 box36653_9_gram334_run8_eq (box36653_9_gram334_run16_eq))

def box36653_9_gram334 : Tree 11 := .close 23 0x43213120321042863165618464536582615282413241423143803210428664536582408153804380318082508150
private theorem box36653_9_gram334_checked : box36653_9_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram332_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram334_run (by decide +kernel)

def box36653_9_gram332 : Tree 11 := .split 5 0x53104210318081502150 0 8 (85348871611685) box36653_9_gram333 box36653_9_gram334
private theorem box36653_9_gram332_checked : box36653_9_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram328_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram332_run box36653_9_gram332_left_eq box36653_9_gram332_right_eq box36653_9_gram333_checked box36653_9_gram334_checked

def box36653_9_gram328 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram329 box36653_9_gram332
private theorem box36653_9_gram328_checked : box36653_9_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram318_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram328_run box36653_9_gram328_left_eq box36653_9_gram328_right_eq box36653_9_gram329_checked box36653_9_gram332_checked

def box36653_9_gram318 : Tree 11 := .split 0 0x0 5 8 (-72774703502951) box36653_9_gram319 box36653_9_gram328
private theorem box36653_9_gram318_checked : box36653_9_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram308_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram318_run box36653_9_gram318_left_eq box36653_9_gram318_right_eq box36653_9_gram319_checked box36653_9_gram328_checked

def box36653_9_gram308 : Tree 11 := .split 0 0x0 0 8 (72774703502950) box36653_9_gram309 box36653_9_gram318
private theorem box36653_9_gram308_checked : box36653_9_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram294_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram308_run box36653_9_gram308_left_eq box36653_9_gram308_right_eq box36653_9_gram309_checked box36653_9_gram318_checked

def box36653_9_gram294 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram295 box36653_9_gram308
private theorem box36653_9_gram294_checked : box36653_9_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram282_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram294_run box36653_9_gram294_left_eq box36653_9_gram294_right_eq box36653_9_gram295_checked box36653_9_gram308_checked

def box36653_9_gram282 : Tree 11 := .split 0 0x0 0 8 (47626367285479) box36653_9_gram283 box36653_9_gram294
theorem box36653_9_gram282_checked : box36653_9_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram282_run box36653_9_gram282_left_eq box36653_9_gram282_right_eq box36653_9_gram283_checked box36653_9_gram294_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
