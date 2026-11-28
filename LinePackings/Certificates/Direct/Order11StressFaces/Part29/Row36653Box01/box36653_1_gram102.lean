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
private theorem box36653_1_gram102_run : box36653_1_gram101_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram101_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram101_left

private def box36653_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram101_left 0 0 0 5 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram102_left : Option (Grid 11) := box36653_1_gram102_leftRows.map Grid.ofRows
private theorem box36653_1_gram102_left_eq : splitChild? row36653Orientation.signs box36653_1_gram101_left 0 0 0 5 (143241407212878) false = box36653_1_gram102_left := by decide +kernel

private def box36653_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram101_left 0 0 0 5 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram102_right : Option (Grid 11) := box36653_1_gram102_rightRows.map Grid.ofRows
private theorem box36653_1_gram102_right_eq : splitChild? row36653Orientation.signs box36653_1_gram101_left 0 0 0 5 (143241407212878) true = box36653_1_gram102_right := by decide +kernel

private def box36653_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram102_left.bind (run row36653Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box36653_1_gram103_run0 : Option (Grid 11) := box36653_1_gram103_run0Rows.map Grid.ofRows
private theorem box36653_1_gram103_run0_eq : (box36653_1_gram102_left.bind (run row36653Orientation.signs 2 0xa0512150)) = box36653_1_gram103_run0 := by decide +kernel

private theorem box36653_1_gram103_run : box36653_1_gram102_left.bind (run row36653Orientation.signs 2 0xa0512150) = box36653_1_gram103_run0 :=
  box36653_1_gram103_run0_eq

private def box36653_1_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram103_run0 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram103_left : Option (Grid 11) := box36653_1_gram103_leftRows.map Grid.ofRows
private theorem box36653_1_gram103_left_eq : splitChild? row36653Orientation.signs box36653_1_gram103_run0 0 0 0 8 (39569293513950) false = box36653_1_gram103_left := by decide +kernel

private def box36653_1_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram103_run0 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram103_right : Option (Grid 11) := box36653_1_gram103_rightRows.map Grid.ofRows
private theorem box36653_1_gram103_right_eq : splitChild? row36653Orientation.signs box36653_1_gram103_run0 0 0 0 8 (39569293513950) true = box36653_1_gram103_right := by decide +kernel

private def box36653_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram103_left.bind (run row36653Orientation.signs 4 0x5310a08360833180))).map Grid.toRows)
private def box36653_1_gram104_run0 : Option (Grid 11) := box36653_1_gram104_run0Rows.map Grid.ofRows
private theorem box36653_1_gram104_run0_eq : (box36653_1_gram103_left.bind (run row36653Orientation.signs 4 0x5310a08360833180)) = box36653_1_gram104_run0 := by decide +kernel

private theorem box36653_1_gram104_run : box36653_1_gram103_left.bind (run row36653Orientation.signs 4 0x5310a08360833180) = box36653_1_gram104_run0 :=
  box36653_1_gram104_run0_eq

private def box36653_1_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram104_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram104_left : Option (Grid 11) := box36653_1_gram104_leftRows.map Grid.ofRows
private theorem box36653_1_gram104_left_eq : splitChild? row36653Orientation.signs box36653_1_gram104_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram104_left := by decide +kernel

private def box36653_1_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram104_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram104_right : Option (Grid 11) := box36653_1_gram104_rightRows.map Grid.ofRows
private theorem box36653_1_gram104_right_eq : splitChild? row36653Orientation.signs box36653_1_gram104_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram104_right := by decide +kernel

private def box36653_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram104_left.bind (run row36653Orientation.signs 8 0x635232606350653053a8a365a6806580638053606520a685605265a853a8))).map Grid.toRows)
private def box36653_1_gram105_run0 : Option (Grid 11) := box36653_1_gram105_run0Rows.map Grid.ofRows
private theorem box36653_1_gram105_run0_eq : (box36653_1_gram104_left.bind (run row36653Orientation.signs 8 0x635232606350653053a8a365a6806580638053606520a685605265a853a8)) = box36653_1_gram105_run0 := by decide +kernel

private def box36653_1_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram105_run0.bind (run row36653Orientation.signs 7 0x635232606350653053a8a365a680))).map Grid.toRows)
private def box36653_1_gram105_run8 : Option (Grid 11) := box36653_1_gram105_run8Rows.map Grid.ofRows
private theorem box36653_1_gram105_run8_eq : (box36653_1_gram105_run0.bind (run row36653Orientation.signs 7 0x635232606350653053a8a365a680)) = box36653_1_gram105_run8 := by decide +kernel

private theorem box36653_1_gram105_run : box36653_1_gram104_left.bind (run row36653Orientation.signs 15 0x635232606350653053a8a365a6806580638053606520a685605265a853a8) = box36653_1_gram105_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x635232606350653053a8a365a6806580638053606520a685605265a853a8 box36653_1_gram105_run0_eq (box36653_1_gram105_run8_eq)

def box36653_1_gram105 : Tree 11 := .close 15 0x635232606350653053a8a365a6806580638053606520a685605265a853a8
private theorem box36653_1_gram105_checked : box36653_1_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram104_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram105_run (by decide +kernel)

private def box36653_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram104_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_1_gram106_run0 : Option (Grid 11) := box36653_1_gram106_run0Rows.map Grid.ofRows
private theorem box36653_1_gram106_run0_eq : (box36653_1_gram104_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_1_gram106_run0 := by decide +kernel

private theorem box36653_1_gram106_run : box36653_1_gram104_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_1_gram106_run0 :=
  box36653_1_gram106_run0_eq

private def box36653_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram106_run0 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram106_left : Option (Grid 11) := box36653_1_gram106_leftRows.map Grid.ofRows
private theorem box36653_1_gram106_left_eq : splitChild? row36653Orientation.signs box36653_1_gram106_run0 0 0 0 5 (117323378788146) false = box36653_1_gram106_left := by decide +kernel

private def box36653_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram106_run0 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram106_right : Option (Grid 11) := box36653_1_gram106_rightRows.map Grid.ofRows
private theorem box36653_1_gram106_right_eq : splitChild? row36653Orientation.signs box36653_1_gram106_run0 0 0 0 5 (117323378788146) true = box36653_1_gram106_right := by decide +kernel

private def box36653_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram106_left.bind (run row36653Orientation.signs 8 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a380652053203210a0856085a052318081502150))).map Grid.toRows)
private def box36653_1_gram107_run0 : Option (Grid 11) := box36653_1_gram107_run0Rows.map Grid.ofRows
private theorem box36653_1_gram107_run0_eq : (box36653_1_gram106_left.bind (run row36653Orientation.signs 8 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a380652053203210a0856085a052318081502150)) = box36653_1_gram107_run0 := by decide +kernel

private def box36653_1_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram107_run0.bind (run row36653Orientation.signs 8 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a3806520))).map Grid.toRows)
private def box36653_1_gram107_run8 : Option (Grid 11) := box36653_1_gram107_run8Rows.map Grid.ofRows
private theorem box36653_1_gram107_run8_eq : (box36653_1_gram107_run0.bind (run row36653Orientation.signs 8 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a3806520)) = box36653_1_gram107_run8 := by decide +kernel

private def box36653_1_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram107_run8.bind (run row36653Orientation.signs 8 0xa1656184a164653264516120321054a653a6a6856184605331526532))).map Grid.toRows)
private def box36653_1_gram107_run16 : Option (Grid 11) := box36653_1_gram107_run16Rows.map Grid.ofRows
private theorem box36653_1_gram107_run16_eq : (box36653_1_gram107_run8.bind (run row36653Orientation.signs 8 0xa1656184a164653264516120321054a653a6a6856184605331526532)) = box36653_1_gram107_run16 := by decide +kernel

private def box36653_1_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram107_run16.bind (run row36653Orientation.signs 6 0xa1656184a164653264516120))).map Grid.toRows)
private def box36653_1_gram107_run24 : Option (Grid 11) := box36653_1_gram107_run24Rows.map Grid.ofRows
private theorem box36653_1_gram107_run24_eq : (box36653_1_gram107_run16.bind (run row36653Orientation.signs 6 0xa1656184a164653264516120)) = box36653_1_gram107_run24 := by decide +kernel

private theorem box36653_1_gram107_run : box36653_1_gram106_left.bind (run row36653Orientation.signs 30 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a380652053203210a0856085a052318081502150) = box36653_1_gram107_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a380652053203210a0856085a052318081502150 box36653_1_gram107_run0_eq (run_from_eq row36653Orientation.signs 8 14 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a3806520 box36653_1_gram107_run8_eq (run_from_eq row36653Orientation.signs 8 6 0xa1656184a164653264516120321054a653a6a6856184605331526532 box36653_1_gram107_run16_eq (box36653_1_gram107_run24_eq)))

def box36653_1_gram107 : Tree 11 := .close 30 0xa1656184a164653264516120321054a653a6a68561846053315265326032325064a853a8a6856532a380652053203210a0856085a052318081502150
private theorem box36653_1_gram107_checked : box36653_1_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram106_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram107_run (by decide +kernel)

private def box36653_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram106_right.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a68565828250531082103210318081502150))).map Grid.toRows)
private def box36653_1_gram108_run0 : Option (Grid 11) := box36653_1_gram108_run0Rows.map Grid.ofRows
private theorem box36653_1_gram108_run0_eq : (box36653_1_gram106_right.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a68565828250531082103210318081502150)) = box36653_1_gram108_run0 := by decide +kernel

private def box36653_1_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram108_run0.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a685))).map Grid.toRows)
private def box36653_1_gram108_run8 : Option (Grid 11) := box36653_1_gram108_run8Rows.map Grid.ofRows
private theorem box36653_1_gram108_run8_eq : (box36653_1_gram108_run0.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a685)) = box36653_1_gram108_run8 := by decide +kernel

private def box36653_1_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram108_run8.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a3656532))).map Grid.toRows)
private def box36653_1_gram108_run16 : Option (Grid 11) := box36653_1_gram108_run16Rows.map Grid.ofRows
private theorem box36653_1_gram108_run16_eq : (box36653_1_gram108_run8.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a3656532)) = box36653_1_gram108_run16 := by decide +kernel

private def box36653_1_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram108_run16.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a6856184))).map Grid.toRows)
private def box36653_1_gram108_run24 : Option (Grid 11) := box36653_1_gram108_run24Rows.map Grid.ofRows
private theorem box36653_1_gram108_run24_eq : (box36653_1_gram108_run16.bind (run row36653Orientation.signs 8 0x42104286408660846032645140513250612054a653a6a6856184)) = box36653_1_gram108_run24 := by decide +kernel

private def box36653_1_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram108_run24.bind (run row36653Orientation.signs 5 0x42104286408660846032))).map Grid.toRows)
private def box36653_1_gram108_run32 : Option (Grid 11) := box36653_1_gram108_run32Rows.map Grid.ofRows
private theorem box36653_1_gram108_run32_eq : (box36653_1_gram108_run24.bind (run row36653Orientation.signs 5 0x42104286408660846032)) = box36653_1_gram108_run32 := by decide +kernel

private theorem box36653_1_gram108_run : box36653_1_gram106_right.bind (run row36653Orientation.signs 37 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a68565828250531082103210318081502150) = box36653_1_gram108_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a68565828250531082103210318081502150 box36653_1_gram108_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a685 box36653_1_gram108_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a3656532 box36653_1_gram108_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x42104286408660846032645140513250612054a653a6a6856184 box36653_1_gram108_run24_eq (box36653_1_gram108_run32_eq))))

def box36653_1_gram108 : Tree 11 := .close 37 0x42104286408660846032645140513250612054a653a6a68561846453605360526532325053a8a365653253a854a1a380a180a085a052a286a68565828250531082103210318081502150
private theorem box36653_1_gram108_checked : box36653_1_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram106_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram108_run (by decide +kernel)

def box36653_1_gram106 : Tree 11 := .split 2 0x53a8a285 0 5 (117323378788146) box36653_1_gram107 box36653_1_gram108
private theorem box36653_1_gram106_checked : box36653_1_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram104_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram106_run box36653_1_gram106_left_eq box36653_1_gram106_right_eq box36653_1_gram107_checked box36653_1_gram108_checked

def box36653_1_gram104 : Tree 11 := .split 4 0x5310a08360833180 5 8 (-143241407212878) box36653_1_gram105 box36653_1_gram106
private theorem box36653_1_gram104_checked : box36653_1_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram103_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram104_run box36653_1_gram104_left_eq box36653_1_gram104_right_eq box36653_1_gram105_checked box36653_1_gram106_checked

private theorem box36653_1_gram109_run : box36653_1_gram103_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram103_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram103_right

private def box36653_1_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram103_right 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram109_left : Option (Grid 11) := box36653_1_gram109_leftRows.map Grid.ofRows
private theorem box36653_1_gram109_left_eq : splitChild? row36653Orientation.signs box36653_1_gram103_right 0 0 5 8 (-143241407212878) false = box36653_1_gram109_left := by decide +kernel

private def box36653_1_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram103_right 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram109_right : Option (Grid 11) := box36653_1_gram109_rightRows.map Grid.ofRows
private theorem box36653_1_gram109_right_eq : splitChild? row36653Orientation.signs box36653_1_gram103_right 0 0 5 8 (-143241407212878) true = box36653_1_gram109_right := by decide +kernel

private def box36653_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram109_left.bind (run row36653Orientation.signs 8 0x64a053a8a083a360a083a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_1_gram110_run0 : Option (Grid 11) := box36653_1_gram110_run0Rows.map Grid.ofRows
private theorem box36653_1_gram110_run0_eq : (box36653_1_gram109_left.bind (run row36653Orientation.signs 8 0x64a053a8a083a360a083a052a685a2856052821065a881a5)) = box36653_1_gram110_run0 := by decide +kernel

private def box36653_1_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram110_run0.bind (run row36653Orientation.signs 4 0x64a053a8a083a360))).map Grid.toRows)
private def box36653_1_gram110_run8 : Option (Grid 11) := box36653_1_gram110_run8Rows.map Grid.ofRows
private theorem box36653_1_gram110_run8_eq : (box36653_1_gram110_run0.bind (run row36653Orientation.signs 4 0x64a053a8a083a360)) = box36653_1_gram110_run8 := by decide +kernel

private theorem box36653_1_gram110_run : box36653_1_gram109_left.bind (run row36653Orientation.signs 12 0x64a053a8a083a360a083a052a685a2856052821065a881a5) = box36653_1_gram110_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x64a053a8a083a360a083a052a685a2856052821065a881a5 box36653_1_gram110_run0_eq (box36653_1_gram110_run8_eq)

private def box36653_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram110_run8 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram110_left : Option (Grid 11) := box36653_1_gram110_leftRows.map Grid.ofRows
private theorem box36653_1_gram110_left_eq : splitChild? row36653Orientation.signs box36653_1_gram110_run8 0 0 0 5 (117323378788146) false = box36653_1_gram110_left := by decide +kernel

private def box36653_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram110_run8 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram110_right : Option (Grid 11) := box36653_1_gram110_rightRows.map Grid.ofRows
private theorem box36653_1_gram110_right_eq : splitChild? row36653Orientation.signs box36653_1_gram110_run8 0 0 0 5 (117323378788146) true = box36653_1_gram110_right := by decide +kernel

private def box36653_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram110_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a05260526530))).map Grid.toRows)
private def box36653_1_gram111_run0 : Option (Grid 11) := box36653_1_gram111_run0Rows.map Grid.ofRows
private theorem box36653_1_gram111_run0_eq : (box36653_1_gram110_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a05260526530)) = box36653_1_gram111_run0 := by decide +kernel

private theorem box36653_1_gram111_run : box36653_1_gram110_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a05260526530) = box36653_1_gram111_run0 :=
  box36653_1_gram111_run0_eq

def box36653_1_gram111 : Tree 11 := .close 8 0xa054a083a36054104086a05260526530
private theorem box36653_1_gram111_checked : box36653_1_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram110_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram111_run (by decide +kernel)

private def box36653_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram110_right.bind (run row36653Orientation.signs 8 0x6054605265425041654054104210408664a06520605240512150))).map Grid.toRows)
private def box36653_1_gram112_run0 : Option (Grid 11) := box36653_1_gram112_run0Rows.map Grid.ofRows
private theorem box36653_1_gram112_run0_eq : (box36653_1_gram110_right.bind (run row36653Orientation.signs 8 0x6054605265425041654054104210408664a06520605240512150)) = box36653_1_gram112_run0 := by decide +kernel

private def box36653_1_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram112_run0.bind (run row36653Orientation.signs 5 0x60546052654250416540))).map Grid.toRows)
private def box36653_1_gram112_run8 : Option (Grid 11) := box36653_1_gram112_run8Rows.map Grid.ofRows
private theorem box36653_1_gram112_run8_eq : (box36653_1_gram112_run0.bind (run row36653Orientation.signs 5 0x60546052654250416540)) = box36653_1_gram112_run8 := by decide +kernel

private theorem box36653_1_gram112_run : box36653_1_gram110_right.bind (run row36653Orientation.signs 13 0x6054605265425041654054104210408664a06520605240512150) = box36653_1_gram112_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6054605265425041654054104210408664a06520605240512150 box36653_1_gram112_run0_eq (box36653_1_gram112_run8_eq)

def box36653_1_gram112 : Tree 11 := .close 13 0x6054605265425041654054104210408664a06520605240512150
private theorem box36653_1_gram112_checked : box36653_1_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram110_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram112_run (by decide +kernel)

def box36653_1_gram110 : Tree 11 := .split 12 0x64a053a8a083a360a083a052a685a2856052821065a881a5 0 5 (117323378788146) box36653_1_gram111 box36653_1_gram112
private theorem box36653_1_gram110_checked : box36653_1_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram109_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram110_run box36653_1_gram110_left_eq box36653_1_gram110_right_eq box36653_1_gram111_checked box36653_1_gram112_checked

private def box36653_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram109_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_1_gram113_run0 : Option (Grid 11) := box36653_1_gram113_run0Rows.map Grid.ofRows
private theorem box36653_1_gram113_run0_eq : (box36653_1_gram109_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_1_gram113_run0 := by decide +kernel

private theorem box36653_1_gram113_run : box36653_1_gram109_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_1_gram113_run0 :=
  box36653_1_gram113_run0_eq

private def box36653_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram113_run0 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram113_left : Option (Grid 11) := box36653_1_gram113_leftRows.map Grid.ofRows
private theorem box36653_1_gram113_left_eq : splitChild? row36653Orientation.signs box36653_1_gram113_run0 0 0 0 5 (117323378788146) false = box36653_1_gram113_left := by decide +kernel

private def box36653_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram113_run0 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram113_right : Option (Grid 11) := box36653_1_gram113_rightRows.map Grid.ofRows
private theorem box36653_1_gram113_right_eq : splitChild? row36653Orientation.signs box36653_1_gram113_run0 0 0 0 5 (117323378788146) true = box36653_1_gram113_right := by decide +kernel

private def box36653_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram113_left.bind (run row36653Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box36653_1_gram114_run0 : Option (Grid 11) := box36653_1_gram114_run0Rows.map Grid.ofRows
private theorem box36653_1_gram114_run0_eq : (box36653_1_gram113_left.bind (run row36653Orientation.signs 2 0xa0522150)) = box36653_1_gram114_run0 := by decide +kernel

private theorem box36653_1_gram114_run : box36653_1_gram113_left.bind (run row36653Orientation.signs 2 0xa0522150) = box36653_1_gram114_run0 :=
  box36653_1_gram114_run0_eq

private def box36653_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram114_run0 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram114_left : Option (Grid 11) := box36653_1_gram114_leftRows.map Grid.ofRows
private theorem box36653_1_gram114_left_eq : splitChild? row36653Orientation.signs box36653_1_gram114_run0 0 0 0 8 (65487321938682) false = box36653_1_gram114_left := by decide +kernel

private def box36653_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram114_run0 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram114_right : Option (Grid 11) := box36653_1_gram114_rightRows.map Grid.ofRows
private theorem box36653_1_gram114_right_eq : splitChild? row36653Orientation.signs box36653_1_gram114_run0 0 0 0 8 (65487321938682) true = box36653_1_gram114_right := by decide +kernel

private def box36653_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram114_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram115_run0 : Option (Grid 11) := box36653_1_gram115_run0Rows.map Grid.ofRows
private theorem box36653_1_gram115_run0_eq : (box36653_1_gram114_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram115_run0 := by decide +kernel

private theorem box36653_1_gram115_run : box36653_1_gram114_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram115_run0 :=
  box36653_1_gram115_run0_eq

private def box36653_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram115_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram115_left : Option (Grid 11) := box36653_1_gram115_leftRows.map Grid.ofRows
private theorem box36653_1_gram115_left_eq : splitChild? row36653Orientation.signs box36653_1_gram115_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram115_left := by decide +kernel

private def box36653_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram115_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram115_right : Option (Grid 11) := box36653_1_gram115_rightRows.map Grid.ofRows
private theorem box36653_1_gram115_right_eq : splitChild? row36653Orientation.signs box36653_1_gram115_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram115_right := by decide +kernel

private def box36653_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram115_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_1_gram116_run0 : Option (Grid 11) := box36653_1_gram116_run0Rows.map Grid.ofRows
private theorem box36653_1_gram116_run0_eq : (box36653_1_gram115_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_1_gram116_run0 := by decide +kernel

private theorem box36653_1_gram116_run : box36653_1_gram115_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_1_gram116_run0 :=
  box36653_1_gram116_run0_eq

def box36653_1_gram116 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_1_gram116_checked : box36653_1_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram115_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram116_run (by decide +kernel)

private def box36653_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram115_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_1_gram117_run0 : Option (Grid 11) := box36653_1_gram117_run0Rows.map Grid.ofRows
private theorem box36653_1_gram117_run0_eq : (box36653_1_gram115_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_1_gram117_run0 := by decide +kernel

private theorem box36653_1_gram117_run : box36653_1_gram115_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_1_gram117_run0 :=
  box36653_1_gram117_run0_eq

def box36653_1_gram117 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_1_gram117_checked : box36653_1_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram115_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram117_run (by decide +kernel)

def box36653_1_gram115 : Tree 11 := .split 1 0xa083 5 8 (-117323378788146) box36653_1_gram116 box36653_1_gram117
private theorem box36653_1_gram115_checked : box36653_1_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram114_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram115_run box36653_1_gram115_left_eq box36653_1_gram115_right_eq box36653_1_gram116_checked box36653_1_gram117_checked

private def box36653_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram114_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150))).map Grid.toRows)
private def box36653_1_gram118_run0 : Option (Grid 11) := box36653_1_gram118_run0Rows.map Grid.ofRows
private theorem box36653_1_gram118_run0_eq : (box36653_1_gram114_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150)) = box36653_1_gram118_run0 := by decide +kernel

private theorem box36653_1_gram118_run : box36653_1_gram114_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150) = box36653_1_gram118_run0 :=
  box36653_1_gram118_run0_eq

private def box36653_1_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram118_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram118_left : Option (Grid 11) := box36653_1_gram118_leftRows.map Grid.ofRows
private theorem box36653_1_gram118_left_eq : splitChild? row36653Orientation.signs box36653_1_gram118_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram118_left := by decide +kernel

private def box36653_1_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram118_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram118_right : Option (Grid 11) := box36653_1_gram118_rightRows.map Grid.ofRows
private theorem box36653_1_gram118_right_eq : splitChild? row36653Orientation.signs box36653_1_gram118_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram118_right := by decide +kernel

private def box36653_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram118_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_1_gram119_run0 : Option (Grid 11) := box36653_1_gram119_run0Rows.map Grid.ofRows
private theorem box36653_1_gram119_run0_eq : (box36653_1_gram118_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_1_gram119_run0 := by decide +kernel

private theorem box36653_1_gram119_run : box36653_1_gram118_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_1_gram119_run0 :=
  box36653_1_gram119_run0_eq

def box36653_1_gram119 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_1_gram119_checked : box36653_1_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram118_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram119_run (by decide +kernel)

private def box36653_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram118_right.bind (run row36653Orientation.signs 7 0xa38663a5a685a385658253808250))).map Grid.toRows)
private def box36653_1_gram120_run0 : Option (Grid 11) := box36653_1_gram120_run0Rows.map Grid.ofRows
private theorem box36653_1_gram120_run0_eq : (box36653_1_gram118_right.bind (run row36653Orientation.signs 7 0xa38663a5a685a385658253808250)) = box36653_1_gram120_run0 := by decide +kernel

private theorem box36653_1_gram120_run : box36653_1_gram118_right.bind (run row36653Orientation.signs 7 0xa38663a5a685a385658253808250) = box36653_1_gram120_run0 :=
  box36653_1_gram120_run0_eq

def box36653_1_gram120 : Tree 11 := .close 7 0xa38663a5a685a385658253808250
private theorem box36653_1_gram120_checked : box36653_1_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram118_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram120_run (by decide +kernel)

def box36653_1_gram118 : Tree 11 := .split 5 0x53108210a08331808150 5 8 (-117323378788146) box36653_1_gram119 box36653_1_gram120
private theorem box36653_1_gram118_checked : box36653_1_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram114_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram118_run box36653_1_gram118_left_eq box36653_1_gram118_right_eq box36653_1_gram119_checked box36653_1_gram120_checked

def box36653_1_gram114 : Tree 11 := .split 2 0xa0522150 0 8 (65487321938682) box36653_1_gram115 box36653_1_gram118
private theorem box36653_1_gram114_checked : box36653_1_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram114_run box36653_1_gram114_left_eq box36653_1_gram114_right_eq box36653_1_gram115_checked box36653_1_gram118_checked

private theorem box36653_1_gram121_run : box36653_1_gram113_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram113_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram113_right

private def box36653_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram113_right 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram121_left : Option (Grid 11) := box36653_1_gram121_leftRows.map Grid.ofRows
private theorem box36653_1_gram121_left_eq : splitChild? row36653Orientation.signs box36653_1_gram113_right 0 0 0 8 (65487321938682) false = box36653_1_gram121_left := by decide +kernel

private def box36653_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram113_right 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram121_right : Option (Grid 11) := box36653_1_gram121_rightRows.map Grid.ofRows
private theorem box36653_1_gram121_right_eq : splitChild? row36653Orientation.signs box36653_1_gram113_right 0 0 0 8 (65487321938682) true = box36653_1_gram121_right := by decide +kernel

private def box36653_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram121_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_1_gram122_run0 : Option (Grid 11) := box36653_1_gram122_run0Rows.map Grid.ofRows
private theorem box36653_1_gram122_run0_eq : (box36653_1_gram121_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_1_gram122_run0 := by decide +kernel

private theorem box36653_1_gram122_run : box36653_1_gram121_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_1_gram122_run0 :=
  box36653_1_gram122_run0_eq

private def box36653_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram122_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram122_left : Option (Grid 11) := box36653_1_gram122_leftRows.map Grid.ofRows
private theorem box36653_1_gram122_left_eq : splitChild? row36653Orientation.signs box36653_1_gram122_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram122_left := by decide +kernel

private def box36653_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram122_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram122_right : Option (Grid 11) := box36653_1_gram122_rightRows.map Grid.ofRows
private theorem box36653_1_gram122_right_eq : splitChild? row36653Orientation.signs box36653_1_gram122_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram122_right := by decide +kernel

private def box36653_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram122_left.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a052605265a8a386a68565828250))).map Grid.toRows)
private def box36653_1_gram123_run0 : Option (Grid 11) := box36653_1_gram123_run0Rows.map Grid.ofRows
private theorem box36653_1_gram123_run0_eq : (box36653_1_gram122_left.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a052605265a8a386a68565828250)) = box36653_1_gram123_run0 := by decide +kernel

private def box36653_1_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram123_run0.bind (run row36653Orientation.signs 3 0x80a5a085a065))).map Grid.toRows)
private def box36653_1_gram123_run8 : Option (Grid 11) := box36653_1_gram123_run8Rows.map Grid.ofRows
private theorem box36653_1_gram123_run8_eq : (box36653_1_gram123_run0.bind (run row36653Orientation.signs 3 0x80a5a085a065)) = box36653_1_gram123_run8 := by decide +kernel

private theorem box36653_1_gram123_run : box36653_1_gram122_left.bind (run row36653Orientation.signs 11 0x80a5a085a065a083a052605265a8a386a68565828250) = box36653_1_gram123_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a085a065a083a052605265a8a386a68565828250 box36653_1_gram123_run0_eq (box36653_1_gram123_run8_eq)

def box36653_1_gram123 : Tree 11 := .close 11 0x80a5a085a065a083a052605265a8a386a68565828250
private theorem box36653_1_gram123_checked : box36653_1_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram122_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram123_run (by decide +kernel)

private def box36653_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram122_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_1_gram124_run0 : Option (Grid 11) := box36653_1_gram124_run0Rows.map Grid.ofRows
private theorem box36653_1_gram124_run0_eq : (box36653_1_gram122_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_1_gram124_run0 := by decide +kernel

private theorem box36653_1_gram124_run : box36653_1_gram122_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_1_gram124_run0 :=
  box36653_1_gram124_run0_eq

def box36653_1_gram124 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_1_gram124_checked : box36653_1_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram122_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram124_run (by decide +kernel)

def box36653_1_gram122 : Tree 11 := .split 3 0x531031808150 5 8 (-117323378788146) box36653_1_gram123 box36653_1_gram124
private theorem box36653_1_gram122_checked : box36653_1_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram121_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram122_run box36653_1_gram122_left_eq box36653_1_gram122_right_eq box36653_1_gram123_checked box36653_1_gram124_checked

private def box36653_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram121_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram125_run0 : Option (Grid 11) := box36653_1_gram125_run0Rows.map Grid.ofRows
private theorem box36653_1_gram125_run0_eq : (box36653_1_gram121_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram125_run0 := by decide +kernel

private theorem box36653_1_gram125_run : box36653_1_gram121_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram125_run0 :=
  box36653_1_gram125_run0_eq

private def box36653_1_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram125_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram125_left : Option (Grid 11) := box36653_1_gram125_leftRows.map Grid.ofRows
private theorem box36653_1_gram125_left_eq : splitChild? row36653Orientation.signs box36653_1_gram125_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram125_left := by decide +kernel

private def box36653_1_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram125_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram125_right : Option (Grid 11) := box36653_1_gram125_rightRows.map Grid.ofRows
private theorem box36653_1_gram125_right_eq : splitChild? row36653Orientation.signs box36653_1_gram125_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram125_right := by decide +kernel

private def box36653_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram125_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a360a685a052605265a8a285))).map Grid.toRows)
private def box36653_1_gram126_run0 : Option (Grid 11) := box36653_1_gram126_run0Rows.map Grid.ofRows
private theorem box36653_1_gram126_run0_eq : (box36653_1_gram125_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a360a685a052605265a8a285)) = box36653_1_gram126_run0 := by decide +kernel

private def box36653_1_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram126_run0.bind (run row36653Orientation.signs 2 0x50a880a5))).map Grid.toRows)
private def box36653_1_gram126_run8 : Option (Grid 11) := box36653_1_gram126_run8Rows.map Grid.ofRows
private theorem box36653_1_gram126_run8_eq : (box36653_1_gram126_run0.bind (run row36653Orientation.signs 2 0x50a880a5)) = box36653_1_gram126_run8 := by decide +kernel

private theorem box36653_1_gram126_run : box36653_1_gram125_left.bind (run row36653Orientation.signs 10 0x50a880a5a085a083a360a685a052605265a8a285) = box36653_1_gram126_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x50a880a5a085a083a360a685a052605265a8a285 box36653_1_gram126_run0_eq (box36653_1_gram126_run8_eq)

def box36653_1_gram126 : Tree 11 := .close 10 0x50a880a5a085a083a360a685a052605265a8a285
private theorem box36653_1_gram126_checked : box36653_1_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram125_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram126_run (by decide +kernel)

private def box36653_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram125_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_1_gram127_run0 : Option (Grid 11) := box36653_1_gram127_run0Rows.map Grid.ofRows
private theorem box36653_1_gram127_run0_eq : (box36653_1_gram125_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_1_gram127_run0 := by decide +kernel

private def box36653_1_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram127_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_1_gram127_run8 : Option (Grid 11) := box36653_1_gram127_run8Rows.map Grid.ofRows
private theorem box36653_1_gram127_run8_eq : (box36653_1_gram127_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_1_gram127_run8 := by decide +kernel

private theorem box36653_1_gram127_run : box36653_1_gram125_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_1_gram127_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_1_gram127_run0_eq (box36653_1_gram127_run8_eq)

def box36653_1_gram127 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_1_gram127_checked : box36653_1_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram125_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram127_run (by decide +kernel)

def box36653_1_gram125 : Tree 11 := .split 1 0xa083 5 8 (-117323378788146) box36653_1_gram126 box36653_1_gram127
private theorem box36653_1_gram125_checked : box36653_1_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram121_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram125_run box36653_1_gram125_left_eq box36653_1_gram125_right_eq box36653_1_gram126_checked box36653_1_gram127_checked

def box36653_1_gram121 : Tree 11 := .split 0 0x0 0 8 (65487321938682) box36653_1_gram122 box36653_1_gram125
private theorem box36653_1_gram121_checked : box36653_1_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram113_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram121_run box36653_1_gram121_left_eq box36653_1_gram121_right_eq box36653_1_gram122_checked box36653_1_gram125_checked

def box36653_1_gram113 : Tree 11 := .split 2 0x53a8a285 0 5 (117323378788146) box36653_1_gram114 box36653_1_gram121
private theorem box36653_1_gram113_checked : box36653_1_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram109_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram113_run box36653_1_gram113_left_eq box36653_1_gram113_right_eq box36653_1_gram114_checked box36653_1_gram121_checked

def box36653_1_gram109 : Tree 11 := .split 0 0x0 5 8 (-143241407212878) box36653_1_gram110 box36653_1_gram113
private theorem box36653_1_gram109_checked : box36653_1_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram103_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram109_run box36653_1_gram109_left_eq box36653_1_gram109_right_eq box36653_1_gram110_checked box36653_1_gram113_checked

def box36653_1_gram103 : Tree 11 := .split 2 0xa0512150 0 8 (39569293513950) box36653_1_gram104 box36653_1_gram109
private theorem box36653_1_gram103_checked : box36653_1_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram102_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram103_run box36653_1_gram103_left_eq box36653_1_gram103_right_eq box36653_1_gram104_checked box36653_1_gram109_checked

private theorem box36653_1_gram128_run : box36653_1_gram102_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram102_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram102_right

private def box36653_1_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram102_right 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram128_left : Option (Grid 11) := box36653_1_gram128_leftRows.map Grid.ofRows
private theorem box36653_1_gram128_left_eq : splitChild? row36653Orientation.signs box36653_1_gram102_right 0 0 0 8 (39569293513950) false = box36653_1_gram128_left := by decide +kernel

private def box36653_1_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram102_right 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram128_right : Option (Grid 11) := box36653_1_gram128_rightRows.map Grid.ofRows
private theorem box36653_1_gram128_right_eq : splitChild? row36653Orientation.signs box36653_1_gram102_right 0 0 0 8 (39569293513950) true = box36653_1_gram128_right := by decide +kernel

private def box36653_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram128_left.bind (run row36653Orientation.signs 1 0x6083))).map Grid.toRows)
private def box36653_1_gram129_run0 : Option (Grid 11) := box36653_1_gram129_run0Rows.map Grid.ofRows
private theorem box36653_1_gram129_run0_eq : (box36653_1_gram128_left.bind (run row36653Orientation.signs 1 0x6083)) = box36653_1_gram129_run0 := by decide +kernel

private theorem box36653_1_gram129_run : box36653_1_gram128_left.bind (run row36653Orientation.signs 1 0x6083) = box36653_1_gram129_run0 :=
  box36653_1_gram129_run0_eq

private def box36653_1_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram129_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram129_left : Option (Grid 11) := box36653_1_gram129_leftRows.map Grid.ofRows
private theorem box36653_1_gram129_left_eq : splitChild? row36653Orientation.signs box36653_1_gram129_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram129_left := by decide +kernel

private def box36653_1_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram129_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram129_right : Option (Grid 11) := box36653_1_gram129_rightRows.map Grid.ofRows
private theorem box36653_1_gram129_right_eq : splitChild? row36653Orientation.signs box36653_1_gram129_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram129_right := by decide +kernel

private def box36653_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram129_left.bind (run row36653Orientation.signs 8 0x408664a5a6858063605265206052405165a854a8))).map Grid.toRows)
private def box36653_1_gram130_run0 : Option (Grid 11) := box36653_1_gram130_run0Rows.map Grid.ofRows
private theorem box36653_1_gram130_run0_eq : (box36653_1_gram129_left.bind (run row36653Orientation.signs 8 0x408664a5a6858063605265206052405165a854a8)) = box36653_1_gram130_run0 := by decide +kernel

private def box36653_1_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram130_run0.bind (run row36653Orientation.signs 2 0x408664a5))).map Grid.toRows)
private def box36653_1_gram130_run8 : Option (Grid 11) := box36653_1_gram130_run8Rows.map Grid.ofRows
private theorem box36653_1_gram130_run8_eq : (box36653_1_gram130_run0.bind (run row36653Orientation.signs 2 0x408664a5)) = box36653_1_gram130_run8 := by decide +kernel

private theorem box36653_1_gram130_run : box36653_1_gram129_left.bind (run row36653Orientation.signs 10 0x408664a5a6858063605265206052405165a854a8) = box36653_1_gram130_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x408664a5a6858063605265206052405165a854a8 box36653_1_gram130_run0_eq (box36653_1_gram130_run8_eq)

def box36653_1_gram130 : Tree 11 := .close 10 0x408664a5a6858063605265206052405165a854a8
private theorem box36653_1_gram130_checked : box36653_1_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram129_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram130_run (by decide +kernel)

private def box36653_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram129_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_1_gram131_run0 : Option (Grid 11) := box36653_1_gram131_run0Rows.map Grid.ofRows
private theorem box36653_1_gram131_run0_eq : (box36653_1_gram129_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_1_gram131_run0 := by decide +kernel

private theorem box36653_1_gram131_run : box36653_1_gram129_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_1_gram131_run0 :=
  box36653_1_gram131_run0_eq

private def box36653_1_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram131_run0 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram131_left : Option (Grid 11) := box36653_1_gram131_leftRows.map Grid.ofRows
private theorem box36653_1_gram131_left_eq : splitChild? row36653Orientation.signs box36653_1_gram131_run0 0 0 0 5 (169159435637610) false = box36653_1_gram131_left := by decide +kernel

private def box36653_1_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram131_run0 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram131_right : Option (Grid 11) := box36653_1_gram131_rightRows.map Grid.ofRows
private theorem box36653_1_gram131_right_eq : splitChild? row36653Orientation.signs box36653_1_gram131_run0 0 0 0 5 (169159435637610) true = box36653_1_gram131_right := by decide +kernel

private def box36653_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram131_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram132_run0 : Option (Grid 11) := box36653_1_gram132_run0Rows.map Grid.ofRows
private theorem box36653_1_gram132_run0_eq : (box36653_1_gram131_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram132_run0 := by decide +kernel

private theorem box36653_1_gram132_run : box36653_1_gram131_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram132_run0 :=
  box36653_1_gram132_run0_eq

private def box36653_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram132_run0 0 0 0 8 (13651265089218) false).map Grid.toRows)
private def box36653_1_gram132_left : Option (Grid 11) := box36653_1_gram132_leftRows.map Grid.ofRows
private theorem box36653_1_gram132_left_eq : splitChild? row36653Orientation.signs box36653_1_gram132_run0 0 0 0 8 (13651265089218) false = box36653_1_gram132_left := by decide +kernel

private def box36653_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram132_run0 0 0 0 8 (13651265089218) true).map Grid.toRows)
private def box36653_1_gram132_right : Option (Grid 11) := box36653_1_gram132_rightRows.map Grid.ofRows
private theorem box36653_1_gram132_right_eq : splitChild? row36653Orientation.signs box36653_1_gram132_run0 0 0 0 8 (13651265089218) true = box36653_1_gram132_right := by decide +kernel

private def box36653_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram132_left.bind (run row36653Orientation.signs 8 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685a285a083608365824081318082508150))).map Grid.toRows)
private def box36653_1_gram133_run0 : Option (Grid 11) := box36653_1_gram133_run0Rows.map Grid.ofRows
private theorem box36653_1_gram133_run0_eq : (box36653_1_gram132_left.bind (run row36653Orientation.signs 8 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685a285a083608365824081318082508150)) = box36653_1_gram133_run0 := by decide +kernel

private def box36653_1_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram133_run0.bind (run row36653Orientation.signs 8 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685))).map Grid.toRows)
private def box36653_1_gram133_run8 : Option (Grid 11) := box36653_1_gram133_run8Rows.map Grid.ofRows
private theorem box36653_1_gram133_run8_eq : (box36653_1_gram133_run0.bind (run row36653Orientation.signs 8 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685)) = box36653_1_gram133_run8 := by decide +kernel

private def box36653_1_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram133_run8.bind (run row36653Orientation.signs 8 0x61a5a1656184a1646532613264a0a680325053a8a085a365))).map Grid.toRows)
private def box36653_1_gram133_run16 : Option (Grid 11) := box36653_1_gram133_run16Rows.map Grid.ofRows
private theorem box36653_1_gram133_run16_eq : (box36653_1_gram133_run8.bind (run row36653Orientation.signs 8 0x61a5a1656184a1646532613264a0a680325053a8a085a365)) = box36653_1_gram133_run16 := by decide +kernel

private def box36653_1_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram133_run16.bind (run row36653Orientation.signs 4 0x61a5a1656184a164))).map Grid.toRows)
private def box36653_1_gram133_run24 : Option (Grid 11) := box36653_1_gram133_run24Rows.map Grid.ofRows
private theorem box36653_1_gram133_run24_eq : (box36653_1_gram133_run16.bind (run row36653Orientation.signs 4 0x61a5a1656184a164)) = box36653_1_gram133_run24 := by decide +kernel

private theorem box36653_1_gram133_run : box36653_1_gram132_left.bind (run row36653Orientation.signs 28 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685a285a083608365824081318082508150) = box36653_1_gram133_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685a285a083608365824081318082508150 box36653_1_gram133_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685 box36653_1_gram133_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x61a5a1656184a1646532613264a0a680325053a8a085a365 box36653_1_gram133_run16_eq (box36653_1_gram133_run24_eq)))

def box36653_1_gram133 : Tree 11 := .close 28 0x61a5a1656184a1646532613264a0a680325053a8a085a3656184a052605261205310321064a8a685a285a083608365824081318082508150
private theorem box36653_1_gram133_checked : box36653_1_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram132_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram133_run (by decide +kernel)

private def box36653_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram132_right.bind (run row36653Orientation.signs 8 0x531064a8a685a0836582318082508150))).map Grid.toRows)
private def box36653_1_gram134_run0 : Option (Grid 11) := box36653_1_gram134_run0Rows.map Grid.ofRows
private theorem box36653_1_gram134_run0_eq : (box36653_1_gram132_right.bind (run row36653Orientation.signs 8 0x531064a8a685a0836582318082508150)) = box36653_1_gram134_run0 := by decide +kernel

private theorem box36653_1_gram134_run : box36653_1_gram132_right.bind (run row36653Orientation.signs 8 0x531064a8a685a0836582318082508150) = box36653_1_gram134_run0 :=
  box36653_1_gram134_run0_eq

private def box36653_1_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram134_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram134_left : Option (Grid 11) := box36653_1_gram134_leftRows.map Grid.ofRows
private theorem box36653_1_gram134_left_eq : splitChild? row36653Orientation.signs box36653_1_gram134_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram134_left := by decide +kernel

private def box36653_1_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram134_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram134_right : Option (Grid 11) := box36653_1_gram134_rightRows.map Grid.ofRows
private theorem box36653_1_gram134_right_eq : splitChild? row36653Orientation.signs box36653_1_gram134_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram134_right := by decide +kernel

private def box36653_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram134_left.bind (run row36653Orientation.signs 8 0x6520651060a46184a0636152a0526052405165a864a854a8a386a685a285658282508150))).map Grid.toRows)
private def box36653_1_gram135_run0 : Option (Grid 11) := box36653_1_gram135_run0Rows.map Grid.ofRows
private theorem box36653_1_gram135_run0_eq : (box36653_1_gram134_left.bind (run row36653Orientation.signs 8 0x6520651060a46184a0636152a0526052405165a864a854a8a386a685a285658282508150)) = box36653_1_gram135_run0 := by decide +kernel

private def box36653_1_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram135_run0.bind (run row36653Orientation.signs 8 0x6520651060a46184a0636152a0526052405165a8))).map Grid.toRows)
private def box36653_1_gram135_run8 : Option (Grid 11) := box36653_1_gram135_run8Rows.map Grid.ofRows
private theorem box36653_1_gram135_run8_eq : (box36653_1_gram135_run0.bind (run row36653Orientation.signs 8 0x6520651060a46184a0636152a0526052405165a8)) = box36653_1_gram135_run8 := by decide +kernel

private def box36653_1_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram135_run8.bind (run row36653Orientation.signs 2 0x65206510))).map Grid.toRows)
private def box36653_1_gram135_run16 : Option (Grid 11) := box36653_1_gram135_run16Rows.map Grid.ofRows
private theorem box36653_1_gram135_run16_eq : (box36653_1_gram135_run8.bind (run row36653Orientation.signs 2 0x65206510)) = box36653_1_gram135_run16 := by decide +kernel

private theorem box36653_1_gram135_run : box36653_1_gram134_left.bind (run row36653Orientation.signs 18 0x6520651060a46184a0636152a0526052405165a864a854a8a386a685a285658282508150) = box36653_1_gram135_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x6520651060a46184a0636152a0526052405165a864a854a8a386a685a285658282508150 box36653_1_gram135_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6520651060a46184a0636152a0526052405165a8 box36653_1_gram135_run8_eq (box36653_1_gram135_run16_eq))

def box36653_1_gram135 : Tree 11 := .close 18 0x6520651060a46184a0636152a0526052405165a864a854a8a386a685a285658282508150
private theorem box36653_1_gram135_checked : box36653_1_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram134_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram135_run (by decide +kernel)

private def box36653_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram134_right.bind (run row36653Orientation.signs 8 0xa1656184a16464536152653254a13250321053a8a685a185a36561846582538082508150))).map Grid.toRows)
private def box36653_1_gram136_run0 : Option (Grid 11) := box36653_1_gram136_run0Rows.map Grid.ofRows
private theorem box36653_1_gram136_run0_eq : (box36653_1_gram134_right.bind (run row36653Orientation.signs 8 0xa1656184a16464536152653254a13250321053a8a685a185a36561846582538082508150)) = box36653_1_gram136_run0 := by decide +kernel

private def box36653_1_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram136_run0.bind (run row36653Orientation.signs 8 0xa1656184a16464536152653254a13250321053a8))).map Grid.toRows)
private def box36653_1_gram136_run8 : Option (Grid 11) := box36653_1_gram136_run8Rows.map Grid.ofRows
private theorem box36653_1_gram136_run8_eq : (box36653_1_gram136_run0.bind (run row36653Orientation.signs 8 0xa1656184a16464536152653254a13250321053a8)) = box36653_1_gram136_run8 := by decide +kernel

private def box36653_1_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram136_run8.bind (run row36653Orientation.signs 2 0xa1656184))).map Grid.toRows)
private def box36653_1_gram136_run16 : Option (Grid 11) := box36653_1_gram136_run16Rows.map Grid.ofRows
private theorem box36653_1_gram136_run16_eq : (box36653_1_gram136_run8.bind (run row36653Orientation.signs 2 0xa1656184)) = box36653_1_gram136_run16 := by decide +kernel

private theorem box36653_1_gram136_run : box36653_1_gram134_right.bind (run row36653Orientation.signs 18 0xa1656184a16464536152653254a13250321053a8a685a185a36561846582538082508150) = box36653_1_gram136_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa1656184a16464536152653254a13250321053a8a685a185a36561846582538082508150 box36653_1_gram136_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa1656184a16464536152653254a13250321053a8 box36653_1_gram136_run8_eq (box36653_1_gram136_run16_eq))

def box36653_1_gram136 : Tree 11 := .close 18 0xa1656184a16464536152653254a13250321053a8a685a185a36561846582538082508150
private theorem box36653_1_gram136_checked : box36653_1_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram134_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram136_run (by decide +kernel)

def box36653_1_gram134 : Tree 11 := .split 8 0x531064a8a685a0836582318082508150 5 8 (-117323378788146) box36653_1_gram135 box36653_1_gram136
private theorem box36653_1_gram134_checked : box36653_1_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram132_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram134_run box36653_1_gram134_left_eq box36653_1_gram134_right_eq box36653_1_gram135_checked box36653_1_gram136_checked

def box36653_1_gram132 : Tree 11 := .split 1 0x2150 0 8 (13651265089218) box36653_1_gram133 box36653_1_gram134
private theorem box36653_1_gram132_checked : box36653_1_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram131_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram132_run box36653_1_gram132_left_eq box36653_1_gram132_right_eq box36653_1_gram133_checked box36653_1_gram134_checked

private def box36653_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram131_right.bind (run row36653Orientation.signs 3 0x605265206052))).map Grid.toRows)
private def box36653_1_gram137_run0 : Option (Grid 11) := box36653_1_gram137_run0Rows.map Grid.ofRows
private theorem box36653_1_gram137_run0_eq : (box36653_1_gram131_right.bind (run row36653Orientation.signs 3 0x605265206052)) = box36653_1_gram137_run0 := by decide +kernel

private theorem box36653_1_gram137_run : box36653_1_gram131_right.bind (run row36653Orientation.signs 3 0x605265206052) = box36653_1_gram137_run0 :=
  box36653_1_gram137_run0_eq

private def box36653_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram137_run0 0 0 0 8 (13651265089218) false).map Grid.toRows)
private def box36653_1_gram137_left : Option (Grid 11) := box36653_1_gram137_leftRows.map Grid.ofRows
private theorem box36653_1_gram137_left_eq : splitChild? row36653Orientation.signs box36653_1_gram137_run0 0 0 0 8 (13651265089218) false = box36653_1_gram137_left := by decide +kernel

private def box36653_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram137_run0 0 0 0 8 (13651265089218) true).map Grid.toRows)
private def box36653_1_gram137_right : Option (Grid 11) := box36653_1_gram137_rightRows.map Grid.ofRows
private theorem box36653_1_gram137_right_eq : splitChild? row36653Orientation.signs box36653_1_gram137_run0 0 0 0 8 (13651265089218) true = box36653_1_gram137_right := by decide +kernel

private def box36653_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram137_left.bind (run row36653Orientation.signs 8 0x408660a46052405164a0a680652054a6a685a085a06260526520a685a08360836582408182508150))).map Grid.toRows)
private def box36653_1_gram138_run0 : Option (Grid 11) := box36653_1_gram138_run0Rows.map Grid.ofRows
private theorem box36653_1_gram138_run0_eq : (box36653_1_gram137_left.bind (run row36653Orientation.signs 8 0x408660a46052405164a0a680652054a6a685a085a06260526520a685a08360836582408182508150)) = box36653_1_gram138_run0 := by decide +kernel

private def box36653_1_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram138_run0.bind (run row36653Orientation.signs 8 0x408660a46052405164a0a680652054a6a685a085a0626052))).map Grid.toRows)
private def box36653_1_gram138_run8 : Option (Grid 11) := box36653_1_gram138_run8Rows.map Grid.ofRows
private theorem box36653_1_gram138_run8_eq : (box36653_1_gram138_run0.bind (run row36653Orientation.signs 8 0x408660a46052405164a0a680652054a6a685a085a0626052)) = box36653_1_gram138_run8 := by decide +kernel

private def box36653_1_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram138_run8.bind (run row36653Orientation.signs 4 0x408660a460524051))).map Grid.toRows)
private def box36653_1_gram138_run16 : Option (Grid 11) := box36653_1_gram138_run16Rows.map Grid.ofRows
private theorem box36653_1_gram138_run16_eq : (box36653_1_gram138_run8.bind (run row36653Orientation.signs 4 0x408660a460524051)) = box36653_1_gram138_run16 := by decide +kernel

private theorem box36653_1_gram138_run : box36653_1_gram137_left.bind (run row36653Orientation.signs 20 0x408660a46052405164a0a680652054a6a685a085a06260526520a685a08360836582408182508150) = box36653_1_gram138_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x408660a46052405164a0a680652054a6a685a085a06260526520a685a08360836582408182508150 box36653_1_gram138_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x408660a46052405164a0a680652054a6a685a085a0626052 box36653_1_gram138_run8_eq (box36653_1_gram138_run16_eq))

def box36653_1_gram138 : Tree 11 := .close 20 0x408660a46052405164a0a680652054a6a685a085a06260526520a685a08360836582408182508150
private theorem box36653_1_gram138_checked : box36653_1_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram137_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram138_run (by decide +kernel)

private def box36653_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram137_right.bind (run row36653Orientation.signs 1 0x6520))).map Grid.toRows)
private def box36653_1_gram139_run0 : Option (Grid 11) := box36653_1_gram139_run0Rows.map Grid.ofRows
private theorem box36653_1_gram139_run0_eq : (box36653_1_gram137_right.bind (run row36653Orientation.signs 1 0x6520)) = box36653_1_gram139_run0 := by decide +kernel

private theorem box36653_1_gram139_run : box36653_1_gram137_right.bind (run row36653Orientation.signs 1 0x6520) = box36653_1_gram139_run0 :=
  box36653_1_gram139_run0_eq

private def box36653_1_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram139_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram139_left : Option (Grid 11) := box36653_1_gram139_leftRows.map Grid.ofRows
private theorem box36653_1_gram139_left_eq : splitChild? row36653Orientation.signs box36653_1_gram139_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram139_left := by decide +kernel

private def box36653_1_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram139_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram139_right : Option (Grid 11) := box36653_1_gram139_rightRows.map Grid.ofRows
private theorem box36653_1_gram139_right_eq : splitChild? row36653Orientation.signs box36653_1_gram139_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram139_right := by decide +kernel

private def box36653_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram139_left.bind (run row36653Orientation.signs 8 0x806460524051648064506520541040a6a685a083a0626052405165a854a8a386a685a285))).map Grid.toRows)
private def box36653_1_gram140_run0 : Option (Grid 11) := box36653_1_gram140_run0Rows.map Grid.ofRows
private theorem box36653_1_gram140_run0_eq : (box36653_1_gram139_left.bind (run row36653Orientation.signs 8 0x806460524051648064506520541040a6a685a083a0626052405165a854a8a386a685a285)) = box36653_1_gram140_run0 := by decide +kernel

private def box36653_1_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram140_run0.bind (run row36653Orientation.signs 8 0x806460524051648064506520541040a6a685a083))).map Grid.toRows)
private def box36653_1_gram140_run8 : Option (Grid 11) := box36653_1_gram140_run8Rows.map Grid.ofRows
private theorem box36653_1_gram140_run8_eq : (box36653_1_gram140_run0.bind (run row36653Orientation.signs 8 0x806460524051648064506520541040a6a685a083)) = box36653_1_gram140_run8 := by decide +kernel

private def box36653_1_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram140_run8.bind (run row36653Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box36653_1_gram140_run16 : Option (Grid 11) := box36653_1_gram140_run16Rows.map Grid.ofRows
private theorem box36653_1_gram140_run16_eq : (box36653_1_gram140_run8.bind (run row36653Orientation.signs 2 0x80646052)) = box36653_1_gram140_run16 := by decide +kernel

private theorem box36653_1_gram140_run : box36653_1_gram139_left.bind (run row36653Orientation.signs 18 0x806460524051648064506520541040a6a685a083a0626052405165a854a8a386a685a285) = box36653_1_gram140_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x806460524051648064506520541040a6a685a083a0626052405165a854a8a386a685a285 box36653_1_gram140_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x806460524051648064506520541040a6a685a083 box36653_1_gram140_run8_eq (box36653_1_gram140_run16_eq))

def box36653_1_gram140 : Tree 11 := .close 18 0x806460524051648064506520541040a6a685a083a0626052405165a854a8a386a685a285
private theorem box36653_1_gram140_checked : box36653_1_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram139_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram140_run (by decide +kernel)

private def box36653_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram139_right.bind (run row36653Orientation.signs 8 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a0526052a386a685a2856582408182508150))).map Grid.toRows)
private def box36653_1_gram141_run0 : Option (Grid 11) := box36653_1_gram141_run0Rows.map Grid.ofRows
private theorem box36653_1_gram141_run0_eq : (box36653_1_gram139_right.bind (run row36653Orientation.signs 8 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a0526052a386a685a2856582408182508150)) = box36653_1_gram141_run0 := by decide +kernel

private def box36653_1_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram141_run0.bind (run row36653Orientation.signs 8 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a052))).map Grid.toRows)
private def box36653_1_gram141_run8 : Option (Grid 11) := box36653_1_gram141_run8Rows.map Grid.ofRows
private theorem box36653_1_gram141_run8_eq : (box36653_1_gram141_run0.bind (run row36653Orientation.signs 8 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a052)) = box36653_1_gram141_run8 := by decide +kernel

private def box36653_1_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram141_run8.bind (run row36653Orientation.signs 8 0x504240515041548054104286408660a460a2))).map Grid.toRows)
private def box36653_1_gram141_run16 : Option (Grid 11) := box36653_1_gram141_run16Rows.map Grid.ofRows
private theorem box36653_1_gram141_run16_eq : (box36653_1_gram141_run8.bind (run row36653Orientation.signs 8 0x504240515041548054104286408660a460a2)) = box36653_1_gram141_run16 := by decide +kernel

private def box36653_1_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram141_run16.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_1_gram141_run24 : Option (Grid 11) := box36653_1_gram141_run24Rows.map Grid.ofRows
private theorem box36653_1_gram141_run24_eq : (box36653_1_gram141_run16.bind (run row36653Orientation.signs 1 0x5042)) = box36653_1_gram141_run24 := by decide +kernel

private theorem box36653_1_gram141_run : box36653_1_gram139_right.bind (run row36653Orientation.signs 25 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a0526052a386a685a2856582408182508150) = box36653_1_gram141_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a0526052a386a685a2856582408182508150 box36653_1_gram141_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a052 box36653_1_gram141_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504240515041548054104286408660a460a2 box36653_1_gram141_run16_eq (box36653_1_gram141_run24_eq)))

def box36653_1_gram141 : Tree 11 := .close 25 0x504240515041548054104286408660a460a2405164a0a680541040a6a085a083a0526052a386a685a2856582408182508150
private theorem box36653_1_gram141_checked : box36653_1_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram139_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram141_run (by decide +kernel)

def box36653_1_gram139 : Tree 11 := .split 1 0x6520 5 8 (-117323378788146) box36653_1_gram140 box36653_1_gram141
private theorem box36653_1_gram139_checked : box36653_1_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram137_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram139_run box36653_1_gram139_left_eq box36653_1_gram139_right_eq box36653_1_gram140_checked box36653_1_gram141_checked

def box36653_1_gram137 : Tree 11 := .split 3 0x605265206052 0 8 (13651265089218) box36653_1_gram138 box36653_1_gram139
private theorem box36653_1_gram137_checked : box36653_1_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram131_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram137_run box36653_1_gram137_left_eq box36653_1_gram137_right_eq box36653_1_gram138_checked box36653_1_gram139_checked

def box36653_1_gram131 : Tree 11 := .split 1 0xa285 0 5 (169159435637610) box36653_1_gram132 box36653_1_gram137
private theorem box36653_1_gram131_checked : box36653_1_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram129_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram131_run box36653_1_gram131_left_eq box36653_1_gram131_right_eq box36653_1_gram132_checked box36653_1_gram137_checked

def box36653_1_gram129 : Tree 11 := .split 1 0x6083 5 8 (-143241407212878) box36653_1_gram130 box36653_1_gram131
private theorem box36653_1_gram129_checked : box36653_1_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram128_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram129_run box36653_1_gram129_left_eq box36653_1_gram129_right_eq box36653_1_gram130_checked box36653_1_gram131_checked

private def box36653_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram128_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram142_run0 : Option (Grid 11) := box36653_1_gram142_run0Rows.map Grid.ofRows
private theorem box36653_1_gram142_run0_eq : (box36653_1_gram128_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram142_run0 := by decide +kernel

private theorem box36653_1_gram142_run : box36653_1_gram128_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram142_run0 :=
  box36653_1_gram142_run0_eq

private def box36653_1_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram142_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram142_left : Option (Grid 11) := box36653_1_gram142_leftRows.map Grid.ofRows
private theorem box36653_1_gram142_left_eq : splitChild? row36653Orientation.signs box36653_1_gram142_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram142_left := by decide +kernel

private def box36653_1_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram142_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram142_right : Option (Grid 11) := box36653_1_gram142_rightRows.map Grid.ofRows
private theorem box36653_1_gram142_right_eq : splitChild? row36653Orientation.signs box36653_1_gram142_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram142_right := by decide +kernel

private def box36653_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram142_left.bind (run row36653Orientation.signs 8 0xa052605243806520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_1_gram143_run0 : Option (Grid 11) := box36653_1_gram143_run0Rows.map Grid.ofRows
private theorem box36653_1_gram143_run0_eq : (box36653_1_gram142_left.bind (run row36653Orientation.signs 8 0xa052605243806520a2856052405165a854a882a5)) = box36653_1_gram143_run0 := by decide +kernel

private def box36653_1_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram143_run0.bind (run row36653Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box36653_1_gram143_run8 : Option (Grid 11) := box36653_1_gram143_run8Rows.map Grid.ofRows
private theorem box36653_1_gram143_run8_eq : (box36653_1_gram143_run0.bind (run row36653Orientation.signs 2 0xa0526052)) = box36653_1_gram143_run8 := by decide +kernel

private theorem box36653_1_gram143_run : box36653_1_gram142_left.bind (run row36653Orientation.signs 10 0xa052605243806520a2856052405165a854a882a5) = box36653_1_gram143_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa052605243806520a2856052405165a854a882a5 box36653_1_gram143_run0_eq (box36653_1_gram143_run8_eq)

private def box36653_1_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram143_run8 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram143_left : Option (Grid 11) := box36653_1_gram143_leftRows.map Grid.ofRows
private theorem box36653_1_gram143_left_eq : splitChild? row36653Orientation.signs box36653_1_gram143_run8 0 0 0 5 (169159435637610) false = box36653_1_gram143_left := by decide +kernel

private def box36653_1_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram143_run8 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram143_right : Option (Grid 11) := box36653_1_gram143_rightRows.map Grid.ofRows
private theorem box36653_1_gram143_right_eq : splitChild? row36653Orientation.signs box36653_1_gram143_run8 0 0 0 5 (169159435637610) true = box36653_1_gram143_right := by decide +kernel

private def box36653_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram143_left.bind (run row36653Orientation.signs 8 0x608480646480643040a6a685a05260526520))).map Grid.toRows)
private def box36653_1_gram144_run0 : Option (Grid 11) := box36653_1_gram144_run0Rows.map Grid.ofRows
private theorem box36653_1_gram144_run0_eq : (box36653_1_gram143_left.bind (run row36653Orientation.signs 8 0x608480646480643040a6a685a05260526520)) = box36653_1_gram144_run0 := by decide +kernel

private def box36653_1_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram144_run0.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_1_gram144_run8 : Option (Grid 11) := box36653_1_gram144_run8Rows.map Grid.ofRows
private theorem box36653_1_gram144_run8_eq : (box36653_1_gram144_run0.bind (run row36653Orientation.signs 1 0x6084)) = box36653_1_gram144_run8 := by decide +kernel

private theorem box36653_1_gram144_run : box36653_1_gram143_left.bind (run row36653Orientation.signs 9 0x608480646480643040a6a685a05260526520) = box36653_1_gram144_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x608480646480643040a6a685a05260526520 box36653_1_gram144_run0_eq (box36653_1_gram144_run8_eq)

def box36653_1_gram144 : Tree 11 := .close 9 0x608480646480643040a6a685a05260526520
private theorem box36653_1_gram144_checked : box36653_1_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram143_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram144_run (by decide +kernel)

private def box36653_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram143_right.bind (run row36653Orientation.signs 8 0x608480646052405164806430652040a6a685408560526520))).map Grid.toRows)
private def box36653_1_gram145_run0 : Option (Grid 11) := box36653_1_gram145_run0Rows.map Grid.ofRows
private theorem box36653_1_gram145_run0_eq : (box36653_1_gram143_right.bind (run row36653Orientation.signs 8 0x608480646052405164806430652040a6a685408560526520)) = box36653_1_gram145_run0 := by decide +kernel

private def box36653_1_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram145_run0.bind (run row36653Orientation.signs 4 0x6084806460524051))).map Grid.toRows)
private def box36653_1_gram145_run8 : Option (Grid 11) := box36653_1_gram145_run8Rows.map Grid.ofRows
private theorem box36653_1_gram145_run8_eq : (box36653_1_gram145_run0.bind (run row36653Orientation.signs 4 0x6084806460524051)) = box36653_1_gram145_run8 := by decide +kernel

private theorem box36653_1_gram145_run : box36653_1_gram143_right.bind (run row36653Orientation.signs 12 0x608480646052405164806430652040a6a685408560526520) = box36653_1_gram145_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x608480646052405164806430652040a6a685408560526520 box36653_1_gram145_run0_eq (box36653_1_gram145_run8_eq)

def box36653_1_gram145 : Tree 11 := .close 12 0x608480646052405164806430652040a6a685408560526520
private theorem box36653_1_gram145_checked : box36653_1_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram143_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram145_run (by decide +kernel)

def box36653_1_gram143 : Tree 11 := .split 10 0xa052605243806520a2856052405165a854a882a5 0 5 (169159435637610) box36653_1_gram144 box36653_1_gram145
private theorem box36653_1_gram143_checked : box36653_1_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram142_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram143_run box36653_1_gram143_left_eq box36653_1_gram143_right_eq box36653_1_gram144_checked box36653_1_gram145_checked

private theorem box36653_1_gram146_run : box36653_1_gram142_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram142_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram142_right

private def box36653_1_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram142_right 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram146_left : Option (Grid 11) := box36653_1_gram146_leftRows.map Grid.ofRows
private theorem box36653_1_gram146_left_eq : splitChild? row36653Orientation.signs box36653_1_gram142_right 0 0 0 5 (169159435637610) false = box36653_1_gram146_left := by decide +kernel

private def box36653_1_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram142_right 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram146_right : Option (Grid 11) := box36653_1_gram146_rightRows.map Grid.ofRows
private theorem box36653_1_gram146_right_eq : splitChild? row36653Orientation.signs box36653_1_gram142_right 0 0 0 5 (169159435637610) true = box36653_1_gram146_right := by decide +kernel

private def box36653_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram146_left.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_1_gram147_run0 : Option (Grid 11) := box36653_1_gram147_run0Rows.map Grid.ofRows
private theorem box36653_1_gram147_run0_eq : (box36653_1_gram146_left.bind (run row36653Orientation.signs 1 0x4051)) = box36653_1_gram147_run0 := by decide +kernel

private theorem box36653_1_gram147_run : box36653_1_gram146_left.bind (run row36653Orientation.signs 1 0x4051) = box36653_1_gram147_run0 :=
  box36653_1_gram147_run0_eq

private def box36653_1_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram147_run0 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram147_left : Option (Grid 11) := box36653_1_gram147_leftRows.map Grid.ofRows
private theorem box36653_1_gram147_left_eq : splitChild? row36653Orientation.signs box36653_1_gram147_run0 0 0 0 8 (65487321938682) false = box36653_1_gram147_left := by decide +kernel

private def box36653_1_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram147_run0 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram147_right : Option (Grid 11) := box36653_1_gram147_rightRows.map Grid.ofRows
private theorem box36653_1_gram147_right_eq : splitChild? row36653Orientation.signs box36653_1_gram147_run0 0 0 0 8 (65487321938682) true = box36653_1_gram147_right := by decide +kernel

private theorem box36653_1_gram148_run : box36653_1_gram147_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram147_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram147_left

private def box36653_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram147_left 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram148_left : Option (Grid 11) := box36653_1_gram148_leftRows.map Grid.ofRows
private theorem box36653_1_gram148_left_eq : splitChild? row36653Orientation.signs box36653_1_gram147_left 0 0 5 8 (-117323378788146) false = box36653_1_gram148_left := by decide +kernel

private def box36653_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram147_left 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram148_right : Option (Grid 11) := box36653_1_gram148_rightRows.map Grid.ofRows
private theorem box36653_1_gram148_right_eq : splitChild? row36653Orientation.signs box36653_1_gram147_left 0 0 5 8 (-117323378788146) true = box36653_1_gram148_right := by decide +kernel

private def box36653_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram148_left.bind (run row36653Orientation.signs 8 0x50415480408664a040a6a685a052605265a8a28565828250))).map Grid.toRows)
private def box36653_1_gram149_run0 : Option (Grid 11) := box36653_1_gram149_run0Rows.map Grid.ofRows
private theorem box36653_1_gram149_run0_eq : (box36653_1_gram148_left.bind (run row36653Orientation.signs 8 0x50415480408664a040a6a685a052605265a8a28565828250)) = box36653_1_gram149_run0 := by decide +kernel

private def box36653_1_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram149_run0.bind (run row36653Orientation.signs 4 0x50415480408664a0))).map Grid.toRows)
private def box36653_1_gram149_run8 : Option (Grid 11) := box36653_1_gram149_run8Rows.map Grid.ofRows
private theorem box36653_1_gram149_run8_eq : (box36653_1_gram149_run0.bind (run row36653Orientation.signs 4 0x50415480408664a0)) = box36653_1_gram149_run8 := by decide +kernel

private theorem box36653_1_gram149_run : box36653_1_gram148_left.bind (run row36653Orientation.signs 12 0x50415480408664a040a6a685a052605265a8a28565828250) = box36653_1_gram149_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x50415480408664a040a6a685a052605265a8a28565828250 box36653_1_gram149_run0_eq (box36653_1_gram149_run8_eq)

def box36653_1_gram149 : Tree 11 := .close 12 0x50415480408664a040a6a685a052605265a8a28565828250
private theorem box36653_1_gram149_checked : box36653_1_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram148_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram149_run (by decide +kernel)

private def box36653_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram148_right.bind (run row36653Orientation.signs 8 0x853053a8a36553805310a6856582318082508150))).map Grid.toRows)
private def box36653_1_gram150_run0 : Option (Grid 11) := box36653_1_gram150_run0Rows.map Grid.ofRows
private theorem box36653_1_gram150_run0_eq : (box36653_1_gram148_right.bind (run row36653Orientation.signs 8 0x853053a8a36553805310a6856582318082508150)) = box36653_1_gram150_run0 := by decide +kernel

private def box36653_1_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram150_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_1_gram150_run8 : Option (Grid 11) := box36653_1_gram150_run8Rows.map Grid.ofRows
private theorem box36653_1_gram150_run8_eq : (box36653_1_gram150_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_1_gram150_run8 := by decide +kernel

private theorem box36653_1_gram150_run : box36653_1_gram148_right.bind (run row36653Orientation.signs 10 0x853053a8a36553805310a6856582318082508150) = box36653_1_gram150_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a36553805310a6856582318082508150 box36653_1_gram150_run0_eq (box36653_1_gram150_run8_eq)

def box36653_1_gram150 : Tree 11 := .close 10 0x853053a8a36553805310a6856582318082508150
private theorem box36653_1_gram150_checked : box36653_1_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram148_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram150_run (by decide +kernel)

def box36653_1_gram148 : Tree 11 := .split 0 0x0 5 8 (-117323378788146) box36653_1_gram149 box36653_1_gram150
private theorem box36653_1_gram148_checked : box36653_1_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram147_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram148_run box36653_1_gram148_left_eq box36653_1_gram148_right_eq box36653_1_gram149_checked box36653_1_gram150_checked

private def box36653_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram147_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram151_run0 : Option (Grid 11) := box36653_1_gram151_run0Rows.map Grid.ofRows
private theorem box36653_1_gram151_run0_eq : (box36653_1_gram147_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram151_run0 := by decide +kernel

private theorem box36653_1_gram151_run : box36653_1_gram147_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram151_run0 :=
  box36653_1_gram151_run0_eq

private def box36653_1_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram151_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram151_left : Option (Grid 11) := box36653_1_gram151_leftRows.map Grid.ofRows
private theorem box36653_1_gram151_left_eq : splitChild? row36653Orientation.signs box36653_1_gram151_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram151_left := by decide +kernel

private def box36653_1_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram151_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram151_right : Option (Grid 11) := box36653_1_gram151_rightRows.map Grid.ofRows
private theorem box36653_1_gram151_right_eq : splitChild? row36653Orientation.signs box36653_1_gram151_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram151_right := by decide +kernel

private def box36653_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram151_left.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a0526052405154804380531065a8a2854051548031808150))).map Grid.toRows)
private def box36653_1_gram152_run0 : Option (Grid 11) := box36653_1_gram152_run0Rows.map Grid.ofRows
private theorem box36653_1_gram152_run0_eq : (box36653_1_gram151_left.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a0526052405154804380531065a8a2854051548031808150)) = box36653_1_gram152_run0 := by decide +kernel

private def box36653_1_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram152_run0.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a052605240515480))).map Grid.toRows)
private def box36653_1_gram152_run8 : Option (Grid 11) := box36653_1_gram152_run8Rows.map Grid.ofRows
private theorem box36653_1_gram152_run8_eq : (box36653_1_gram152_run0.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a052605240515480)) = box36653_1_gram152_run8 := by decide +kernel

private def box36653_1_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram152_run8.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052))).map Grid.toRows)
private def box36653_1_gram152_run16 : Option (Grid 11) := box36653_1_gram152_run16Rows.map Grid.ofRows
private theorem box36653_1_gram152_run16_eq : (box36653_1_gram152_run8.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052)) = box36653_1_gram152_run16 := by decide +kernel

private def box36653_1_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram152_run16.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a04380))).map Grid.toRows)
private def box36653_1_gram152_run24 : Option (Grid 11) := box36653_1_gram152_run24Rows.map Grid.ofRows
private theorem box36653_1_gram152_run24_eq : (box36653_1_gram152_run16.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a04380)) = box36653_1_gram152_run24 := by decide +kernel

private def box36653_1_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram152_run24.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a84086))).map Grid.toRows)
private def box36653_1_gram152_run32 : Option (Grid 11) := box36653_1_gram152_run32Rows.map Grid.ofRows
private theorem box36653_1_gram152_run32_eq : (box36653_1_gram152_run24.bind (run row36653Orientation.signs 8 0x61536543614331805360435081406520541053a84086)) = box36653_1_gram152_run32 := by decide +kernel

private def box36653_1_gram152_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram152_run32.bind (run row36653Orientation.signs 3 0x615365436143))).map Grid.toRows)
private def box36653_1_gram152_run40 : Option (Grid 11) := box36653_1_gram152_run40Rows.map Grid.ofRows
private theorem box36653_1_gram152_run40_eq : (box36653_1_gram152_run32.bind (run row36653Orientation.signs 3 0x615365436143)) = box36653_1_gram152_run40 := by decide +kernel

private theorem box36653_1_gram152_run : box36653_1_gram151_left.bind (run row36653Orientation.signs 43 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a0526052405154804380531065a8a2854051548031808150) = box36653_1_gram152_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a0526052405154804380531065a8a2854051548031808150 box36653_1_gram152_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a052605240515480 box36653_1_gram152_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052 box36653_1_gram152_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a04380 box36653_1_gram152_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x61536543614331805360435081406520541053a84086 box36653_1_gram152_run32_eq (box36653_1_gram152_run40_eq)))))

def box36653_1_gram152 : Tree 11 := .close 43 0x61536543614331805360435081406520541053a8408661846084a35440636052405164a0438053606520541053a840a6a685a0836052a3606520a685a384a0526052405154804380531065a8a2854051548031808150
private theorem box36653_1_gram152_checked : box36653_1_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram151_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram152_run (by decide +kernel)

private def box36653_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram151_right.bind (run row36653Orientation.signs 3 0x4380a2858250))).map Grid.toRows)
private def box36653_1_gram153_run0 : Option (Grid 11) := box36653_1_gram153_run0Rows.map Grid.ofRows
private theorem box36653_1_gram153_run0_eq : (box36653_1_gram151_right.bind (run row36653Orientation.signs 3 0x4380a2858250)) = box36653_1_gram153_run0 := by decide +kernel

private theorem box36653_1_gram153_run : box36653_1_gram151_right.bind (run row36653Orientation.signs 3 0x4380a2858250) = box36653_1_gram153_run0 :=
  box36653_1_gram153_run0_eq

private def box36653_1_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram153_run0 0 0 0 5 (156200421425244) false).map Grid.toRows)
private def box36653_1_gram153_left : Option (Grid 11) := box36653_1_gram153_leftRows.map Grid.ofRows
private theorem box36653_1_gram153_left_eq : splitChild? row36653Orientation.signs box36653_1_gram153_run0 0 0 0 5 (156200421425244) false = box36653_1_gram153_left := by decide +kernel

private def box36653_1_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram153_run0 0 0 0 5 (156200421425244) true).map Grid.toRows)
private def box36653_1_gram153_right : Option (Grid 11) := box36653_1_gram153_rightRows.map Grid.ofRows
private theorem box36653_1_gram153_right_eq : splitChild? row36653Orientation.signs box36653_1_gram153_run0 0 0 0 5 (156200421425244) true = box36653_1_gram153_right := by decide +kernel

private def box36653_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram153_left.bind (run row36653Orientation.signs 8 0xa083a340a386a685a0856582a0528250))).map Grid.toRows)
private def box36653_1_gram154_run0 : Option (Grid 11) := box36653_1_gram154_run0Rows.map Grid.ofRows
private theorem box36653_1_gram154_run0_eq : (box36653_1_gram153_left.bind (run row36653Orientation.signs 8 0xa083a340a386a685a0856582a0528250)) = box36653_1_gram154_run0 := by decide +kernel

private theorem box36653_1_gram154_run : box36653_1_gram153_left.bind (run row36653Orientation.signs 8 0xa083a340a386a685a0856582a0528250) = box36653_1_gram154_run0 :=
  box36653_1_gram154_run0_eq

def box36653_1_gram154 : Tree 11 := .close 8 0xa083a340a386a685a0856582a0528250
private theorem box36653_1_gram154_checked : box36653_1_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram153_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram154_run (by decide +kernel)

private def box36653_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram153_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_1_gram155_run0 : Option (Grid 11) := box36653_1_gram155_run0Rows.map Grid.ofRows
private theorem box36653_1_gram155_run0_eq : (box36653_1_gram153_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150)) = box36653_1_gram155_run0 := by decide +kernel

private def box36653_1_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram155_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_1_gram155_run8 : Option (Grid 11) := box36653_1_gram155_run8Rows.map Grid.ofRows
private theorem box36653_1_gram155_run8_eq : (box36653_1_gram155_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_1_gram155_run8 := by decide +kernel

private theorem box36653_1_gram155_run : box36653_1_gram153_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a0524380a285408182508150) = box36653_1_gram155_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a0524380a285408182508150 box36653_1_gram155_run0_eq (box36653_1_gram155_run8_eq)

def box36653_1_gram155 : Tree 11 := .close 10 0x80a5a083a340a085a0524380a285408182508150
private theorem box36653_1_gram155_checked : box36653_1_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram153_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram155_run (by decide +kernel)

def box36653_1_gram153 : Tree 11 := .split 3 0x4380a2858250 0 5 (156200421425244) box36653_1_gram154 box36653_1_gram155
private theorem box36653_1_gram153_checked : box36653_1_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram151_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram153_run box36653_1_gram153_left_eq box36653_1_gram153_right_eq box36653_1_gram154_checked box36653_1_gram155_checked

def box36653_1_gram151 : Tree 11 := .split 1 0xa083 5 8 (-117323378788146) box36653_1_gram152 box36653_1_gram153
private theorem box36653_1_gram151_checked : box36653_1_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram147_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram151_run box36653_1_gram151_left_eq box36653_1_gram151_right_eq box36653_1_gram152_checked box36653_1_gram153_checked

def box36653_1_gram147 : Tree 11 := .split 1 0x4051 0 8 (65487321938682) box36653_1_gram148 box36653_1_gram151
private theorem box36653_1_gram147_checked : box36653_1_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram146_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram147_run box36653_1_gram147_left_eq box36653_1_gram147_right_eq box36653_1_gram148_checked box36653_1_gram151_checked

private theorem box36653_1_gram156_run : box36653_1_gram146_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram146_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram146_right

private def box36653_1_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram146_right 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram156_left : Option (Grid 11) := box36653_1_gram156_leftRows.map Grid.ofRows
private theorem box36653_1_gram156_left_eq : splitChild? row36653Orientation.signs box36653_1_gram146_right 0 0 0 8 (65487321938682) false = box36653_1_gram156_left := by decide +kernel

private def box36653_1_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram146_right 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram156_right : Option (Grid 11) := box36653_1_gram156_rightRows.map Grid.ofRows
private theorem box36653_1_gram156_right_eq : splitChild? row36653Orientation.signs box36653_1_gram146_right 0 0 0 8 (65487321938682) true = box36653_1_gram156_right := by decide +kernel

private theorem box36653_1_gram157_run : box36653_1_gram156_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram156_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram156_left

private def box36653_1_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram156_left 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram157_left : Option (Grid 11) := box36653_1_gram157_leftRows.map Grid.ofRows
private theorem box36653_1_gram157_left_eq : splitChild? row36653Orientation.signs box36653_1_gram156_left 0 0 5 8 (-117323378788146) false = box36653_1_gram157_left := by decide +kernel

private def box36653_1_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram156_left 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram157_right : Option (Grid 11) := box36653_1_gram157_rightRows.map Grid.ofRows
private theorem box36653_1_gram157_right_eq : splitChild? row36653Orientation.signs box36653_1_gram156_left 0 0 5 8 (-117323378788146) true = box36653_1_gram157_right := by decide +kernel

private def box36653_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram157_left.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a6856052405154806520a05260524051548065a8a2854051))).map Grid.toRows)
private def box36653_1_gram158_run0 : Option (Grid 11) := box36653_1_gram158_run0Rows.map Grid.ofRows
private theorem box36653_1_gram158_run0_eq : (box36653_1_gram157_left.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a6856052405154806520a05260524051548065a8a2854051)) = box36653_1_gram158_run0 := by decide +kernel

private def box36653_1_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram158_run0.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a685605240515480))).map Grid.toRows)
private def box36653_1_gram158_run8 : Option (Grid 11) := box36653_1_gram158_run8Rows.map Grid.ofRows
private theorem box36653_1_gram158_run8_eq : (box36653_1_gram158_run0.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a685605240515480)) = box36653_1_gram158_run8 := by decide +kernel

private def box36653_1_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram158_run8.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086605264a04380652040a6a685a0836052))).map Grid.toRows)
private def box36653_1_gram158_run16 : Option (Grid 11) := box36653_1_gram158_run16Rows.map Grid.ofRows
private theorem box36653_1_gram158_run16_eq : (box36653_1_gram158_run8.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086605264a04380652040a6a685a0836052)) = box36653_1_gram158_run16 := by decide +kernel

private def box36653_1_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram158_run16.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086))).map Grid.toRows)
private def box36653_1_gram158_run24 : Option (Grid 11) := box36653_1_gram158_run24Rows.map Grid.ofRows
private theorem box36653_1_gram158_run24_eq : (box36653_1_gram158_run16.bind (run row36653Orientation.signs 8 0x80646052405150416480643054104086)) = box36653_1_gram158_run24 := by decide +kernel

private theorem box36653_1_gram158_run : box36653_1_gram157_left.bind (run row36653Orientation.signs 32 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a6856052405154806520a05260524051548065a8a2854051) = box36653_1_gram158_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a6856052405154806520a05260524051548065a8a2854051 box36653_1_gram158_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a685605240515480 box36653_1_gram158_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x80646052405150416480643054104086605264a04380652040a6a685a0836052 box36653_1_gram158_run16_eq (box36653_1_gram158_run24_eq)))

def box36653_1_gram158 : Tree 11 := .close 32 0x80646052405150416480643054104086605264a04380652040a6a685a0836052405154806520a386a6856052405154806520a05260524051548065a8a2854051
private theorem box36653_1_gram158_checked : box36653_1_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram157_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram158_run (by decide +kernel)

private def box36653_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram157_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_1_gram159_run0 : Option (Grid 11) := box36653_1_gram159_run0Rows.map Grid.ofRows
private theorem box36653_1_gram159_run0_eq : (box36653_1_gram157_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_1_gram159_run0 := by decide +kernel

private theorem box36653_1_gram159_run : box36653_1_gram157_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_1_gram159_run0 :=
  box36653_1_gram159_run0_eq

private def box36653_1_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram159_run0 0 0 0 5 (182118449849976) false).map Grid.toRows)
private def box36653_1_gram159_left : Option (Grid 11) := box36653_1_gram159_leftRows.map Grid.ofRows
private theorem box36653_1_gram159_left_eq : splitChild? row36653Orientation.signs box36653_1_gram159_run0 0 0 0 5 (182118449849976) false = box36653_1_gram159_left := by decide +kernel

private def box36653_1_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram159_run0 0 0 0 5 (182118449849976) true).map Grid.toRows)
private def box36653_1_gram159_right : Option (Grid 11) := box36653_1_gram159_rightRows.map Grid.ofRows
private theorem box36653_1_gram159_right_eq : splitChild? row36653Orientation.signs box36653_1_gram159_run0 0 0 0 5 (182118449849976) true = box36653_1_gram159_right := by decide +kernel

private def box36653_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram159_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310))).map Grid.toRows)
private def box36653_1_gram160_run0 : Option (Grid 11) := box36653_1_gram160_run0Rows.map Grid.ofRows
private theorem box36653_1_gram160_run0_eq : (box36653_1_gram159_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310)) = box36653_1_gram160_run0 := by decide +kernel

private theorem box36653_1_gram160_run : box36653_1_gram159_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310) = box36653_1_gram160_run0 :=
  box36653_1_gram160_run0_eq

def box36653_1_gram160 : Tree 11 := .close 8 0x853053a8a365a6856582538082505310
private theorem box36653_1_gram160_checked : box36653_1_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram159_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram160_run (by decide +kernel)

private def box36653_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram159_right.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a05260525380531064a8a685a28565823180825081502150))).map Grid.toRows)
private def box36653_1_gram161_run0 : Option (Grid 11) := box36653_1_gram161_run0Rows.map Grid.ofRows
private theorem box36653_1_gram161_run0_eq : (box36653_1_gram159_right.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a05260525380531064a8a685a28565823180825081502150)) = box36653_1_gram161_run0 := by decide +kernel

private def box36653_1_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram161_run0.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a052605253805310))).map Grid.toRows)
private def box36653_1_gram161_run8 : Option (Grid 11) := box36653_1_gram161_run8Rows.map Grid.ofRows
private theorem box36653_1_gram161_run8_eq : (box36653_1_gram161_run0.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a052605253805310)) = box36653_1_gram161_run8 := by decide +kernel

private def box36653_1_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram161_run8.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051))).map Grid.toRows)
private def box36653_1_gram161_run16 : Option (Grid 11) := box36653_1_gram161_run16Rows.map Grid.ofRows
private theorem box36653_1_gram161_run16_eq : (box36653_1_gram161_run8.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051)) = box36653_1_gram161_run16 := by decide +kernel

private def box36653_1_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram161_run16.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a28162))).map Grid.toRows)
private def box36653_1_gram161_run24 : Option (Grid 11) := box36653_1_gram161_run24Rows.map Grid.ofRows
private theorem box36653_1_gram161_run24_eq : (box36653_1_gram161_run16.bind (run row36653Orientation.signs 8 0x10633162613260323261318032603160612060a46184a08360a28162)) = box36653_1_gram161_run24 := by decide +kernel

private def box36653_1_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram161_run24.bind (run row36653Orientation.signs 6 0x106331626132603232613180))).map Grid.toRows)
private def box36653_1_gram161_run32 : Option (Grid 11) := box36653_1_gram161_run32Rows.map Grid.ofRows
private theorem box36653_1_gram161_run32_eq : (box36653_1_gram161_run24.bind (run row36653Orientation.signs 6 0x106331626132603232613180)) = box36653_1_gram161_run32 := by decide +kernel

private theorem box36653_1_gram161_run : box36653_1_gram159_right.bind (run row36653Orientation.signs 38 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a05260525380531064a8a685a28565823180825081502150) = box36653_1_gram161_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a05260525380531064a8a685a28565823180825081502150 box36653_1_gram161_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a052605253805310 box36653_1_gram161_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051 box36653_1_gram161_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x10633162613260323261318032603160612060a46184a08360a28162 box36653_1_gram161_run24_eq (box36653_1_gram161_run32_eq))))

def box36653_1_gram161 : Tree 11 := .close 38 0x10633162613260323261318032603160612060a46184a08360a2816264a06120a38560a46184a08381624051612053a8a3656184a05260525380531064a8a685a28565823180825081502150
private theorem box36653_1_gram161_checked : box36653_1_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram159_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram161_run (by decide +kernel)

def box36653_1_gram159 : Tree 11 := .split 2 0x31808150 0 5 (182118449849976) box36653_1_gram160 box36653_1_gram161
private theorem box36653_1_gram159_checked : box36653_1_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram157_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram159_run box36653_1_gram159_left_eq box36653_1_gram159_right_eq box36653_1_gram160_checked box36653_1_gram161_checked

def box36653_1_gram157 : Tree 11 := .split 0 0x0 5 8 (-117323378788146) box36653_1_gram158 box36653_1_gram159
private theorem box36653_1_gram157_checked : box36653_1_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram156_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram157_run box36653_1_gram157_left_eq box36653_1_gram157_right_eq box36653_1_gram158_checked box36653_1_gram159_checked

private def box36653_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram156_right.bind (run row36653Orientation.signs 5 0x40515480405154804051))).map Grid.toRows)
private def box36653_1_gram162_run0 : Option (Grid 11) := box36653_1_gram162_run0Rows.map Grid.ofRows
private theorem box36653_1_gram162_run0_eq : (box36653_1_gram156_right.bind (run row36653Orientation.signs 5 0x40515480405154804051)) = box36653_1_gram162_run0 := by decide +kernel

private theorem box36653_1_gram162_run : box36653_1_gram156_right.bind (run row36653Orientation.signs 5 0x40515480405154804051) = box36653_1_gram162_run0 :=
  box36653_1_gram162_run0_eq

private def box36653_1_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram162_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram162_left : Option (Grid 11) := box36653_1_gram162_leftRows.map Grid.ofRows
private theorem box36653_1_gram162_left_eq : splitChild? row36653Orientation.signs box36653_1_gram162_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram162_left := by decide +kernel

private def box36653_1_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram162_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram162_right : Option (Grid 11) := box36653_1_gram162_rightRows.map Grid.ofRows
private theorem box36653_1_gram162_right_eq : splitChild? row36653Orientation.signs box36653_1_gram162_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram162_right := by decide +kernel

private def box36653_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram162_left.bind (run row36653Orientation.signs 8 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a052605240515480438065a8a285408540515480))).map Grid.toRows)
private def box36653_1_gram163_run0 : Option (Grid 11) := box36653_1_gram163_run0Rows.map Grid.ofRows
private theorem box36653_1_gram163_run0_eq : (box36653_1_gram162_left.bind (run row36653Orientation.signs 8 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a052605240515480438065a8a285408540515480)) = box36653_1_gram163_run0 := by decide +kernel

private def box36653_1_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram163_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a0526052))).map Grid.toRows)
private def box36653_1_gram163_run8 : Option (Grid 11) := box36653_1_gram163_run8Rows.map Grid.ofRows
private theorem box36653_1_gram163_run8_eq : (box36653_1_gram163_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a0526052)) = box36653_1_gram163_run8 := by decide +kernel

private def box36653_1_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram163_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051438064306520541065a843a640a6a685a083a64360524051))).map Grid.toRows)
private def box36653_1_gram163_run16 : Option (Grid 11) := box36653_1_gram163_run16Rows.map Grid.ofRows
private theorem box36653_1_gram163_run16_eq : (box36653_1_gram163_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051438064306520541065a843a640a6a685a083a64360524051)) = box36653_1_gram163_run16 := by decide +kernel

private def box36653_1_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram163_run16.bind (run row36653Orientation.signs 8 0x408660844063605240514380643065205410))).map Grid.toRows)
private def box36653_1_gram163_run24 : Option (Grid 11) := box36653_1_gram163_run24Rows.map Grid.ofRows
private theorem box36653_1_gram163_run24_eq : (box36653_1_gram163_run16.bind (run row36653Orientation.signs 8 0x408660844063605240514380643065205410)) = box36653_1_gram163_run24 := by decide +kernel

private def box36653_1_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram163_run24.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_1_gram163_run32 : Option (Grid 11) := box36653_1_gram163_run32Rows.map Grid.ofRows
private theorem box36653_1_gram163_run32_eq : (box36653_1_gram163_run24.bind (run row36653Orientation.signs 1 0x4086)) = box36653_1_gram163_run32 := by decide +kernel

private theorem box36653_1_gram163_run : box36653_1_gram162_left.bind (run row36653Orientation.signs 33 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a052605240515480438065a8a285408540515480) = box36653_1_gram163_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a052605240515480438065a8a285408540515480 box36653_1_gram163_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a0526052 box36653_1_gram163_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x40866084406360524051438064306520541065a843a640a6a685a083a64360524051 box36653_1_gram163_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x408660844063605240514380643065205410 box36653_1_gram163_run24_eq (box36653_1_gram163_run32_eq))))

def box36653_1_gram163 : Tree 11 := .close 33 0x40866084406360524051438064306520541065a843a640a6a685a083a6436052405154804380652065a8a384a643a052605240515480438065a8a285408540515480
private theorem box36653_1_gram163_checked : box36653_1_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram162_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram163_run (by decide +kernel)

private theorem box36653_1_gram164_run : box36653_1_gram162_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram162_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram162_right

private def box36653_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram162_right 0 0 0 5 (182118449849976) false).map Grid.toRows)
private def box36653_1_gram164_left : Option (Grid 11) := box36653_1_gram164_leftRows.map Grid.ofRows
private theorem box36653_1_gram164_left_eq : splitChild? row36653Orientation.signs box36653_1_gram162_right 0 0 0 5 (182118449849976) false = box36653_1_gram164_left := by decide +kernel

private def box36653_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram162_right 0 0 0 5 (182118449849976) true).map Grid.toRows)
private def box36653_1_gram164_right : Option (Grid 11) := box36653_1_gram164_rightRows.map Grid.ofRows
private theorem box36653_1_gram164_right_eq : splitChild? row36653Orientation.signs box36653_1_gram162_right 0 0 0 5 (182118449849976) true = box36653_1_gram164_right := by decide +kernel

private def box36653_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram164_left.bind (run row36653Orientation.signs 8 0x4051548061205310321060524051318081502150))).map Grid.toRows)
private def box36653_1_gram165_run0 : Option (Grid 11) := box36653_1_gram165_run0Rows.map Grid.ofRows
private theorem box36653_1_gram165_run0_eq : (box36653_1_gram164_left.bind (run row36653Orientation.signs 8 0x4051548061205310321060524051318081502150)) = box36653_1_gram165_run0 := by decide +kernel

private def box36653_1_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram165_run0.bind (run row36653Orientation.signs 2 0x40515480))).map Grid.toRows)
private def box36653_1_gram165_run8 : Option (Grid 11) := box36653_1_gram165_run8Rows.map Grid.ofRows
private theorem box36653_1_gram165_run8_eq : (box36653_1_gram165_run0.bind (run row36653Orientation.signs 2 0x40515480)) = box36653_1_gram165_run8 := by decide +kernel

private theorem box36653_1_gram165_run : box36653_1_gram164_left.bind (run row36653Orientation.signs 10 0x4051548061205310321060524051318081502150) = box36653_1_gram165_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4051548061205310321060524051318081502150 box36653_1_gram165_run0_eq (box36653_1_gram165_run8_eq)

private def box36653_1_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram165_run8 0 0 0 8 (78446336151048) false).map Grid.toRows)
private def box36653_1_gram165_left : Option (Grid 11) := box36653_1_gram165_leftRows.map Grid.ofRows
private theorem box36653_1_gram165_left_eq : splitChild? row36653Orientation.signs box36653_1_gram165_run8 0 0 0 8 (78446336151048) false = box36653_1_gram165_left := by decide +kernel

private def box36653_1_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram165_run8 0 0 0 8 (78446336151048) true).map Grid.toRows)
private def box36653_1_gram165_right : Option (Grid 11) := box36653_1_gram165_rightRows.map Grid.ofRows
private theorem box36653_1_gram165_right_eq : splitChild? row36653Orientation.signs box36653_1_gram165_run8 0 0 0 8 (78446336151048) true = box36653_1_gram165_right := by decide +kernel

private def box36653_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram165_left.bind (run row36653Orientation.signs 8 0x31626152326165316120321053a8a386a68561846453658260325480538043803280318082508150))).map Grid.toRows)
private def box36653_1_gram166_run0 : Option (Grid 11) := box36653_1_gram166_run0Rows.map Grid.ofRows
private theorem box36653_1_gram166_run0_eq : (box36653_1_gram165_left.bind (run row36653Orientation.signs 8 0x31626152326165316120321053a8a386a68561846453658260325480538043803280318082508150)) = box36653_1_gram166_run0 := by decide +kernel

private def box36653_1_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram166_run0.bind (run row36653Orientation.signs 8 0x31626152326165316120321053a8a386a685618464536582))).map Grid.toRows)
private def box36653_1_gram166_run8 : Option (Grid 11) := box36653_1_gram166_run8Rows.map Grid.ofRows
private theorem box36653_1_gram166_run8_eq : (box36653_1_gram166_run0.bind (run row36653Orientation.signs 8 0x31626152326165316120321053a8a386a685618464536582)) = box36653_1_gram166_run8 := by decide +kernel

private def box36653_1_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram166_run8.bind (run row36653Orientation.signs 4 0x3162615232616531))).map Grid.toRows)
private def box36653_1_gram166_run16 : Option (Grid 11) := box36653_1_gram166_run16Rows.map Grid.ofRows
private theorem box36653_1_gram166_run16_eq : (box36653_1_gram166_run8.bind (run row36653Orientation.signs 4 0x3162615232616531)) = box36653_1_gram166_run16 := by decide +kernel

private theorem box36653_1_gram166_run : box36653_1_gram165_left.bind (run row36653Orientation.signs 20 0x31626152326165316120321053a8a386a68561846453658260325480538043803280318082508150) = box36653_1_gram166_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x31626152326165316120321053a8a386a68561846453658260325480538043803280318082508150 box36653_1_gram166_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x31626152326165316120321053a8a386a685618464536582 box36653_1_gram166_run8_eq (box36653_1_gram166_run16_eq))

def box36653_1_gram166 : Tree 11 := .close 20 0x31626152326165316120321053a8a386a68561846453658260325480538043803280318082508150
private theorem box36653_1_gram166_checked : box36653_1_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram165_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram166_run (by decide +kernel)

private def box36653_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram165_right.bind (run row36653Orientation.signs 8 0x408660844063605265316431438053a8a3846184645365824081548053804380318082508150))).map Grid.toRows)
private def box36653_1_gram167_run0 : Option (Grid 11) := box36653_1_gram167_run0Rows.map Grid.ofRows
private theorem box36653_1_gram167_run0_eq : (box36653_1_gram165_right.bind (run row36653Orientation.signs 8 0x408660844063605265316431438053a8a3846184645365824081548053804380318082508150)) = box36653_1_gram167_run0 := by decide +kernel

private def box36653_1_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram167_run0.bind (run row36653Orientation.signs 8 0x408660844063605265316431438053a8a38461846453))).map Grid.toRows)
private def box36653_1_gram167_run8 : Option (Grid 11) := box36653_1_gram167_run8Rows.map Grid.ofRows
private theorem box36653_1_gram167_run8_eq : (box36653_1_gram167_run0.bind (run row36653Orientation.signs 8 0x408660844063605265316431438053a8a38461846453)) = box36653_1_gram167_run8 := by decide +kernel

private def box36653_1_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram167_run8.bind (run row36653Orientation.signs 3 0x408660844063))).map Grid.toRows)
private def box36653_1_gram167_run16 : Option (Grid 11) := box36653_1_gram167_run16Rows.map Grid.ofRows
private theorem box36653_1_gram167_run16_eq : (box36653_1_gram167_run8.bind (run row36653Orientation.signs 3 0x408660844063)) = box36653_1_gram167_run16 := by decide +kernel

private theorem box36653_1_gram167_run : box36653_1_gram165_right.bind (run row36653Orientation.signs 19 0x408660844063605265316431438053a8a3846184645365824081548053804380318082508150) = box36653_1_gram167_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x408660844063605265316431438053a8a3846184645365824081548053804380318082508150 box36653_1_gram167_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x408660844063605265316431438053a8a38461846453 box36653_1_gram167_run8_eq (box36653_1_gram167_run16_eq))

def box36653_1_gram167 : Tree 11 := .close 19 0x408660844063605265316431438053a8a3846184645365824081548053804380318082508150
private theorem box36653_1_gram167_checked : box36653_1_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram165_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram167_run (by decide +kernel)

def box36653_1_gram165 : Tree 11 := .split 10 0x4051548061205310321060524051318081502150 0 8 (78446336151048) box36653_1_gram166 box36653_1_gram167
private theorem box36653_1_gram165_checked : box36653_1_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram164_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram165_run box36653_1_gram165_left_eq box36653_1_gram165_right_eq box36653_1_gram166_checked box36653_1_gram167_checked

private def box36653_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram164_right.bind (run row36653Orientation.signs 8 0x4051548032605320612060324051548032603210318081502150))).map Grid.toRows)
private def box36653_1_gram168_run0 : Option (Grid 11) := box36653_1_gram168_run0Rows.map Grid.ofRows
private theorem box36653_1_gram168_run0_eq : (box36653_1_gram164_right.bind (run row36653Orientation.signs 8 0x4051548032605320612060324051548032603210318081502150)) = box36653_1_gram168_run0 := by decide +kernel

private def box36653_1_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram168_run0.bind (run row36653Orientation.signs 5 0x40515480326053206120))).map Grid.toRows)
private def box36653_1_gram168_run8 : Option (Grid 11) := box36653_1_gram168_run8Rows.map Grid.ofRows
private theorem box36653_1_gram168_run8_eq : (box36653_1_gram168_run0.bind (run row36653Orientation.signs 5 0x40515480326053206120)) = box36653_1_gram168_run8 := by decide +kernel

private theorem box36653_1_gram168_run : box36653_1_gram164_right.bind (run row36653Orientation.signs 13 0x4051548032605320612060324051548032603210318081502150) = box36653_1_gram168_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4051548032605320612060324051548032603210318081502150 box36653_1_gram168_run0_eq (box36653_1_gram168_run8_eq)

private def box36653_1_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram168_run8 0 0 0 8 (78446336151048) false).map Grid.toRows)
private def box36653_1_gram168_left : Option (Grid 11) := box36653_1_gram168_leftRows.map Grid.ofRows
private theorem box36653_1_gram168_left_eq : splitChild? row36653Orientation.signs box36653_1_gram168_run8 0 0 0 8 (78446336151048) false = box36653_1_gram168_left := by decide +kernel

private def box36653_1_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram168_run8 0 0 0 8 (78446336151048) true).map Grid.toRows)
private def box36653_1_gram168_right : Option (Grid 11) := box36653_1_gram168_rightRows.map Grid.ofRows
private theorem box36653_1_gram168_right_eq : splitChild? row36653Orientation.signs box36653_1_gram168_run8 0 0 0 8 (78446336151048) true = box36653_1_gram168_right := by decide +kernel

private def box36653_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram168_left.bind (run row36653Orientation.signs 8 0x3182816231626132326182413260823061204286618460323261643142316184648343803180825081504210))).map Grid.toRows)
private def box36653_1_gram169_run0 : Option (Grid 11) := box36653_1_gram169_run0Rows.map Grid.ofRows
private theorem box36653_1_gram169_run0_eq : (box36653_1_gram168_left.bind (run row36653Orientation.signs 8 0x3182816231626132326182413260823061204286618460323261643142316184648343803180825081504210)) = box36653_1_gram169_run0 := by decide +kernel

private def box36653_1_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram169_run0.bind (run row36653Orientation.signs 8 0x31828162316261323261824132608230612042866184603232616431))).map Grid.toRows)
private def box36653_1_gram169_run8 : Option (Grid 11) := box36653_1_gram169_run8Rows.map Grid.ofRows
private theorem box36653_1_gram169_run8_eq : (box36653_1_gram169_run0.bind (run row36653Orientation.signs 8 0x31828162316261323261824132608230612042866184603232616431)) = box36653_1_gram169_run8 := by decide +kernel

private def box36653_1_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram169_run8.bind (run row36653Orientation.signs 6 0x318281623162613232618241))).map Grid.toRows)
private def box36653_1_gram169_run16 : Option (Grid 11) := box36653_1_gram169_run16Rows.map Grid.ofRows
private theorem box36653_1_gram169_run16_eq : (box36653_1_gram169_run8.bind (run row36653Orientation.signs 6 0x318281623162613232618241)) = box36653_1_gram169_run16 := by decide +kernel

private theorem box36653_1_gram169_run : box36653_1_gram168_left.bind (run row36653Orientation.signs 22 0x3182816231626132326182413260823061204286618460323261643142316184648343803180825081504210) = box36653_1_gram169_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x3182816231626132326182413260823061204286618460323261643142316184648343803180825081504210 box36653_1_gram169_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x31828162316261323261824132608230612042866184603232616431 box36653_1_gram169_run8_eq (box36653_1_gram169_run16_eq))

def box36653_1_gram169 : Tree 11 := .close 22 0x3182816231626132326182413260823061204286618460323261643142316184648343803180825081504210
private theorem box36653_1_gram169_checked : box36653_1_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram168_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram169_run (by decide +kernel)

private def box36653_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram168_right.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184a3546453405154315380438031808150))).map Grid.toRows)
private def box36653_1_gram170_run0 : Option (Grid 11) := box36653_1_gram170_run0Rows.map Grid.ofRows
private theorem box36653_1_gram170_run0_eq : (box36653_1_gram168_right.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184a3546453405154315380438031808150)) = box36653_1_gram170_run0 := by decide +kernel

private def box36653_1_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram170_run0.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184))).map Grid.toRows)
private def box36653_1_gram170_run8 : Option (Grid 11) := box36653_1_gram170_run8Rows.map Grid.ofRows
private theorem box36653_1_gram170_run8_eq : (box36653_1_gram170_run0.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184)) = box36653_1_gram170_run8 := by decide +kernel

private theorem box36653_1_gram170_run : box36653_1_gram168_right.bind (run row36653Orientation.signs 16 0x40864063605265316431438053a86184a3546453405154315380438031808150) = box36653_1_gram170_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x40864063605265316431438053a86184a3546453405154315380438031808150 box36653_1_gram170_run0_eq (box36653_1_gram170_run8_eq)

def box36653_1_gram170 : Tree 11 := .close 16 0x40864063605265316431438053a86184a3546453405154315380438031808150
private theorem box36653_1_gram170_checked : box36653_1_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram168_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram170_run (by decide +kernel)

def box36653_1_gram168 : Tree 11 := .split 13 0x4051548032605320612060324051548032603210318081502150 0 8 (78446336151048) box36653_1_gram169 box36653_1_gram170
private theorem box36653_1_gram168_checked : box36653_1_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram164_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram168_run box36653_1_gram168_left_eq box36653_1_gram168_right_eq box36653_1_gram169_checked box36653_1_gram170_checked

def box36653_1_gram164 : Tree 11 := .split 0 0x0 0 5 (182118449849976) box36653_1_gram165 box36653_1_gram168
private theorem box36653_1_gram164_checked : box36653_1_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram164_run box36653_1_gram164_left_eq box36653_1_gram164_right_eq box36653_1_gram165_checked box36653_1_gram168_checked

def box36653_1_gram162 : Tree 11 := .split 5 0x40515480405154804051 5 8 (-117323378788146) box36653_1_gram163 box36653_1_gram164
private theorem box36653_1_gram162_checked : box36653_1_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram156_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram162_run box36653_1_gram162_left_eq box36653_1_gram162_right_eq box36653_1_gram163_checked box36653_1_gram164_checked

def box36653_1_gram156 : Tree 11 := .split 0 0x0 0 8 (65487321938682) box36653_1_gram157 box36653_1_gram162
private theorem box36653_1_gram156_checked : box36653_1_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram146_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram156_run box36653_1_gram156_left_eq box36653_1_gram156_right_eq box36653_1_gram157_checked box36653_1_gram162_checked

def box36653_1_gram146 : Tree 11 := .split 0 0x0 0 5 (169159435637610) box36653_1_gram147 box36653_1_gram156
private theorem box36653_1_gram146_checked : box36653_1_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram142_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram146_run box36653_1_gram146_left_eq box36653_1_gram146_right_eq box36653_1_gram147_checked box36653_1_gram156_checked

def box36653_1_gram142 : Tree 11 := .split 1 0xa083 5 8 (-143241407212878) box36653_1_gram143 box36653_1_gram146
private theorem box36653_1_gram142_checked : box36653_1_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram142_run box36653_1_gram142_left_eq box36653_1_gram142_right_eq box36653_1_gram143_checked box36653_1_gram146_checked

def box36653_1_gram128 : Tree 11 := .split 0 0x0 0 8 (39569293513950) box36653_1_gram129 box36653_1_gram142
private theorem box36653_1_gram128_checked : box36653_1_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram102_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram128_run box36653_1_gram128_left_eq box36653_1_gram128_right_eq box36653_1_gram129_checked box36653_1_gram142_checked

def box36653_1_gram102 : Tree 11 := .split 0 0x0 0 5 (143241407212878) box36653_1_gram103 box36653_1_gram128
theorem box36653_1_gram102_checked : box36653_1_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram101_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram102_run box36653_1_gram102_left_eq box36653_1_gram102_right_eq box36653_1_gram103_checked box36653_1_gram128_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
