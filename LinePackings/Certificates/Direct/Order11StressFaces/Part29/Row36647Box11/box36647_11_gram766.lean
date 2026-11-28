module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram740_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_11_gram766_run0 : Option (Grid 11) := box36647_11_gram766_run0Rows.map Grid.ofRows
private theorem box36647_11_gram766_run0_eq : (box36647_11_gram740_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_11_gram766_run0 := by decide +kernel

private theorem box36647_11_gram766_run : box36647_11_gram740_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_11_gram766_run0 :=
  box36647_11_gram766_run0_eq

private def box36647_11_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram766_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
private def box36647_11_gram766_left : Option (Grid 11) := box36647_11_gram766_leftRows.map Grid.ofRows
private theorem box36647_11_gram766_left_eq : splitChild? row36647Orientation.signs box36647_11_gram766_run0 0 0 5 6 (49660330265026) false = box36647_11_gram766_left := by decide +kernel

private def box36647_11_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram766_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
private def box36647_11_gram766_right : Option (Grid 11) := box36647_11_gram766_rightRows.map Grid.ofRows
private theorem box36647_11_gram766_right_eq : splitChild? row36647Orientation.signs box36647_11_gram766_run0 0 0 5 6 (49660330265026) true = box36647_11_gram766_right := by decide +kernel

private def box36647_11_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram766_left.bind (run row36647Orientation.signs 7 0xa465a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_11_gram767_run0 : Option (Grid 11) := box36647_11_gram767_run0Rows.map Grid.ofRows
private theorem box36647_11_gram767_run0_eq : (box36647_11_gram766_left.bind (run row36647Orientation.signs 7 0xa465a26565a2a26565a261a5a265)) = box36647_11_gram767_run0 := by decide +kernel

private theorem box36647_11_gram767_run : box36647_11_gram766_left.bind (run row36647Orientation.signs 7 0xa465a26565a2a26565a261a5a265) = box36647_11_gram767_run0 :=
  box36647_11_gram767_run0_eq

private def box36647_11_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram767_run0 0 0 4 5 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram767_left : Option (Grid 11) := box36647_11_gram767_leftRows.map Grid.ofRows
private theorem box36647_11_gram767_left_eq : splitChild? row36647Orientation.signs box36647_11_gram767_run0 0 0 4 5 (174423483979417) false = box36647_11_gram767_left := by decide +kernel

private def box36647_11_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram767_run0 0 0 4 5 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram767_right : Option (Grid 11) := box36647_11_gram767_rightRows.map Grid.ofRows
private theorem box36647_11_gram767_right_eq : splitChild? row36647Orientation.signs box36647_11_gram767_run0 0 0 4 5 (174423483979417) true = box36647_11_gram767_right := by decide +kernel

private def box36647_11_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram767_left.bind (run row36647Orientation.signs 8 0x615454a2a4626451425142a6a465216521a461946451425142a621a6a46591a46194915465a2))).map Grid.toRows)
private def box36647_11_gram768_run0 : Option (Grid 11) := box36647_11_gram768_run0Rows.map Grid.ofRows
private theorem box36647_11_gram768_run0_eq : (box36647_11_gram767_left.bind (run row36647Orientation.signs 8 0x615454a2a4626451425142a6a465216521a461946451425142a621a6a46591a46194915465a2)) = box36647_11_gram768_run0 := by decide +kernel

private def box36647_11_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram768_run0.bind (run row36647Orientation.signs 8 0x615454a2a4626451425142a6a465216521a461946451))).map Grid.toRows)
private def box36647_11_gram768_run8 : Option (Grid 11) := box36647_11_gram768_run8Rows.map Grid.ofRows
private theorem box36647_11_gram768_run8_eq : (box36647_11_gram768_run0.bind (run row36647Orientation.signs 8 0x615454a2a4626451425142a6a465216521a461946451)) = box36647_11_gram768_run8 := by decide +kernel

private def box36647_11_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram768_run8.bind (run row36647Orientation.signs 3 0x615454a2a462))).map Grid.toRows)
private def box36647_11_gram768_run16 : Option (Grid 11) := box36647_11_gram768_run16Rows.map Grid.ofRows
private theorem box36647_11_gram768_run16_eq : (box36647_11_gram768_run8.bind (run row36647Orientation.signs 3 0x615454a2a462)) = box36647_11_gram768_run16 := by decide +kernel

private theorem box36647_11_gram768_run : box36647_11_gram767_left.bind (run row36647Orientation.signs 19 0x615454a2a4626451425142a6a465216521a461946451425142a621a6a46591a46194915465a2) = box36647_11_gram768_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x615454a2a4626451425142a6a465216521a461946451425142a621a6a46591a46194915465a2 box36647_11_gram768_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x615454a2a4626451425142a6a465216521a461946451 box36647_11_gram768_run8_eq (box36647_11_gram768_run16_eq))

def box36647_11_gram768 : Tree 11 := .close 19 0x615454a2a4626451425142a6a465216521a461946451425142a621a6a46591a46194915465a2
private theorem box36647_11_gram768_checked : box36647_11_gram768.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram767_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram768_run (by decide +kernel)

private def box36647_11_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram767_right.bind (run row36647Orientation.signs 8 0x61a561a4a164a461a16561a46194a46591a4a9649154))).map Grid.toRows)
private def box36647_11_gram769_run0 : Option (Grid 11) := box36647_11_gram769_run0Rows.map Grid.ofRows
private theorem box36647_11_gram769_run0_eq : (box36647_11_gram767_right.bind (run row36647Orientation.signs 8 0x61a561a4a164a461a16561a46194a46591a4a9649154)) = box36647_11_gram769_run0 := by decide +kernel

private def box36647_11_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram769_run0.bind (run row36647Orientation.signs 3 0x61a561a4a164))).map Grid.toRows)
private def box36647_11_gram769_run8 : Option (Grid 11) := box36647_11_gram769_run8Rows.map Grid.ofRows
private theorem box36647_11_gram769_run8_eq : (box36647_11_gram769_run0.bind (run row36647Orientation.signs 3 0x61a561a4a164)) = box36647_11_gram769_run8 := by decide +kernel

private theorem box36647_11_gram769_run : box36647_11_gram767_right.bind (run row36647Orientation.signs 11 0x61a561a4a164a461a16561a46194a46591a4a9649154) = box36647_11_gram769_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61a561a4a164a461a16561a46194a46591a4a9649154 box36647_11_gram769_run0_eq (box36647_11_gram769_run8_eq)

def box36647_11_gram769 : Tree 11 := .close 11 0x61a561a4a164a461a16561a46194a46591a4a9649154
private theorem box36647_11_gram769_checked : box36647_11_gram769.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram767_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram769_run (by decide +kernel)

def box36647_11_gram767 : Tree 11 := .split 7 0xa465a26565a2a26565a261a5a265 4 5 (174423483979417) box36647_11_gram768 box36647_11_gram769
private theorem box36647_11_gram767_checked : box36647_11_gram767.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram766_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram767_run box36647_11_gram767_left_eq box36647_11_gram767_right_eq box36647_11_gram768_checked box36647_11_gram769_checked

private def box36647_11_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram766_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_11_gram770_run0 : Option (Grid 11) := box36647_11_gram770_run0Rows.map Grid.ofRows
private theorem box36647_11_gram770_run0_eq : (box36647_11_gram766_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_11_gram770_run0 := by decide +kernel

private theorem box36647_11_gram770_run : box36647_11_gram766_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_11_gram770_run0 :=
  box36647_11_gram770_run0_eq

private def box36647_11_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram770_run0 0 0 4 5 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram770_left : Option (Grid 11) := box36647_11_gram770_leftRows.map Grid.ofRows
private theorem box36647_11_gram770_left_eq : splitChild? row36647Orientation.signs box36647_11_gram770_run0 0 0 4 5 (174423483979417) false = box36647_11_gram770_left := by decide +kernel

private def box36647_11_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram770_run0 0 0 4 5 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram770_right : Option (Grid 11) := box36647_11_gram770_rightRows.map Grid.ofRows
private theorem box36647_11_gram770_right_eq : splitChild? row36647Orientation.signs box36647_11_gram770_run0 0 0 4 5 (174423483979417) true = box36647_11_gram770_right := by decide +kernel

private def box36647_11_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram770_left.bind (run row36647Orientation.signs 8 0xa961425121546152425121a6619491a4a96191a4619471546152a961745121a691a461949154))).map Grid.toRows)
private def box36647_11_gram771_run0 : Option (Grid 11) := box36647_11_gram771_run0Rows.map Grid.ofRows
private theorem box36647_11_gram771_run0_eq : (box36647_11_gram770_left.bind (run row36647Orientation.signs 8 0xa961425121546152425121a6619491a4a96191a4619471546152a961745121a691a461949154)) = box36647_11_gram771_run0 := by decide +kernel

private def box36647_11_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram771_run0.bind (run row36647Orientation.signs 8 0xa961425121546152425121a6619491a4a96191a46194))).map Grid.toRows)
private def box36647_11_gram771_run8 : Option (Grid 11) := box36647_11_gram771_run8Rows.map Grid.ofRows
private theorem box36647_11_gram771_run8_eq : (box36647_11_gram771_run0.bind (run row36647Orientation.signs 8 0xa961425121546152425121a6619491a4a96191a46194)) = box36647_11_gram771_run8 := by decide +kernel

private def box36647_11_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram771_run8.bind (run row36647Orientation.signs 3 0xa96142512154))).map Grid.toRows)
private def box36647_11_gram771_run16 : Option (Grid 11) := box36647_11_gram771_run16Rows.map Grid.ofRows
private theorem box36647_11_gram771_run16_eq : (box36647_11_gram771_run8.bind (run row36647Orientation.signs 3 0xa96142512154)) = box36647_11_gram771_run16 := by decide +kernel

private theorem box36647_11_gram771_run : box36647_11_gram770_left.bind (run row36647Orientation.signs 19 0xa961425121546152425121a6619491a4a96191a4619471546152a961745121a691a461949154) = box36647_11_gram771_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa961425121546152425121a6619491a4a96191a4619471546152a961745121a691a461949154 box36647_11_gram771_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa961425121546152425121a6619491a4a96191a46194 box36647_11_gram771_run8_eq (box36647_11_gram771_run16_eq))

private def box36647_11_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram771_run16 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram771_left : Option (Grid 11) := box36647_11_gram771_leftRows.map Grid.ofRows
private theorem box36647_11_gram771_left_eq : splitChild? row36647Orientation.signs box36647_11_gram771_run16 0 0 4 6 (-124518222493662) false = box36647_11_gram771_left := by decide +kernel

private def box36647_11_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram771_run16 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram771_right : Option (Grid 11) := box36647_11_gram771_rightRows.map Grid.ofRows
private theorem box36647_11_gram771_right_eq : splitChild? row36647Orientation.signs box36647_11_gram771_run16 0 0 4 6 (-124518222493662) true = box36647_11_gram771_right := by decide +kernel

private def box36647_11_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram771_left.bind (run row36647Orientation.signs 8 0x854181a9a791a9619164825450424251312021a6618481a982a686a4769498649164))).map Grid.toRows)
private def box36647_11_gram772_run0 : Option (Grid 11) := box36647_11_gram772_run0Rows.map Grid.ofRows
private theorem box36647_11_gram772_run0_eq : (box36647_11_gram771_left.bind (run row36647Orientation.signs 8 0x854181a9a791a9619164825450424251312021a6618481a982a686a4769498649164)) = box36647_11_gram772_run0 := by decide +kernel

private def box36647_11_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram772_run0.bind (run row36647Orientation.signs 8 0x854181a9a791a96191648254504242513120))).map Grid.toRows)
private def box36647_11_gram772_run8 : Option (Grid 11) := box36647_11_gram772_run8Rows.map Grid.ofRows
private theorem box36647_11_gram772_run8_eq : (box36647_11_gram772_run0.bind (run row36647Orientation.signs 8 0x854181a9a791a96191648254504242513120)) = box36647_11_gram772_run8 := by decide +kernel

private def box36647_11_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram772_run8.bind (run row36647Orientation.signs 1 0x8541))).map Grid.toRows)
private def box36647_11_gram772_run16 : Option (Grid 11) := box36647_11_gram772_run16Rows.map Grid.ofRows
private theorem box36647_11_gram772_run16_eq : (box36647_11_gram772_run8.bind (run row36647Orientation.signs 1 0x8541)) = box36647_11_gram772_run16 := by decide +kernel

private theorem box36647_11_gram772_run : box36647_11_gram771_left.bind (run row36647Orientation.signs 17 0x854181a9a791a9619164825450424251312021a6618481a982a686a4769498649164) = box36647_11_gram772_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x854181a9a791a9619164825450424251312021a6618481a982a686a4769498649164 box36647_11_gram772_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x854181a9a791a96191648254504242513120 box36647_11_gram772_run8_eq (box36647_11_gram772_run16_eq))

private def box36647_11_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram772_run16 0 0 5 6 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram772_left : Option (Grid 11) := box36647_11_gram772_leftRows.map Grid.ofRows
private theorem box36647_11_gram772_left_eq : splitChild? row36647Orientation.signs box36647_11_gram772_run16 0 0 5 6 (74612961007904) false = box36647_11_gram772_left := by decide +kernel

private def box36647_11_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram772_run16 0 0 5 6 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram772_right : Option (Grid 11) := box36647_11_gram772_rightRows.map Grid.ofRows
private theorem box36647_11_gram772_right_eq : splitChild? row36647Orientation.signs box36647_11_gram772_run16 0 0 5 6 (74612961007904) true = box36647_11_gram772_right := by decide +kernel

private def box36647_11_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram772_left.bind (run row36647Orientation.signs 6 0x615461525461654161546152))).map Grid.toRows)
private def box36647_11_gram773_run0 : Option (Grid 11) := box36647_11_gram773_run0Rows.map Grid.ofRows
private theorem box36647_11_gram773_run0_eq : (box36647_11_gram772_left.bind (run row36647Orientation.signs 6 0x615461525461654161546152)) = box36647_11_gram773_run0 := by decide +kernel

private theorem box36647_11_gram773_run : box36647_11_gram772_left.bind (run row36647Orientation.signs 6 0x615461525461654161546152) = box36647_11_gram773_run0 :=
  box36647_11_gram773_run0_eq

def box36647_11_gram773 : Tree 11 := .close 6 0x615461525461654161546152
private theorem box36647_11_gram773_checked : box36647_11_gram773.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram772_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram773_run (by decide +kernel)

private def box36647_11_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram772_right.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a672a5a265216531849164816486526152))).map Grid.toRows)
private def box36647_11_gram774_run0 : Option (Grid 11) := box36647_11_gram774_run0Rows.map Grid.ofRows
private theorem box36647_11_gram774_run0_eq : (box36647_11_gram772_right.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a672a5a265216531849164816486526152)) = box36647_11_gram774_run0 := by decide +kernel

private def box36647_11_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram774_run0.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a6))).map Grid.toRows)
private def box36647_11_gram774_run8 : Option (Grid 11) := box36647_11_gram774_run8Rows.map Grid.ofRows
private theorem box36647_11_gram774_run8_eq : (box36647_11_gram774_run0.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a6)) = box36647_11_gram774_run8 := by decide +kernel

private def box36647_11_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram774_run8.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461))).map Grid.toRows)
private def box36647_11_gram774_run16 : Option (Grid 11) := box36647_11_gram774_run16Rows.map Grid.ofRows
private theorem box36647_11_gram774_run16_eq : (box36647_11_gram774_run8.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461)) = box36647_11_gram774_run16 := by decide +kernel

private def box36647_11_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram774_run16.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a4))).map Grid.toRows)
private def box36647_11_gram774_run24 : Option (Grid 11) := box36647_11_gram774_run24Rows.map Grid.ofRows
private theorem box36647_11_gram774_run24_eq : (box36647_11_gram774_run16.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a4)) = box36647_11_gram774_run24 := by decide +kernel

private def box36647_11_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram774_run24.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6))).map Grid.toRows)
private def box36647_11_gram774_run32 : Option (Grid 11) := box36647_11_gram774_run32Rows.map Grid.ofRows
private theorem box36647_11_gram774_run32_eq : (box36647_11_gram774_run24.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6)) = box36647_11_gram774_run32 := by decide +kernel

private def box36647_11_gram774_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram774_run32.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a4619361))).map Grid.toRows)
private def box36647_11_gram774_run40 : Option (Grid 11) := box36647_11_gram774_run40Rows.map Grid.ofRows
private theorem box36647_11_gram774_run40_eq : (box36647_11_gram774_run32.bind (run row36647Orientation.signs 8 0x10a440a3a0434382a342a0424391a4619361)) = box36647_11_gram774_run40 := by decide +kernel

private def box36647_11_gram774_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram774_run40.bind (run row36647Orientation.signs 1 0x10a4))).map Grid.toRows)
private def box36647_11_gram774_run48 : Option (Grid 11) := box36647_11_gram774_run48Rows.map Grid.ofRows
private theorem box36647_11_gram774_run48_eq : (box36647_11_gram774_run40.bind (run row36647Orientation.signs 1 0x10a4)) = box36647_11_gram774_run48 := by decide +kernel

private theorem box36647_11_gram774_run : box36647_11_gram772_right.bind (run row36647Orientation.signs 49 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a672a5a265216531849164816486526152) = box36647_11_gram774_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a672a5a265216531849164816486526152 box36647_11_gram774_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a6 box36647_11_gram774_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461 box36647_11_gram774_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a4 box36647_11_gram774_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6 box36647_11_gram774_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x10a440a3a0434382a342a0424391a4619361 box36647_11_gram774_run40_eq (box36647_11_gram774_run48_eq))))))

def box36647_11_gram774 : Tree 11 := .close 49 0x10a440a3a0434382a342a0424391a461936142518241402132403120321063a882a6429621969276a385638592a491a461a43184a264a164437274627691a961a461425140518641854150213120321042a672a5a265216531849164816486526152
private theorem box36647_11_gram774_checked : box36647_11_gram774.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram772_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram774_run (by decide +kernel)

def box36647_11_gram772 : Tree 11 := .split 17 0x854181a9a791a9619164825450424251312021a6618481a982a686a4769498649164 5 6 (74612961007904) box36647_11_gram773 box36647_11_gram774
private theorem box36647_11_gram772_checked : box36647_11_gram772.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram771_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram772_run box36647_11_gram772_left_eq box36647_11_gram772_right_eq box36647_11_gram773_checked box36647_11_gram774_checked

private def box36647_11_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram771_right.bind (run row36647Orientation.signs 2 0xa264a462))).map Grid.toRows)
private def box36647_11_gram775_run0 : Option (Grid 11) := box36647_11_gram775_run0Rows.map Grid.ofRows
private theorem box36647_11_gram775_run0_eq : (box36647_11_gram771_right.bind (run row36647Orientation.signs 2 0xa264a462)) = box36647_11_gram775_run0 := by decide +kernel

private theorem box36647_11_gram775_run : box36647_11_gram771_right.bind (run row36647Orientation.signs 2 0xa264a462) = box36647_11_gram775_run0 :=
  box36647_11_gram775_run0_eq

def box36647_11_gram775 : Tree 11 := .close 2 0xa264a462
private theorem box36647_11_gram775_checked : box36647_11_gram775.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram771_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram775_run (by decide +kernel)

def box36647_11_gram771 : Tree 11 := .split 19 0xa961425121546152425121a6619491a4a96191a4619471546152a961745121a691a461949154 4 6 (-124518222493662) box36647_11_gram772 box36647_11_gram775
private theorem box36647_11_gram771_checked : box36647_11_gram771.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram770_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram771_run box36647_11_gram771_left_eq box36647_11_gram771_right_eq box36647_11_gram772_checked box36647_11_gram775_checked

private def box36647_11_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram770_right.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541))).map Grid.toRows)
private def box36647_11_gram776_run0 : Option (Grid 11) := box36647_11_gram776_run0Rows.map Grid.ofRows
private theorem box36647_11_gram776_run0_eq : (box36647_11_gram770_right.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541)) = box36647_11_gram776_run0 := by decide +kernel

private def box36647_11_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run0.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a4))).map Grid.toRows)
private def box36647_11_gram776_run8 : Option (Grid 11) := box36647_11_gram776_run8Rows.map Grid.ofRows
private theorem box36647_11_gram776_run8_eq : (box36647_11_gram776_run0.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a4)) = box36647_11_gram776_run8 := by decide +kernel

private def box36647_11_gram776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run8.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4))).map Grid.toRows)
private def box36647_11_gram776_run16 : Option (Grid 11) := box36647_11_gram776_run16Rows.map Grid.ofRows
private theorem box36647_11_gram776_run16_eq : (box36647_11_gram776_run8.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4)) = box36647_11_gram776_run16 := by decide +kernel

private def box36647_11_gram776_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run16.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a4))).map Grid.toRows)
private def box36647_11_gram776_run24 : Option (Grid 11) := box36647_11_gram776_run24Rows.map Grid.ofRows
private theorem box36647_11_gram776_run24_eq : (box36647_11_gram776_run16.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a4)) = box36647_11_gram776_run24 := by decide +kernel

private def box36647_11_gram776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run24.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a4613120))).map Grid.toRows)
private def box36647_11_gram776_run32 : Option (Grid 11) := box36647_11_gram776_run32Rows.map Grid.ofRows
private theorem box36647_11_gram776_run32_eq : (box36647_11_gram776_run24.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a4613120)) = box36647_11_gram776_run32 := by decide +kernel

private def box36647_11_gram776_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run32.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a821767165))).map Grid.toRows)
private def box36647_11_gram776_run40 : Option (Grid 11) := box36647_11_gram776_run40Rows.map Grid.ofRows
private theorem box36647_11_gram776_run40_eq : (box36647_11_gram776_run32.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a821767165)) = box36647_11_gram776_run40 := by decide +kernel

private def box36647_11_gram776_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run40.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391))).map Grid.toRows)
private def box36647_11_gram776_run48 : Option (Grid 11) := box36647_11_gram776_run48Rows.map Grid.ofRows
private theorem box36647_11_gram776_run48_eq : (box36647_11_gram776_run40.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391)) = box36647_11_gram776_run48 := by decide +kernel

private def box36647_11_gram776_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run48.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a4))).map Grid.toRows)
private def box36647_11_gram776_run56 : Option (Grid 11) := box36647_11_gram776_run56Rows.map Grid.ofRows
private theorem box36647_11_gram776_run56_eq : (box36647_11_gram776_run48.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a4)) = box36647_11_gram776_run56 := by decide +kernel

private def box36647_11_gram776_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run56.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120))).map Grid.toRows)
private def box36647_11_gram776_run64 : Option (Grid 11) := box36647_11_gram776_run64Rows.map Grid.ofRows
private theorem box36647_11_gram776_run64_eq : (box36647_11_gram776_run56.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120)) = box36647_11_gram776_run64 := by decide +kernel

private def box36647_11_gram776_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run64.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a48672))).map Grid.toRows)
private def box36647_11_gram776_run72 : Option (Grid 11) := box36647_11_gram776_run72Rows.map Grid.ofRows
private theorem box36647_11_gram776_run72_eq : (box36647_11_gram776_run64.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a48672)) = box36647_11_gram776_run72 := by decide +kernel

private def box36647_11_gram776_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run72.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a6))).map Grid.toRows)
private def box36647_11_gram776_run80 : Option (Grid 11) := box36647_11_gram776_run80Rows.map Grid.ofRows
private theorem box36647_11_gram776_run80_eq : (box36647_11_gram776_run72.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a6)) = box36647_11_gram776_run80 := by decide +kernel

private def box36647_11_gram776_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run80.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a1))).map Grid.toRows)
private def box36647_11_gram776_run88 : Option (Grid 11) := box36647_11_gram776_run88Rows.map Grid.ofRows
private theorem box36647_11_gram776_run88_eq : (box36647_11_gram776_run80.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a1)) = box36647_11_gram776_run88 := by decide +kernel

private def box36647_11_gram776_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run88.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a8827631762176))).map Grid.toRows)
private def box36647_11_gram776_run96 : Option (Grid 11) := box36647_11_gram776_run96Rows.map Grid.ofRows
private theorem box36647_11_gram776_run96_eq : (box36647_11_gram776_run88.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594637287323120321063a8827631762176)) = box36647_11_gram776_run96 := by decide +kernel

private def box36647_11_gram776_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run96.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594))).map Grid.toRows)
private def box36647_11_gram776_run104 : Option (Grid 11) := box36647_11_gram776_run104Rows.map Grid.ofRows
private theorem box36647_11_gram776_run104_eq : (box36647_11_gram776_run96.bind (run row36647Orientation.signs 8 0x3120321031a99376327621767685728591a48594)) = box36647_11_gram776_run104 := by decide +kernel

private def box36647_11_gram776_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram776_run104.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_11_gram776_run112 : Option (Grid 11) := box36647_11_gram776_run112Rows.map Grid.ofRows
private theorem box36647_11_gram776_run112_eq : (box36647_11_gram776_run104.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_11_gram776_run112 := by decide +kernel

private theorem box36647_11_gram776_run : box36647_11_gram770_right.bind (run row36647Orientation.signs 114 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541) = box36647_11_gram776_run112 :=
  run_from_eq row36647Orientation.signs 8 106 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541 box36647_11_gram776_run0_eq (run_from_eq row36647Orientation.signs 8 98 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a4 box36647_11_gram776_run8_eq (run_from_eq row36647Orientation.signs 8 90 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4 box36647_11_gram776_run16_eq (run_from_eq row36647Orientation.signs 8 82 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a4 box36647_11_gram776_run24_eq (run_from_eq row36647Orientation.signs 8 74 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a4613120 box36647_11_gram776_run32_eq (run_from_eq row36647Orientation.signs 8 66 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a821767165 box36647_11_gram776_run40_eq (run_from_eq row36647Orientation.signs 8 58 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391 box36647_11_gram776_run48_eq (run_from_eq row36647Orientation.signs 8 50 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a4 box36647_11_gram776_run56_eq (run_from_eq row36647Orientation.signs 8 42 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120 box36647_11_gram776_run64_eq (run_from_eq row36647Orientation.signs 8 34 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a48672 box36647_11_gram776_run72_eq (run_from_eq row36647Orientation.signs 8 26 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a6 box36647_11_gram776_run80_eq (run_from_eq row36647Orientation.signs 8 18 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a1 box36647_11_gram776_run88_eq (run_from_eq row36647Orientation.signs 8 10 0x3120321031a99376327621767685728591a48594637287323120321063a8827631762176 box36647_11_gram776_run96_eq (run_from_eq row36647Orientation.signs 8 2 0x3120321031a99376327621767685728591a48594 box36647_11_gram776_run104_eq (box36647_11_gram776_run112_eq))))))))))))))

def box36647_11_gram776 : Tree 11 := .close 114 0x3120321031a99376327621767685728591a48594637287323120321063a88276317621768675a475716598a461a48594873295a17691a391a96174613120321063a882a631762176a475716598a491a461a4867293726372a34287327691746142513120321063a882a631762176a475716586a491a461a4825463724372a7917691a391a961a46174614251312063a82176716586a491a461a47691a391a961a461312021a6716591a461a47691a461716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541
private theorem box36647_11_gram776_checked : box36647_11_gram776.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram770_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram776_run (by decide +kernel)

def box36647_11_gram770 : Tree 11 := .split 3 0x42a6a2656152 4 5 (174423483979417) box36647_11_gram771 box36647_11_gram776
private theorem box36647_11_gram770_checked : box36647_11_gram770.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram766_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram770_run box36647_11_gram770_left_eq box36647_11_gram770_right_eq box36647_11_gram771_checked box36647_11_gram776_checked

def box36647_11_gram766 : Tree 11 := .split 1 0xa964 5 6 (49660330265026) box36647_11_gram767 box36647_11_gram770
theorem box36647_11_gram766_checked : box36647_11_gram766.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram740_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram766_run box36647_11_gram766_left_eq box36647_11_gram766_right_eq box36647_11_gram767_checked box36647_11_gram770_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
