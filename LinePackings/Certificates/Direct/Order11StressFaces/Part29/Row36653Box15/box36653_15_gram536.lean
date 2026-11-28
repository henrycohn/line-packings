module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram535_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram536_run0 : Option (Grid 11) := box36653_15_gram536_run0Rows.map Grid.ofRows
private theorem box36653_15_gram536_run0_eq : (box36653_15_gram535_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram536_run0 := by decide +kernel

private theorem box36653_15_gram536_run : box36653_15_gram535_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram536_run0 :=
  box36653_15_gram536_run0_eq

private def box36653_15_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram536_run0 0 0 0 8 (151981013213558) false).map Grid.toRows)
private def box36653_15_gram536_left : Option (Grid 11) := box36653_15_gram536_leftRows.map Grid.ofRows
private theorem box36653_15_gram536_left_eq : splitChild? row36653Orientation.signs box36653_15_gram536_run0 0 0 0 8 (151981013213558) false = box36653_15_gram536_left := by decide +kernel

private def box36653_15_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram536_run0 0 0 0 8 (151981013213558) true).map Grid.toRows)
private def box36653_15_gram536_right : Option (Grid 11) := box36653_15_gram536_rightRows.map Grid.ofRows
private theorem box36653_15_gram536_right_eq : splitChild? row36653Orientation.signs box36653_15_gram536_run0 0 0 0 8 (151981013213558) true = box36653_15_gram536_right := by decide +kernel

private def box36653_15_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram536_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram537_run0 : Option (Grid 11) := box36653_15_gram537_run0Rows.map Grid.ofRows
private theorem box36653_15_gram537_run0_eq : (box36653_15_gram536_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram537_run0 := by decide +kernel

private theorem box36653_15_gram537_run : box36653_15_gram536_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram537_run0 :=
  box36653_15_gram537_run0_eq

private def box36653_15_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram537_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram537_left : Option (Grid 11) := box36653_15_gram537_leftRows.map Grid.ofRows
private theorem box36653_15_gram537_left_eq : splitChild? row36653Orientation.signs box36653_15_gram537_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram537_left := by decide +kernel

private def box36653_15_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram537_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram537_right : Option (Grid 11) := box36653_15_gram537_rightRows.map Grid.ofRows
private theorem box36653_15_gram537_right_eq : splitChild? row36653Orientation.signs box36653_15_gram537_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram537_right := by decide +kernel

private def box36653_15_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram537_left.bind (run row36653Orientation.signs 5 0xa051a15454a860526580))).map Grid.toRows)
private def box36653_15_gram538_run0 : Option (Grid 11) := box36653_15_gram538_run0Rows.map Grid.ofRows
private theorem box36653_15_gram538_run0_eq : (box36653_15_gram537_left.bind (run row36653Orientation.signs 5 0xa051a15454a860526580)) = box36653_15_gram538_run0 := by decide +kernel

private theorem box36653_15_gram538_run : box36653_15_gram537_left.bind (run row36653Orientation.signs 5 0xa051a15454a860526580) = box36653_15_gram538_run0 :=
  box36653_15_gram538_run0_eq

private def box36653_15_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram538_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram538_left : Option (Grid 11) := box36653_15_gram538_leftRows.map Grid.ofRows
private theorem box36653_15_gram538_left_eq : splitChild? row36653Orientation.signs box36653_15_gram538_run0 0 0 0 5 (127423732327198) false = box36653_15_gram538_left := by decide +kernel

private def box36653_15_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram538_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram538_right : Option (Grid 11) := box36653_15_gram538_rightRows.map Grid.ofRows
private theorem box36653_15_gram538_right_eq : splitChild? row36653Orientation.signs box36653_15_gram538_run0 0 0 0 5 (127423732327198) true = box36653_15_gram538_right := by decide +kernel

private def box36653_15_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram538_left.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_15_gram539_run0 : Option (Grid 11) := box36653_15_gram539_run0Rows.map Grid.ofRows
private theorem box36653_15_gram539_run0_eq : (box36653_15_gram538_left.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_15_gram539_run0 := by decide +kernel

private theorem box36653_15_gram539_run : box36653_15_gram538_left.bind (run row36653Orientation.signs 2 0x81502150) = box36653_15_gram539_run0 :=
  box36653_15_gram539_run0_eq

private def box36653_15_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram539_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram539_left : Option (Grid 11) := box36653_15_gram539_leftRows.map Grid.ofRows
private theorem box36653_15_gram539_left_eq : splitChild? row36653Orientation.signs box36653_15_gram539_run0 0 0 0 8 (127423732327198) false = box36653_15_gram539_left := by decide +kernel

private def box36653_15_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram539_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram539_right : Option (Grid 11) := box36653_15_gram539_rightRows.map Grid.ofRows
private theorem box36653_15_gram539_right_eq : splitChild? row36653Orientation.signs box36653_15_gram539_run0 0 0 0 8 (127423732327198) true = box36653_15_gram539_right := by decide +kernel

private def box36653_15_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram539_left.bind (run row36653Orientation.signs 5 0xa054a052a28531808210))).map Grid.toRows)
private def box36653_15_gram540_run0 : Option (Grid 11) := box36653_15_gram540_run0Rows.map Grid.ofRows
private theorem box36653_15_gram540_run0_eq : (box36653_15_gram539_left.bind (run row36653Orientation.signs 5 0xa054a052a28531808210)) = box36653_15_gram540_run0 := by decide +kernel

private theorem box36653_15_gram540_run : box36653_15_gram539_left.bind (run row36653Orientation.signs 5 0xa054a052a28531808210) = box36653_15_gram540_run0 :=
  box36653_15_gram540_run0_eq

private def box36653_15_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram540_run0 0 0 5 8 (-176538294099918) false).map Grid.toRows)
private def box36653_15_gram540_left : Option (Grid 11) := box36653_15_gram540_leftRows.map Grid.ofRows
private theorem box36653_15_gram540_left_eq : splitChild? row36653Orientation.signs box36653_15_gram540_run0 0 0 5 8 (-176538294099918) false = box36653_15_gram540_left := by decide +kernel

private def box36653_15_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram540_run0 0 0 5 8 (-176538294099918) true).map Grid.toRows)
private def box36653_15_gram540_right : Option (Grid 11) := box36653_15_gram540_rightRows.map Grid.ofRows
private theorem box36653_15_gram540_right_eq : splitChild? row36653Orientation.signs box36653_15_gram540_run0 0 0 5 8 (-176538294099918) true = box36653_15_gram540_right := by decide +kernel

private def box36653_15_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram540_left.bind (run row36653Orientation.signs 8 0xa520a21050a4a254a154a054a083a360a340541042104085a08360524381a321658031808150))).map Grid.toRows)
private def box36653_15_gram541_run0 : Option (Grid 11) := box36653_15_gram541_run0Rows.map Grid.ofRows
private theorem box36653_15_gram541_run0_eq : (box36653_15_gram540_left.bind (run row36653Orientation.signs 8 0xa520a21050a4a254a154a054a083a360a340541042104085a08360524381a321658031808150)) = box36653_15_gram541_run0 := by decide +kernel

private def box36653_15_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram541_run0.bind (run row36653Orientation.signs 8 0xa520a21050a4a254a154a054a083a360a34054104210))).map Grid.toRows)
private def box36653_15_gram541_run8 : Option (Grid 11) := box36653_15_gram541_run8Rows.map Grid.ofRows
private theorem box36653_15_gram541_run8_eq : (box36653_15_gram541_run0.bind (run row36653Orientation.signs 8 0xa520a21050a4a254a154a054a083a360a34054104210)) = box36653_15_gram541_run8 := by decide +kernel

private def box36653_15_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram541_run8.bind (run row36653Orientation.signs 3 0xa520a21050a4))).map Grid.toRows)
private def box36653_15_gram541_run16 : Option (Grid 11) := box36653_15_gram541_run16Rows.map Grid.ofRows
private theorem box36653_15_gram541_run16_eq : (box36653_15_gram541_run8.bind (run row36653Orientation.signs 3 0xa520a21050a4)) = box36653_15_gram541_run16 := by decide +kernel

private theorem box36653_15_gram541_run : box36653_15_gram540_left.bind (run row36653Orientation.signs 19 0xa520a21050a4a254a154a054a083a360a340541042104085a08360524381a321658031808150) = box36653_15_gram541_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa520a21050a4a254a154a054a083a360a340541042104085a08360524381a321658031808150 box36653_15_gram541_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa520a21050a4a254a154a054a083a360a34054104210 box36653_15_gram541_run8_eq (box36653_15_gram541_run16_eq))

def box36653_15_gram541 : Tree 11 := .close 19 0xa520a21050a4a254a154a054a083a360a340541042104085a08360524381a321658031808150
private theorem box36653_15_gram541_checked : box36653_15_gram541.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram540_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram541_run (by decide +kernel)

private def box36653_15_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram540_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a321a685a285))).map Grid.toRows)
private def box36653_15_gram542_run0 : Option (Grid 11) := box36653_15_gram542_run0Rows.map Grid.ofRows
private theorem box36653_15_gram542_run0_eq : (box36653_15_gram540_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a321a685a285)) = box36653_15_gram542_run0 := by decide +kernel

private def box36653_15_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram542_run0.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_15_gram542_run8 : Option (Grid 11) := box36653_15_gram542_run8Rows.map Grid.ofRows
private theorem box36653_15_gram542_run8_eq : (box36653_15_gram542_run0.bind (run row36653Orientation.signs 1 0xa450)) = box36653_15_gram542_run8 := by decide +kernel

private theorem box36653_15_gram542_run : box36653_15_gram540_right.bind (run row36653Orientation.signs 9 0xa450541040a5a083a360a083a321a685a285) = box36653_15_gram542_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa450541040a5a083a360a083a321a685a285 box36653_15_gram542_run0_eq (box36653_15_gram542_run8_eq)

def box36653_15_gram542 : Tree 11 := .close 9 0xa450541040a5a083a360a083a321a685a285
private theorem box36653_15_gram542_checked : box36653_15_gram542.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram540_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram542_run (by decide +kernel)

def box36653_15_gram540 : Tree 11 := .split 5 0xa054a052a28531808210 5 8 (-176538294099918) box36653_15_gram541 box36653_15_gram542
private theorem box36653_15_gram540_checked : box36653_15_gram540.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram539_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram540_run box36653_15_gram540_left_eq box36653_15_gram540_right_eq box36653_15_gram541_checked box36653_15_gram542_checked

private def box36653_15_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram539_right.bind (run row36653Orientation.signs 8 0xa450a083a360a685a054a083a0526052a3424380326054104210a285408565808210))).map Grid.toRows)
private def box36653_15_gram543_run0 : Option (Grid 11) := box36653_15_gram543_run0Rows.map Grid.ofRows
private theorem box36653_15_gram543_run0_eq : (box36653_15_gram539_right.bind (run row36653Orientation.signs 8 0xa450a083a360a685a054a083a0526052a3424380326054104210a285408565808210)) = box36653_15_gram543_run0 := by decide +kernel

private def box36653_15_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram543_run0.bind (run row36653Orientation.signs 8 0xa450a083a360a685a054a083a0526052a342))).map Grid.toRows)
private def box36653_15_gram543_run8 : Option (Grid 11) := box36653_15_gram543_run8Rows.map Grid.ofRows
private theorem box36653_15_gram543_run8_eq : (box36653_15_gram543_run0.bind (run row36653Orientation.signs 8 0xa450a083a360a685a054a083a0526052a342)) = box36653_15_gram543_run8 := by decide +kernel

private def box36653_15_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram543_run8.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_15_gram543_run16 : Option (Grid 11) := box36653_15_gram543_run16Rows.map Grid.ofRows
private theorem box36653_15_gram543_run16_eq : (box36653_15_gram543_run8.bind (run row36653Orientation.signs 1 0xa450)) = box36653_15_gram543_run16 := by decide +kernel

private theorem box36653_15_gram543_run : box36653_15_gram539_right.bind (run row36653Orientation.signs 17 0xa450a083a360a685a054a083a0526052a3424380326054104210a285408565808210) = box36653_15_gram543_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa450a083a360a685a054a083a0526052a3424380326054104210a285408565808210 box36653_15_gram543_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa450a083a360a685a054a083a0526052a342 box36653_15_gram543_run8_eq (box36653_15_gram543_run16_eq))

def box36653_15_gram543 : Tree 11 := .close 17 0xa450a083a360a685a054a083a0526052a3424380326054104210a285408565808210
private theorem box36653_15_gram543_checked : box36653_15_gram543.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram539_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram543_run (by decide +kernel)

def box36653_15_gram539 : Tree 11 := .split 2 0x81502150 0 8 (127423732327198) box36653_15_gram540 box36653_15_gram543
private theorem box36653_15_gram539_checked : box36653_15_gram539.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram538_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram539_run box36653_15_gram539_left_eq box36653_15_gram539_right_eq box36653_15_gram540_checked box36653_15_gram543_checked

private def box36653_15_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram538_right.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a054826064506520541040856052405165802150))).map Grid.toRows)
private def box36653_15_gram544_run0 : Option (Grid 11) := box36653_15_gram544_run0Rows.map Grid.ofRows
private theorem box36653_15_gram544_run0_eq : (box36653_15_gram538_right.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a054826064506520541040856052405165802150)) = box36653_15_gram544_run0 := by decide +kernel

private def box36653_15_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram544_run0.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a0548260))).map Grid.toRows)
private def box36653_15_gram544_run8 : Option (Grid 11) := box36653_15_gram544_run8Rows.map Grid.ofRows
private theorem box36653_15_gram544_run8_eq : (box36653_15_gram544_run0.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a0548260)) = box36653_15_gram544_run8 := by decide +kernel

private def box36653_15_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram544_run8.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054))).map Grid.toRows)
private def box36653_15_gram544_run16 : Option (Grid 11) := box36653_15_gram544_run16Rows.map Grid.ofRows
private theorem box36653_15_gram544_run16_eq : (box36653_15_gram544_run8.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054)) = box36653_15_gram544_run16 := by decide +kernel

private def box36653_15_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram544_run16.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a0))).map Grid.toRows)
private def box36653_15_gram544_run24 : Option (Grid 11) := box36653_15_gram544_run24Rows.map Grid.ofRows
private theorem box36653_15_gram544_run24_eq : (box36653_15_gram544_run16.bind (run row36653Orientation.signs 8 0xa650a6406520408650a4a0548054a0836052405265a0)) = box36653_15_gram544_run24 := by decide +kernel

private def box36653_15_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram544_run24.bind (run row36653Orientation.signs 3 0xa650a6406520))).map Grid.toRows)
private def box36653_15_gram544_run32 : Option (Grid 11) := box36653_15_gram544_run32Rows.map Grid.ofRows
private theorem box36653_15_gram544_run32_eq : (box36653_15_gram544_run24.bind (run row36653Orientation.signs 3 0xa650a6406520)) = box36653_15_gram544_run32 := by decide +kernel

private theorem box36653_15_gram544_run : box36653_15_gram538_right.bind (run row36653Orientation.signs 35 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a054826064506520541040856052405165802150) = box36653_15_gram544_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a054826064506520541040856052405165802150 box36653_15_gram544_run0_eq (run_from_eq row36653Orientation.signs 8 19 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a0548260 box36653_15_gram544_run8_eq (run_from_eq row36653Orientation.signs 8 11 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054 box36653_15_gram544_run16_eq (run_from_eq row36653Orientation.signs 8 3 0xa650a6406520408650a4a0548054a0836052405265a0 box36653_15_gram544_run24_eq (box36653_15_gram544_run32_eq))))

def box36653_15_gram544 : Tree 11 := .close 35 0xa650a6406520408650a4a0548054a0836052405265a054a0a360a450a640428640a58254a054a083a360541042104086a685a054826064506520541040856052405165802150
private theorem box36653_15_gram544_checked : box36653_15_gram544.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram538_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram544_run (by decide +kernel)

def box36653_15_gram538 : Tree 11 := .split 5 0xa051a15454a860526580 0 5 (127423732327198) box36653_15_gram539 box36653_15_gram544
private theorem box36653_15_gram538_checked : box36653_15_gram538.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram537_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram538_run box36653_15_gram538_left_eq box36653_15_gram538_right_eq box36653_15_gram539_checked box36653_15_gram544_checked

private theorem box36653_15_gram545_run : box36653_15_gram537_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram537_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram537_right

private def box36653_15_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram537_right 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram545_left : Option (Grid 11) := box36653_15_gram545_leftRows.map Grid.ofRows
private theorem box36653_15_gram545_left_eq : splitChild? row36653Orientation.signs box36653_15_gram537_right 0 0 0 5 (127423732327198) false = box36653_15_gram545_left := by decide +kernel

private def box36653_15_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram537_right 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram545_right : Option (Grid 11) := box36653_15_gram545_rightRows.map Grid.ofRows
private theorem box36653_15_gram545_right_eq : splitChild? row36653Orientation.signs box36653_15_gram537_right 0 0 0 5 (127423732327198) true = box36653_15_gram545_right := by decide +kernel

private def box36653_15_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram545_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram546_run0 : Option (Grid 11) := box36653_15_gram546_run0Rows.map Grid.ofRows
private theorem box36653_15_gram546_run0_eq : (box36653_15_gram545_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram546_run0 := by decide +kernel

private theorem box36653_15_gram546_run : box36653_15_gram545_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram546_run0 :=
  box36653_15_gram546_run0_eq

private def box36653_15_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram546_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram546_left : Option (Grid 11) := box36653_15_gram546_leftRows.map Grid.ofRows
private theorem box36653_15_gram546_left_eq : splitChild? row36653Orientation.signs box36653_15_gram546_run0 0 0 0 8 (127423732327198) false = box36653_15_gram546_left := by decide +kernel

private def box36653_15_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram546_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram546_right : Option (Grid 11) := box36653_15_gram546_rightRows.map Grid.ofRows
private theorem box36653_15_gram546_right_eq : splitChild? row36653Orientation.signs box36653_15_gram546_run0 0 0 0 8 (127423732327198) true = box36653_15_gram546_right := by decide +kernel

private def box36653_15_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram546_left.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_15_gram547_run0 : Option (Grid 11) := box36653_15_gram547_run0Rows.map Grid.ofRows
private theorem box36653_15_gram547_run0_eq : (box36653_15_gram546_left.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_15_gram547_run0 := by decide +kernel

private theorem box36653_15_gram547_run : box36653_15_gram546_left.bind (run row36653Orientation.signs 2 0x82108150) = box36653_15_gram547_run0 :=
  box36653_15_gram547_run0_eq

private def box36653_15_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram547_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram547_left : Option (Grid 11) := box36653_15_gram547_leftRows.map Grid.ofRows
private theorem box36653_15_gram547_left_eq : splitChild? row36653Orientation.signs box36653_15_gram547_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram547_left := by decide +kernel

private def box36653_15_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram547_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram547_right : Option (Grid 11) := box36653_15_gram547_rightRows.map Grid.ofRows
private theorem box36653_15_gram547_right_eq : splitChild? row36653Orientation.signs box36653_15_gram547_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram547_right := by decide +kernel

private def box36653_15_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram547_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150))).map Grid.toRows)
private def box36653_15_gram548_run0 : Option (Grid 11) := box36653_15_gram548_run0Rows.map Grid.ofRows
private theorem box36653_15_gram548_run0_eq : (box36653_15_gram547_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150)) = box36653_15_gram548_run0 := by decide +kernel

private theorem box36653_15_gram548_run : box36653_15_gram547_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150) = box36653_15_gram548_run0 :=
  box36653_15_gram548_run0_eq

private def box36653_15_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram548_run0 0 0 0 5 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram548_left : Option (Grid 11) := box36653_15_gram548_leftRows.map Grid.ofRows
private theorem box36653_15_gram548_left_eq : splitChild? row36653Orientation.signs box36653_15_gram548_run0 0 0 0 5 (115145091884018) false = box36653_15_gram548_left := by decide +kernel

private def box36653_15_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram548_run0 0 0 0 5 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram548_right : Option (Grid 11) := box36653_15_gram548_rightRows.map Grid.ofRows
private theorem box36653_15_gram548_right_eq : splitChild? row36653Orientation.signs box36653_15_gram548_run0 0 0 0 5 (115145091884018) true = box36653_15_gram548_right := by decide +kernel

private def box36653_15_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram548_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a120a085a052318081502150))).map Grid.toRows)
private def box36653_15_gram549_run0 : Option (Grid 11) := box36653_15_gram549_run0Rows.map Grid.ofRows
private theorem box36653_15_gram549_run0_eq : (box36653_15_gram548_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a120a085a052318081502150)) = box36653_15_gram549_run0 := by decide +kernel

private def box36653_15_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram549_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_15_gram549_run8 : Option (Grid 11) := box36653_15_gram549_run8Rows.map Grid.ofRows
private theorem box36653_15_gram549_run8_eq : (box36653_15_gram549_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_15_gram549_run8 := by decide +kernel

private theorem box36653_15_gram549_run : box36653_15_gram548_left.bind (run row36653Orientation.signs 9 0x80a5a083a321a120a085a052318081502150) = box36653_15_gram549_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a083a321a120a085a052318081502150 box36653_15_gram549_run0_eq (box36653_15_gram549_run8_eq)

def box36653_15_gram549 : Tree 11 := .close 9 0x80a5a083a321a120a085a052318081502150
private theorem box36653_15_gram549_checked : box36653_15_gram549.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram548_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram549_run (by decide +kernel)

private def box36653_15_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram548_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a08360524051a32165803180825081502150))).map Grid.toRows)
private def box36653_15_gram550_run0 : Option (Grid 11) := box36653_15_gram550_run0Rows.map Grid.ofRows
private theorem box36653_15_gram550_run0_eq : (box36653_15_gram548_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a08360524051a32165803180825081502150)) = box36653_15_gram550_run0 := by decide +kernel

private def box36653_15_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram550_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a083))).map Grid.toRows)
private def box36653_15_gram550_run8 : Option (Grid 11) := box36653_15_gram550_run8Rows.map Grid.ofRows
private theorem box36653_15_gram550_run8_eq : (box36653_15_gram550_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a083)) = box36653_15_gram550_run8 := by decide +kernel

private def box36653_15_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram550_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a32154804380))).map Grid.toRows)
private def box36653_15_gram550_run16 : Option (Grid 11) := box36653_15_gram550_run16Rows.map Grid.ofRows
private theorem box36653_15_gram550_run16_eq : (box36653_15_gram550_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a32154804380)) = box36653_15_gram550_run16 := by decide +kernel

private def box36653_15_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram550_run16.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120))).map Grid.toRows)
private def box36653_15_gram550_run24 : Option (Grid 11) := box36653_15_gram550_run24Rows.map Grid.ofRows
private theorem box36653_15_gram550_run24_eq : (box36653_15_gram550_run16.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120)) = box36653_15_gram550_run24 := by decide +kernel

private def box36653_15_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram550_run24.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a36031504210))).map Grid.toRows)
private def box36653_15_gram550_run32 : Option (Grid 11) := box36653_15_gram550_run32Rows.map Grid.ofRows
private theorem box36653_15_gram550_run32_eq : (box36653_15_gram550_run24.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a36031504210)) = box36653_15_gram550_run32 := by decide +kernel

private def box36653_15_gram550_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram550_run32.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_15_gram550_run40 : Option (Grid 11) := box36653_15_gram550_run40Rows.map Grid.ofRows
private theorem box36653_15_gram550_run40_eq : (box36653_15_gram550_run32.bind (run row36653Orientation.signs 1 0xa450)) = box36653_15_gram550_run40 := by decide +kernel

private theorem box36653_15_gram550_run : box36653_15_gram548_right.bind (run row36653Orientation.signs 41 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a08360524051a32165803180825081502150) = box36653_15_gram550_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a08360524051a32165803180825081502150 box36653_15_gram550_run0_eq (run_from_eq row36653Orientation.signs 8 25 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a083 box36653_15_gram550_run8_eq (run_from_eq row36653Orientation.signs 8 17 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a32154804380 box36653_15_gram550_run16_eq (run_from_eq row36653Orientation.signs 8 9 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120 box36653_15_gram550_run24_eq (run_from_eq row36653Orientation.signs 8 1 0xa450541040a5a08340a25431a36031504210 box36653_15_gram550_run32_eq (box36653_15_gram550_run40_eq)))))

def box36653_15_gram550 : Tree 11 := .close 41 0xa450541040a5a08340a25431a3603150421053a84286a0836052a051a32164a0a120a685a285a154a0836582a3215480438032605320a12082103210a2854085a08360524051a32165803180825081502150
private theorem box36653_15_gram550_checked : box36653_15_gram550.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram548_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram550_run (by decide +kernel)

def box36653_15_gram548 : Tree 11 := .split 6 0xa052a285a154821054a88150 0 5 (115145091884018) box36653_15_gram549 box36653_15_gram550
private theorem box36653_15_gram548_checked : box36653_15_gram548.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram547_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram548_run box36653_15_gram548_left_eq box36653_15_gram548_right_eq box36653_15_gram549_checked box36653_15_gram550_checked

private def box36653_15_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram547_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_15_gram551_run0 : Option (Grid 11) := box36653_15_gram551_run0Rows.map Grid.ofRows
private theorem box36653_15_gram551_run0_eq : (box36653_15_gram547_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_15_gram551_run0 := by decide +kernel

private theorem box36653_15_gram551_run : box36653_15_gram547_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_15_gram551_run0 :=
  box36653_15_gram551_run0_eq

private def box36653_15_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram551_run0 0 0 0 5 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram551_left : Option (Grid 11) := box36653_15_gram551_leftRows.map Grid.ofRows
private theorem box36653_15_gram551_left_eq : splitChild? row36653Orientation.signs box36653_15_gram551_run0 0 0 0 5 (115145091884018) false = box36653_15_gram551_left := by decide +kernel

private def box36653_15_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram551_run0 0 0 0 5 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram551_right : Option (Grid 11) := box36653_15_gram551_rightRows.map Grid.ofRows
private theorem box36653_15_gram551_right_eq : splitChild? row36653Orientation.signs box36653_15_gram551_run0 0 0 0 5 (115145091884018) true = box36653_15_gram551_right := by decide +kernel

private def box36653_15_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram551_left.bind (run row36653Orientation.signs 8 0xa083a321a1803210a085a052318081502150))).map Grid.toRows)
private def box36653_15_gram552_run0 : Option (Grid 11) := box36653_15_gram552_run0Rows.map Grid.ofRows
private theorem box36653_15_gram552_run0_eq : (box36653_15_gram551_left.bind (run row36653Orientation.signs 8 0xa083a321a1803210a085a052318081502150)) = box36653_15_gram552_run0 := by decide +kernel

private def box36653_15_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram552_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram552_run8 : Option (Grid 11) := box36653_15_gram552_run8Rows.map Grid.ofRows
private theorem box36653_15_gram552_run8_eq : (box36653_15_gram552_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram552_run8 := by decide +kernel

private theorem box36653_15_gram552_run : box36653_15_gram551_left.bind (run row36653Orientation.signs 9 0xa083a321a1803210a085a052318081502150) = box36653_15_gram552_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a321a1803210a085a052318081502150 box36653_15_gram552_run0_eq (box36653_15_gram552_run8_eq)

def box36653_15_gram552 : Tree 11 := .close 9 0xa083a321a1803210a085a052318081502150
private theorem box36653_15_gram552_checked : box36653_15_gram552.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram551_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram552_run (by decide +kernel)

private def box36653_15_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram551_right.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a3215380532082103210a185318081502150))).map Grid.toRows)
private def box36653_15_gram553_run0 : Option (Grid 11) := box36653_15_gram553_run0Rows.map Grid.ofRows
private theorem box36653_15_gram553_run0_eq : (box36653_15_gram551_right.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a3215380532082103210a185318081502150)) = box36653_15_gram553_run0 := by decide +kernel

private def box36653_15_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram553_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a321))).map Grid.toRows)
private def box36653_15_gram553_run8 : Option (Grid 11) := box36653_15_gram553_run8Rows.map Grid.ofRows
private theorem box36653_15_gram553_run8_eq : (box36653_15_gram553_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a321)) = box36653_15_gram553_run8 := by decide +kernel

private def box36653_15_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram553_run8.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a051a321a12053a8a083a321))).map Grid.toRows)
private def box36653_15_gram553_run16 : Option (Grid 11) := box36653_15_gram553_run16Rows.map Grid.ofRows
private theorem box36653_15_gram553_run16_eq : (box36653_15_gram553_run8.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a051a321a12053a8a083a321)) = box36653_15_gram553_run16 := by decide +kernel

private def box36653_15_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram553_run16.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram553_run24 : Option (Grid 11) := box36653_15_gram553_run24Rows.map Grid.ofRows
private theorem box36653_15_gram553_run24_eq : (box36653_15_gram553_run16.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram553_run24 := by decide +kernel

private theorem box36653_15_gram553_run : box36653_15_gram551_right.bind (run row36653Orientation.signs 26 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a3215380532082103210a185318081502150) = box36653_15_gram553_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a3215380532082103210a185318081502150 box36653_15_gram553_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a321 box36653_15_gram553_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x80a5a085a0838053a051a321a12053a8a083a321 box36653_15_gram553_run16_eq (box36653_15_gram553_run24_eq)))

def box36653_15_gram553 : Tree 11 := .close 26 0x80a5a085a0838053a051a321a12053a8a083a3213260a12060a8a685a285a0836582a3215380532082103210a185318081502150
private theorem box36653_15_gram553_checked : box36653_15_gram553.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram551_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram553_run (by decide +kernel)

def box36653_15_gram551 : Tree 11 := .split 2 0xa052a285 0 5 (115145091884018) box36653_15_gram552 box36653_15_gram553
private theorem box36653_15_gram551_checked : box36653_15_gram551.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram547_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram551_run box36653_15_gram551_left_eq box36653_15_gram551_right_eq box36653_15_gram552_checked box36653_15_gram553_checked

def box36653_15_gram547 : Tree 11 := .split 2 0x82108150 5 8 (-127423732327198) box36653_15_gram548 box36653_15_gram551
private theorem box36653_15_gram547_checked : box36653_15_gram547.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram546_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram547_run box36653_15_gram547_left_eq box36653_15_gram547_right_eq box36653_15_gram548_checked box36653_15_gram551_checked

private def box36653_15_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram546_right.bind (run row36653Orientation.signs 4 0x6052658282108150))).map Grid.toRows)
private def box36653_15_gram554_run0 : Option (Grid 11) := box36653_15_gram554_run0Rows.map Grid.ofRows
private theorem box36653_15_gram554_run0_eq : (box36653_15_gram546_right.bind (run row36653Orientation.signs 4 0x6052658282108150)) = box36653_15_gram554_run0 := by decide +kernel

private theorem box36653_15_gram554_run : box36653_15_gram546_right.bind (run row36653Orientation.signs 4 0x6052658282108150) = box36653_15_gram554_run0 :=
  box36653_15_gram554_run0_eq

private def box36653_15_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram554_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram554_left : Option (Grid 11) := box36653_15_gram554_leftRows.map Grid.ofRows
private theorem box36653_15_gram554_left_eq : splitChild? row36653Orientation.signs box36653_15_gram554_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram554_left := by decide +kernel

private def box36653_15_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram554_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram554_right : Option (Grid 11) := box36653_15_gram554_rightRows.map Grid.ofRows
private theorem box36653_15_gram554_right_eq : splitChild? row36653Orientation.signs box36653_15_gram554_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram554_right := by decide +kernel

private def box36653_15_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram554_left.bind (run row36653Orientation.signs 8 0x6052a285a154658232605310821054a831808150))).map Grid.toRows)
private def box36653_15_gram555_run0 : Option (Grid 11) := box36653_15_gram555_run0Rows.map Grid.ofRows
private theorem box36653_15_gram555_run0_eq : (box36653_15_gram554_left.bind (run row36653Orientation.signs 8 0x6052a285a154658232605310821054a831808150)) = box36653_15_gram555_run0 := by decide +kernel

private def box36653_15_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram555_run0.bind (run row36653Orientation.signs 2 0x6052a285))).map Grid.toRows)
private def box36653_15_gram555_run8 : Option (Grid 11) := box36653_15_gram555_run8Rows.map Grid.ofRows
private theorem box36653_15_gram555_run8_eq : (box36653_15_gram555_run0.bind (run row36653Orientation.signs 2 0x6052a285)) = box36653_15_gram555_run8 := by decide +kernel

private theorem box36653_15_gram555_run : box36653_15_gram554_left.bind (run row36653Orientation.signs 10 0x6052a285a154658232605310821054a831808150) = box36653_15_gram555_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6052a285a154658232605310821054a831808150 box36653_15_gram555_run0_eq (box36653_15_gram555_run8_eq)

private def box36653_15_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram555_run8 0 0 0 5 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram555_left : Option (Grid 11) := box36653_15_gram555_leftRows.map Grid.ofRows
private theorem box36653_15_gram555_left_eq : splitChild? row36653Orientation.signs box36653_15_gram555_run8 0 0 0 5 (115145091884018) false = box36653_15_gram555_left := by decide +kernel

private def box36653_15_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram555_run8 0 0 0 5 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram555_right : Option (Grid 11) := box36653_15_gram555_rightRows.map Grid.ofRows
private theorem box36653_15_gram555_right_eq : splitChild? row36653Orientation.signs box36653_15_gram555_run8 0 0 0 5 (115145091884018) true = box36653_15_gram555_right := by decide +kernel

private def box36653_15_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram555_left.bind (run row36653Orientation.signs 8 0x325053a832a8a360a685a0836582a321a1208210a083a052a321318081502150))).map Grid.toRows)
private def box36653_15_gram556_run0 : Option (Grid 11) := box36653_15_gram556_run0Rows.map Grid.ofRows
private theorem box36653_15_gram556_run0_eq : (box36653_15_gram555_left.bind (run row36653Orientation.signs 8 0x325053a832a8a360a685a0836582a321a1208210a083a052a321318081502150)) = box36653_15_gram556_run0 := by decide +kernel

private def box36653_15_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram556_run0.bind (run row36653Orientation.signs 8 0x325053a832a8a360a685a0836582a321))).map Grid.toRows)
private def box36653_15_gram556_run8 : Option (Grid 11) := box36653_15_gram556_run8Rows.map Grid.ofRows
private theorem box36653_15_gram556_run8_eq : (box36653_15_gram556_run0.bind (run row36653Orientation.signs 8 0x325053a832a8a360a685a0836582a321)) = box36653_15_gram556_run8 := by decide +kernel

private theorem box36653_15_gram556_run : box36653_15_gram555_left.bind (run row36653Orientation.signs 16 0x325053a832a8a360a685a0836582a321a1208210a083a052a321318081502150) = box36653_15_gram556_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x325053a832a8a360a685a0836582a321a1208210a083a052a321318081502150 box36653_15_gram556_run0_eq (box36653_15_gram556_run8_eq)

def box36653_15_gram556 : Tree 11 := .close 16 0x325053a832a8a360a685a0836582a321a1208210a083a052a321318081502150
private theorem box36653_15_gram556_checked : box36653_15_gram556.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram555_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram556_run (by decide +kernel)

private def box36653_15_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram555_right.bind (run row36653Orientation.signs 8 0x325053a832a8a3544380541053a840854051a3213180536081502150))).map Grid.toRows)
private def box36653_15_gram557_run0 : Option (Grid 11) := box36653_15_gram557_run0Rows.map Grid.ofRows
private theorem box36653_15_gram557_run0_eq : (box36653_15_gram555_right.bind (run row36653Orientation.signs 8 0x325053a832a8a3544380541053a840854051a3213180536081502150)) = box36653_15_gram557_run0 := by decide +kernel

private def box36653_15_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram557_run0.bind (run row36653Orientation.signs 6 0x325053a832a8a35443805410))).map Grid.toRows)
private def box36653_15_gram557_run8 : Option (Grid 11) := box36653_15_gram557_run8Rows.map Grid.ofRows
private theorem box36653_15_gram557_run8_eq : (box36653_15_gram557_run0.bind (run row36653Orientation.signs 6 0x325053a832a8a35443805410)) = box36653_15_gram557_run8 := by decide +kernel

private theorem box36653_15_gram557_run : box36653_15_gram555_right.bind (run row36653Orientation.signs 14 0x325053a832a8a3544380541053a840854051a3213180536081502150) = box36653_15_gram557_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x325053a832a8a3544380541053a840854051a3213180536081502150 box36653_15_gram557_run0_eq (box36653_15_gram557_run8_eq)

def box36653_15_gram557 : Tree 11 := .close 14 0x325053a832a8a3544380541053a840854051a3213180536081502150
private theorem box36653_15_gram557_checked : box36653_15_gram557.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram555_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram557_run (by decide +kernel)

def box36653_15_gram555 : Tree 11 := .split 10 0x6052a285a154658232605310821054a831808150 0 5 (115145091884018) box36653_15_gram556 box36653_15_gram557
private theorem box36653_15_gram555_checked : box36653_15_gram555.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram554_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram555_run box36653_15_gram555_left_eq box36653_15_gram555_right_eq box36653_15_gram556_checked box36653_15_gram557_checked

private def box36653_15_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram554_right.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_15_gram558_run0 : Option (Grid 11) := box36653_15_gram558_run0Rows.map Grid.ofRows
private theorem box36653_15_gram558_run0_eq : (box36653_15_gram554_right.bind (run row36653Orientation.signs 1 0x3180)) = box36653_15_gram558_run0 := by decide +kernel

private theorem box36653_15_gram558_run : box36653_15_gram554_right.bind (run row36653Orientation.signs 1 0x3180) = box36653_15_gram558_run0 :=
  box36653_15_gram558_run0_eq

private def box36653_15_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram558_run0 0 0 0 5 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram558_left : Option (Grid 11) := box36653_15_gram558_leftRows.map Grid.ofRows
private theorem box36653_15_gram558_left_eq : splitChild? row36653Orientation.signs box36653_15_gram558_run0 0 0 0 5 (115145091884018) false = box36653_15_gram558_left := by decide +kernel

private def box36653_15_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram558_run0 0 0 0 5 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram558_right : Option (Grid 11) := box36653_15_gram558_rightRows.map Grid.ofRows
private theorem box36653_15_gram558_right_eq : splitChild? row36653Orientation.signs box36653_15_gram558_run0 0 0 0 5 (115145091884018) true = box36653_15_gram558_right := by decide +kernel

private def box36653_15_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram558_left.bind (run row36653Orientation.signs 8 0x8350853053a8a321a285a185538031805360815021505310))).map Grid.toRows)
private def box36653_15_gram559_run0 : Option (Grid 11) := box36653_15_gram559_run0Rows.map Grid.ofRows
private theorem box36653_15_gram559_run0_eq : (box36653_15_gram558_left.bind (run row36653Orientation.signs 8 0x8350853053a8a321a285a185538031805360815021505310)) = box36653_15_gram559_run0 := by decide +kernel

private def box36653_15_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram559_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a321))).map Grid.toRows)
private def box36653_15_gram559_run8 : Option (Grid 11) := box36653_15_gram559_run8Rows.map Grid.ofRows
private theorem box36653_15_gram559_run8_eq : (box36653_15_gram559_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a321)) = box36653_15_gram559_run8 := by decide +kernel

private theorem box36653_15_gram559_run : box36653_15_gram558_left.bind (run row36653Orientation.signs 12 0x8350853053a8a321a285a185538031805360815021505310) = box36653_15_gram559_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8350853053a8a321a285a185538031805360815021505310 box36653_15_gram559_run0_eq (box36653_15_gram559_run8_eq)

def box36653_15_gram559 : Tree 11 := .close 12 0x8350853053a8a321a285a185538031805360815021505310
private theorem box36653_15_gram559_checked : box36653_15_gram559.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram558_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram559_run (by decide +kernel)

private def box36653_15_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram558_right.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a28564835380438053603260532082104210321040856052405181502150))).map Grid.toRows)
private def box36653_15_gram560_run0 : Option (Grid 11) := box36653_15_gram560_run0Rows.map Grid.ofRows
private theorem box36653_15_gram560_run0_eq : (box36653_15_gram558_right.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a28564835380438053603260532082104210321040856052405181502150)) = box36653_15_gram560_run0 := by decide +kernel

private def box36653_15_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram560_run0.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a285648353804380536032605320))).map Grid.toRows)
private def box36653_15_gram560_run8 : Option (Grid 11) := box36653_15_gram560_run8Rows.map Grid.ofRows
private theorem box36653_15_gram560_run8_eq : (box36653_15_gram560_run0.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a285648353804380536032605320)) = box36653_15_gram560_run8 := by decide +kernel

private def box36653_15_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram560_run8.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a342))).map Grid.toRows)
private def box36653_15_gram560_run16 : Option (Grid 11) := box36653_15_gram560_run16Rows.map Grid.ofRows
private theorem box36653_15_gram560_run16_eq : (box36653_15_gram560_run8.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a342)) = box36653_15_gram560_run16 := by decide +kernel

private def box36653_15_gram560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram560_run16.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351))).map Grid.toRows)
private def box36653_15_gram560_run24 : Option (Grid 11) := box36653_15_gram560_run24Rows.map Grid.ofRows
private theorem box36653_15_gram560_run24_eq : (box36653_15_gram560_run16.bind (run row36653Orientation.signs 8 0x523053a850a880a5a085a054a083a351)) = box36653_15_gram560_run24 := by decide +kernel

private theorem box36653_15_gram560_run : box36653_15_gram558_right.bind (run row36653Orientation.signs 32 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a28564835380438053603260532082104210321040856052405181502150) = box36653_15_gram560_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a28564835380438053603260532082104210321040856052405181502150 box36653_15_gram560_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a285648353804380536032605320 box36653_15_gram560_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a342 box36653_15_gram560_run16_eq (box36653_15_gram560_run24_eq)))

def box36653_15_gram560 : Tree 11 := .close 32 0x523053a850a880a5a085a054a083a351325154313150a12053a8a083a052a3424286a28564835380438053603260532082104210321040856052405181502150
private theorem box36653_15_gram560_checked : box36653_15_gram560.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram558_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram560_run (by decide +kernel)

def box36653_15_gram558 : Tree 11 := .split 1 0x3180 0 5 (115145091884018) box36653_15_gram559 box36653_15_gram560
private theorem box36653_15_gram558_checked : box36653_15_gram558.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram554_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram558_run box36653_15_gram558_left_eq box36653_15_gram558_right_eq box36653_15_gram559_checked box36653_15_gram560_checked

def box36653_15_gram554 : Tree 11 := .split 4 0x6052658282108150 5 8 (-127423732327198) box36653_15_gram555 box36653_15_gram558
private theorem box36653_15_gram554_checked : box36653_15_gram554.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram546_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram554_run box36653_15_gram554_left_eq box36653_15_gram554_right_eq box36653_15_gram555_checked box36653_15_gram558_checked

def box36653_15_gram546 : Tree 11 := .split 1 0x2150 0 8 (127423732327198) box36653_15_gram547 box36653_15_gram554
private theorem box36653_15_gram546_checked : box36653_15_gram546.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram545_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram546_run box36653_15_gram546_left_eq box36653_15_gram546_right_eq box36653_15_gram547_checked box36653_15_gram554_checked

private def box36653_15_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram545_right.bind (run row36653Orientation.signs 3 0x425140512150))).map Grid.toRows)
private def box36653_15_gram561_run0 : Option (Grid 11) := box36653_15_gram561_run0Rows.map Grid.ofRows
private theorem box36653_15_gram561_run0_eq : (box36653_15_gram545_right.bind (run row36653Orientation.signs 3 0x425140512150)) = box36653_15_gram561_run0 := by decide +kernel

private theorem box36653_15_gram561_run : box36653_15_gram545_right.bind (run row36653Orientation.signs 3 0x425140512150) = box36653_15_gram561_run0 :=
  box36653_15_gram561_run0_eq

private def box36653_15_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram561_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram561_left : Option (Grid 11) := box36653_15_gram561_leftRows.map Grid.ofRows
private theorem box36653_15_gram561_left_eq : splitChild? row36653Orientation.signs box36653_15_gram561_run0 0 0 0 8 (127423732327198) false = box36653_15_gram561_left := by decide +kernel

private def box36653_15_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram561_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram561_right : Option (Grid 11) := box36653_15_gram561_rightRows.map Grid.ofRows
private theorem box36653_15_gram561_right_eq : splitChild? row36653Orientation.signs box36653_15_gram561_run0 0 0 0 8 (127423732327198) true = box36653_15_gram561_right := by decide +kernel

private theorem box36653_15_gram562_run : box36653_15_gram561_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram561_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram561_left

private def box36653_15_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram561_left 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram562_left : Option (Grid 11) := box36653_15_gram562_leftRows.map Grid.ofRows
private theorem box36653_15_gram562_left_eq : splitChild? row36653Orientation.signs box36653_15_gram561_left 0 0 5 8 (-127423732327198) false = box36653_15_gram562_left := by decide +kernel

private def box36653_15_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram561_left 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram562_right : Option (Grid 11) := box36653_15_gram562_rightRows.map Grid.ofRows
private theorem box36653_15_gram562_right_eq : splitChild? row36653Orientation.signs box36653_15_gram561_left 0 0 5 8 (-127423732327198) true = box36653_15_gram562_right := by decide +kernel

private def box36653_15_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram562_left.bind (run row36653Orientation.signs 8 0xa052a28553208210a1546052658054808150))).map Grid.toRows)
private def box36653_15_gram563_run0 : Option (Grid 11) := box36653_15_gram563_run0Rows.map Grid.ofRows
private theorem box36653_15_gram563_run0_eq : (box36653_15_gram562_left.bind (run row36653Orientation.signs 8 0xa052a28553208210a1546052658054808150)) = box36653_15_gram563_run0 := by decide +kernel

private def box36653_15_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram563_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_15_gram563_run8 : Option (Grid 11) := box36653_15_gram563_run8Rows.map Grid.ofRows
private theorem box36653_15_gram563_run8_eq : (box36653_15_gram563_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_15_gram563_run8 := by decide +kernel

private theorem box36653_15_gram563_run : box36653_15_gram562_left.bind (run row36653Orientation.signs 9 0xa052a28553208210a1546052658054808150) = box36653_15_gram563_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052a28553208210a1546052658054808150 box36653_15_gram563_run0_eq (box36653_15_gram563_run8_eq)

private def box36653_15_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram563_run8 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram563_left : Option (Grid 11) := box36653_15_gram563_leftRows.map Grid.ofRows
private theorem box36653_15_gram563_left_eq : splitChild? row36653Orientation.signs box36653_15_gram563_run8 0 0 0 5 (139702372770378) false = box36653_15_gram563_left := by decide +kernel

private def box36653_15_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram563_run8 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram563_right : Option (Grid 11) := box36653_15_gram563_rightRows.map Grid.ofRows
private theorem box36653_15_gram563_right_eq : splitChild? row36653Orientation.signs box36653_15_gram563_run8 0 0 0 5 (139702372770378) true = box36653_15_gram563_right := by decide +kernel

private def box36653_15_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram563_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a685a054a083a321548031805360815021506520))).map Grid.toRows)
private def box36653_15_gram564_run0 : Option (Grid 11) := box36653_15_gram564_run0Rows.map Grid.ofRows
private theorem box36653_15_gram564_run0_eq : (box36653_15_gram563_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a685a054a083a321548031805360815021506520)) = box36653_15_gram564_run0 := by decide +kernel

private def box36653_15_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram564_run0.bind (run row36653Orientation.signs 7 0x53213250315053a8a360a685a054))).map Grid.toRows)
private def box36653_15_gram564_run8 : Option (Grid 11) := box36653_15_gram564_run8Rows.map Grid.ofRows
private theorem box36653_15_gram564_run8_eq : (box36653_15_gram564_run0.bind (run row36653Orientation.signs 7 0x53213250315053a8a360a685a054)) = box36653_15_gram564_run8 := by decide +kernel

private theorem box36653_15_gram564_run : box36653_15_gram563_left.bind (run row36653Orientation.signs 15 0x53213250315053a8a360a685a054a083a321548031805360815021506520) = box36653_15_gram564_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53213250315053a8a360a685a054a083a321548031805360815021506520 box36653_15_gram564_run0_eq (box36653_15_gram564_run8_eq)

def box36653_15_gram564 : Tree 11 := .close 15 0x53213250315053a8a360a685a054a083a321548031805360815021506520
private theorem box36653_15_gram564_checked : box36653_15_gram564.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram563_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram564_run (by decide +kernel)

private def box36653_15_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram563_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a3605410a6854085a054a0836052658054806520))).map Grid.toRows)
private def box36653_15_gram565_run0 : Option (Grid 11) := box36653_15_gram565_run0Rows.map Grid.ofRows
private theorem box36653_15_gram565_run0_eq : (box36653_15_gram563_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a3605410a6854085a054a0836052658054806520)) = box36653_15_gram565_run0 := by decide +kernel

private def box36653_15_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram565_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a3605410))).map Grid.toRows)
private def box36653_15_gram565_run8 : Option (Grid 11) := box36653_15_gram565_run8Rows.map Grid.ofRows
private theorem box36653_15_gram565_run8_eq : (box36653_15_gram565_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a3605410)) = box36653_15_gram565_run8 := by decide +kernel

private theorem box36653_15_gram565_run : box36653_15_gram563_right.bind (run row36653Orientation.signs 14 0xa450541040a5a083a3605410a6854085a054a0836052658054806520) = box36653_15_gram565_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa450541040a5a083a3605410a6854085a054a0836052658054806520 box36653_15_gram565_run0_eq (box36653_15_gram565_run8_eq)

def box36653_15_gram565 : Tree 11 := .close 14 0xa450541040a5a083a3605410a6854085a054a0836052658054806520
private theorem box36653_15_gram565_checked : box36653_15_gram565.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram563_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram565_run (by decide +kernel)

def box36653_15_gram563 : Tree 11 := .split 9 0xa052a28553208210a1546052658054808150 0 5 (139702372770378) box36653_15_gram564 box36653_15_gram565
private theorem box36653_15_gram563_checked : box36653_15_gram563.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram562_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram563_run box36653_15_gram563_left_eq box36653_15_gram563_right_eq box36653_15_gram564_checked box36653_15_gram565_checked

private theorem box36653_15_gram566_run : box36653_15_gram562_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram562_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram562_right

private def box36653_15_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram562_right 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram566_left : Option (Grid 11) := box36653_15_gram566_leftRows.map Grid.ofRows
private theorem box36653_15_gram566_left_eq : splitChild? row36653Orientation.signs box36653_15_gram562_right 0 0 0 5 (139702372770378) false = box36653_15_gram566_left := by decide +kernel

private def box36653_15_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram562_right 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram566_right : Option (Grid 11) := box36653_15_gram566_rightRows.map Grid.ofRows
private theorem box36653_15_gram566_right_eq : splitChild? row36653Orientation.signs box36653_15_gram562_right 0 0 0 5 (139702372770378) true = box36653_15_gram566_right := by decide +kernel

private def box36653_15_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram566_left.bind (run row36653Orientation.signs 8 0xa052532061203210a285a18561843180825081502150))).map Grid.toRows)
private def box36653_15_gram567_run0 : Option (Grid 11) := box36653_15_gram567_run0Rows.map Grid.ofRows
private theorem box36653_15_gram567_run0_eq : (box36653_15_gram566_left.bind (run row36653Orientation.signs 8 0xa052532061203210a285a18561843180825081502150)) = box36653_15_gram567_run0 := by decide +kernel

private def box36653_15_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram567_run0.bind (run row36653Orientation.signs 3 0xa05253206120))).map Grid.toRows)
private def box36653_15_gram567_run8 : Option (Grid 11) := box36653_15_gram567_run8Rows.map Grid.ofRows
private theorem box36653_15_gram567_run8_eq : (box36653_15_gram567_run0.bind (run row36653Orientation.signs 3 0xa05253206120)) = box36653_15_gram567_run8 := by decide +kernel

private theorem box36653_15_gram567_run : box36653_15_gram566_left.bind (run row36653Orientation.signs 11 0xa052532061203210a285a18561843180825081502150) = box36653_15_gram567_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa052532061203210a285a18561843180825081502150 box36653_15_gram567_run0_eq (box36653_15_gram567_run8_eq)

private def box36653_15_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram567_run8 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram567_left : Option (Grid 11) := box36653_15_gram567_leftRows.map Grid.ofRows
private theorem box36653_15_gram567_left_eq : splitChild? row36653Orientation.signs box36653_15_gram567_run8 0 0 0 8 (115145091884018) false = box36653_15_gram567_left := by decide +kernel

private def box36653_15_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram567_run8 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram567_right : Option (Grid 11) := box36653_15_gram567_rightRows.map Grid.ofRows
private theorem box36653_15_gram567_right_eq : splitChild? row36653Orientation.signs box36653_15_gram567_run8 0 0 0 8 (115145091884018) true = box36653_15_gram567_right := by decide +kernel

private def box36653_15_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram567_left.bind (run row36653Orientation.signs 8 0xa085a054a083a34254315480438053a8428640816431a3214380318082508150))).map Grid.toRows)
private def box36653_15_gram568_run0 : Option (Grid 11) := box36653_15_gram568_run0Rows.map Grid.ofRows
private theorem box36653_15_gram568_run0_eq : (box36653_15_gram567_left.bind (run row36653Orientation.signs 8 0xa085a054a083a34254315480438053a8428640816431a3214380318082508150)) = box36653_15_gram568_run0 := by decide +kernel

private def box36653_15_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram568_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a34254315480438053a8))).map Grid.toRows)
private def box36653_15_gram568_run8 : Option (Grid 11) := box36653_15_gram568_run8Rows.map Grid.ofRows
private theorem box36653_15_gram568_run8_eq : (box36653_15_gram568_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a34254315480438053a8)) = box36653_15_gram568_run8 := by decide +kernel

private theorem box36653_15_gram568_run : box36653_15_gram567_left.bind (run row36653Orientation.signs 16 0xa085a054a083a34254315480438053a8428640816431a3214380318082508150) = box36653_15_gram568_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa085a054a083a34254315480438053a8428640816431a3214380318082508150 box36653_15_gram568_run0_eq (box36653_15_gram568_run8_eq)

def box36653_15_gram568 : Tree 11 := .close 16 0xa085a054a083a34254315480438053a8428640816431a3214380318082508150
private theorem box36653_15_gram568_checked : box36653_15_gram568.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram567_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram568_run (by decide +kernel)

private def box36653_15_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram567_right.bind (run row36653Orientation.signs 8 0xa085a083a051a3213260a1203210a285a185a0836052a3216580318081508210))).map Grid.toRows)
private def box36653_15_gram569_run0 : Option (Grid 11) := box36653_15_gram569_run0Rows.map Grid.ofRows
private theorem box36653_15_gram569_run0_eq : (box36653_15_gram567_right.bind (run row36653Orientation.signs 8 0xa085a083a051a3213260a1203210a285a185a0836052a3216580318081508210)) = box36653_15_gram569_run0 := by decide +kernel

private def box36653_15_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram569_run0.bind (run row36653Orientation.signs 8 0xa085a083a051a3213260a1203210a285))).map Grid.toRows)
private def box36653_15_gram569_run8 : Option (Grid 11) := box36653_15_gram569_run8Rows.map Grid.ofRows
private theorem box36653_15_gram569_run8_eq : (box36653_15_gram569_run0.bind (run row36653Orientation.signs 8 0xa085a083a051a3213260a1203210a285)) = box36653_15_gram569_run8 := by decide +kernel

private theorem box36653_15_gram569_run : box36653_15_gram567_right.bind (run row36653Orientation.signs 16 0xa085a083a051a3213260a1203210a285a185a0836052a3216580318081508210) = box36653_15_gram569_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa085a083a051a3213260a1203210a285a185a0836052a3216580318081508210 box36653_15_gram569_run0_eq (box36653_15_gram569_run8_eq)

def box36653_15_gram569 : Tree 11 := .close 16 0xa085a083a051a3213260a1203210a285a185a0836052a3216580318081508210
private theorem box36653_15_gram569_checked : box36653_15_gram569.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram567_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram569_run (by decide +kernel)

def box36653_15_gram567 : Tree 11 := .split 11 0xa052532061203210a285a18561843180825081502150 0 8 (115145091884018) box36653_15_gram568 box36653_15_gram569
private theorem box36653_15_gram567_checked : box36653_15_gram567.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram566_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram567_run box36653_15_gram567_left_eq box36653_15_gram567_right_eq box36653_15_gram568_checked box36653_15_gram569_checked

private def box36653_15_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram566_right.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a28561846483438082104210321040856052405165803180825081502150))).map Grid.toRows)
private def box36653_15_gram570_run0 : Option (Grid 11) := box36653_15_gram570_run0Rows.map Grid.ofRows
private theorem box36653_15_gram570_run0_eq : (box36653_15_gram566_right.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a28561846483438082104210321040856052405165803180825081502150)) = box36653_15_gram570_run0 := by decide +kernel

private def box36653_15_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram570_run0.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a285618464834380821042103210))).map Grid.toRows)
private def box36653_15_gram570_run8 : Option (Grid 11) := box36653_15_gram570_run8Rows.map Grid.ofRows
private theorem box36653_15_gram570_run8_eq : (box36653_15_gram570_run0.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a285618464834380821042103210)) = box36653_15_gram570_run8 := by decide +kernel

private def box36653_15_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram570_run8.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184a083a052a34264313260532061203120))).map Grid.toRows)
private def box36653_15_gram570_run16 : Option (Grid 11) := box36653_15_gram570_run16Rows.map Grid.ofRows
private theorem box36653_15_gram570_run16_eq : (box36653_15_gram570_run8.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184a083a052a34264313260532061203120)) = box36653_15_gram570_run16 := by decide +kernel

private def box36653_15_gram570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram570_run16.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184))).map Grid.toRows)
private def box36653_15_gram570_run24 : Option (Grid 11) := box36653_15_gram570_run24Rows.map Grid.ofRows
private theorem box36653_15_gram570_run24_eq : (box36653_15_gram570_run16.bind (run row36653Orientation.signs 8 0x4086605265306520651053a840a26052a342653153a842866184)) = box36653_15_gram570_run24 := by decide +kernel

private def box36653_15_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram570_run24.bind (run row36653Orientation.signs 5 0x40866052653065206510))).map Grid.toRows)
private def box36653_15_gram570_run32 : Option (Grid 11) := box36653_15_gram570_run32Rows.map Grid.ofRows
private theorem box36653_15_gram570_run32_eq : (box36653_15_gram570_run24.bind (run row36653Orientation.signs 5 0x40866052653065206510)) = box36653_15_gram570_run32 := by decide +kernel

private theorem box36653_15_gram570_run : box36653_15_gram566_right.bind (run row36653Orientation.signs 37 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a28561846483438082104210321040856052405165803180825081502150) = box36653_15_gram570_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a28561846483438082104210321040856052405165803180825081502150 box36653_15_gram570_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a285618464834380821042103210 box36653_15_gram570_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x4086605265306520651053a840a26052a342653153a842866184a083a052a34264313260532061203120 box36653_15_gram570_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x4086605265306520651053a840a26052a342653153a842866184 box36653_15_gram570_run24_eq (box36653_15_gram570_run32_eq))))

def box36653_15_gram570 : Tree 11 := .close 37 0x4086605265306520651053a840a26052a342653153a842866184a083a052a342643132605320612031204286a28561846483438082104210321040856052405165803180825081502150
private theorem box36653_15_gram570_checked : box36653_15_gram570.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram566_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram570_run (by decide +kernel)

def box36653_15_gram566 : Tree 11 := .split 0 0x0 0 5 (139702372770378) box36653_15_gram567 box36653_15_gram570
private theorem box36653_15_gram566_checked : box36653_15_gram566.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram562_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram566_run box36653_15_gram566_left_eq box36653_15_gram566_right_eq box36653_15_gram567_checked box36653_15_gram570_checked

def box36653_15_gram562 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram563 box36653_15_gram566
private theorem box36653_15_gram562_checked : box36653_15_gram562.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram561_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram562_run box36653_15_gram562_left_eq box36653_15_gram562_right_eq box36653_15_gram563_checked box36653_15_gram566_checked

private def box36653_15_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram561_right.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150))).map Grid.toRows)
private def box36653_15_gram571_run0 : Option (Grid 11) := box36653_15_gram571_run0Rows.map Grid.ofRows
private theorem box36653_15_gram571_run0_eq : (box36653_15_gram561_right.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150)) = box36653_15_gram571_run0 := by decide +kernel

private def box36653_15_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram571_run0.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a38443805360))).map Grid.toRows)
private def box36653_15_gram571_run8 : Option (Grid 11) := box36653_15_gram571_run8Rows.map Grid.ofRows
private theorem box36653_15_gram571_run8_eq : (box36653_15_gram571_run0.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a38443805360)) = box36653_15_gram571_run8 := by decide +kernel

private theorem box36653_15_gram571_run : box36653_15_gram561_right.bind (run row36653Orientation.signs 16 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150) = box36653_15_gram571_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150 box36653_15_gram571_run0_eq (box36653_15_gram571_run8_eq)

private def box36653_15_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram571_run8 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram571_left : Option (Grid 11) := box36653_15_gram571_leftRows.map Grid.ofRows
private theorem box36653_15_gram571_left_eq : splitChild? row36653Orientation.signs box36653_15_gram571_run8 0 0 5 8 (-127423732327198) false = box36653_15_gram571_left := by decide +kernel

private def box36653_15_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram571_run8 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram571_right : Option (Grid 11) := box36653_15_gram571_rightRows.map Grid.ofRows
private theorem box36653_15_gram571_right_eq : splitChild? row36653Orientation.signs box36653_15_gram571_run8 0 0 5 8 (-127423732327198) true = box36653_15_gram571_right := by decide +kernel

private def box36653_15_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram571_left.bind (run row36653Orientation.signs 8 0xa460a6506520a0836052a3606530652053a8a685a354a054605265805480))).map Grid.toRows)
private def box36653_15_gram572_run0 : Option (Grid 11) := box36653_15_gram572_run0Rows.map Grid.ofRows
private theorem box36653_15_gram572_run0_eq : (box36653_15_gram571_left.bind (run row36653Orientation.signs 8 0xa460a6506520a0836052a3606530652053a8a685a354a054605265805480)) = box36653_15_gram572_run0 := by decide +kernel

private def box36653_15_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram572_run0.bind (run row36653Orientation.signs 7 0xa460a6506520a0836052a3606530))).map Grid.toRows)
private def box36653_15_gram572_run8 : Option (Grid 11) := box36653_15_gram572_run8Rows.map Grid.ofRows
private theorem box36653_15_gram572_run8_eq : (box36653_15_gram572_run0.bind (run row36653Orientation.signs 7 0xa460a6506520a0836052a3606530)) = box36653_15_gram572_run8 := by decide +kernel

private theorem box36653_15_gram572_run : box36653_15_gram571_left.bind (run row36653Orientation.signs 15 0xa460a6506520a0836052a3606530652053a8a685a354a054605265805480) = box36653_15_gram572_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa460a6506520a0836052a3606530652053a8a685a354a054605265805480 box36653_15_gram572_run0_eq (box36653_15_gram572_run8_eq)

def box36653_15_gram572 : Tree 11 := .close 15 0xa460a6506520a0836052a3606530652053a8a685a354a054605265805480
private theorem box36653_15_gram572_checked : box36653_15_gram572.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram571_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram572_run (by decide +kernel)

private def box36653_15_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram571_right.bind (run row36653Orientation.signs 8 0x503232603250532053a8a385a354605232513150653053a8a354543153a8a360a685))).map Grid.toRows)
private def box36653_15_gram573_run0 : Option (Grid 11) := box36653_15_gram573_run0Rows.map Grid.ofRows
private theorem box36653_15_gram573_run0_eq : (box36653_15_gram571_right.bind (run row36653Orientation.signs 8 0x503232603250532053a8a385a354605232513150653053a8a354543153a8a360a685)) = box36653_15_gram573_run0 := by decide +kernel

private def box36653_15_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram573_run0.bind (run row36653Orientation.signs 8 0x503232603250532053a8a385a35460523251))).map Grid.toRows)
private def box36653_15_gram573_run8 : Option (Grid 11) := box36653_15_gram573_run8Rows.map Grid.ofRows
private theorem box36653_15_gram573_run8_eq : (box36653_15_gram573_run0.bind (run row36653Orientation.signs 8 0x503232603250532053a8a385a35460523251)) = box36653_15_gram573_run8 := by decide +kernel

private def box36653_15_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram573_run8.bind (run row36653Orientation.signs 1 0x5032))).map Grid.toRows)
private def box36653_15_gram573_run16 : Option (Grid 11) := box36653_15_gram573_run16Rows.map Grid.ofRows
private theorem box36653_15_gram573_run16_eq : (box36653_15_gram573_run8.bind (run row36653Orientation.signs 1 0x5032)) = box36653_15_gram573_run16 := by decide +kernel

private theorem box36653_15_gram573_run : box36653_15_gram571_right.bind (run row36653Orientation.signs 17 0x503232603250532053a8a385a354605232513150653053a8a354543153a8a360a685) = box36653_15_gram573_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x503232603250532053a8a385a354605232513150653053a8a354543153a8a360a685 box36653_15_gram573_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x503232603250532053a8a385a35460523251 box36653_15_gram573_run8_eq (box36653_15_gram573_run16_eq))

def box36653_15_gram573 : Tree 11 := .close 17 0x503232603250532053a8a385a354605232513150653053a8a354543153a8a360a685
private theorem box36653_15_gram573_checked : box36653_15_gram573.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram571_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram573_run (by decide +kernel)

def box36653_15_gram571 : Tree 11 := .split 16 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150 5 8 (-127423732327198) box36653_15_gram572 box36653_15_gram573
private theorem box36653_15_gram571_checked : box36653_15_gram571.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram561_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram571_run box36653_15_gram571_left_eq box36653_15_gram571_right_eq box36653_15_gram572_checked box36653_15_gram573_checked

def box36653_15_gram561 : Tree 11 := .split 3 0x425140512150 0 8 (127423732327198) box36653_15_gram562 box36653_15_gram571
private theorem box36653_15_gram561_checked : box36653_15_gram561.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram545_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram561_run box36653_15_gram561_left_eq box36653_15_gram561_right_eq box36653_15_gram562_checked box36653_15_gram571_checked

def box36653_15_gram545 : Tree 11 := .split 0 0x0 0 5 (127423732327198) box36653_15_gram546 box36653_15_gram561
private theorem box36653_15_gram545_checked : box36653_15_gram545.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram537_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram545_run box36653_15_gram545_left_eq box36653_15_gram545_right_eq box36653_15_gram546_checked box36653_15_gram561_checked

def box36653_15_gram537 : Tree 11 := .split 1 0xa083 5 8 (-151981013213558) box36653_15_gram538 box36653_15_gram545
private theorem box36653_15_gram537_checked : box36653_15_gram537.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram536_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram537_run box36653_15_gram537_left_eq box36653_15_gram537_right_eq box36653_15_gram538_checked box36653_15_gram545_checked

private def box36653_15_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram536_right.bind (run row36653Orientation.signs 8 0x428653208210408581526052658081308210))).map Grid.toRows)
private def box36653_15_gram574_run0 : Option (Grid 11) := box36653_15_gram574_run0Rows.map Grid.ofRows
private theorem box36653_15_gram574_run0_eq : (box36653_15_gram536_right.bind (run row36653Orientation.signs 8 0x428653208210408581526052658081308210)) = box36653_15_gram574_run0 := by decide +kernel

private def box36653_15_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram574_run0.bind (run row36653Orientation.signs 1 0x4286))).map Grid.toRows)
private def box36653_15_gram574_run8 : Option (Grid 11) := box36653_15_gram574_run8Rows.map Grid.ofRows
private theorem box36653_15_gram574_run8_eq : (box36653_15_gram574_run0.bind (run row36653Orientation.signs 1 0x4286)) = box36653_15_gram574_run8 := by decide +kernel

private theorem box36653_15_gram574_run : box36653_15_gram536_right.bind (run row36653Orientation.signs 9 0x428653208210408581526052658081308210) = box36653_15_gram574_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x428653208210408581526052658081308210 box36653_15_gram574_run0_eq (box36653_15_gram574_run8_eq)

private def box36653_15_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram574_run8 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram574_left : Option (Grid 11) := box36653_15_gram574_leftRows.map Grid.ofRows
private theorem box36653_15_gram574_left_eq : splitChild? row36653Orientation.signs box36653_15_gram574_run8 0 0 5 8 (-151981013213558) false = box36653_15_gram574_left := by decide +kernel

private def box36653_15_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram574_run8 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram574_right : Option (Grid 11) := box36653_15_gram574_rightRows.map Grid.ofRows
private theorem box36653_15_gram574_right_eq : splitChild? row36653Orientation.signs box36653_15_gram574_run8 0 0 5 8 (-151981013213558) true = box36653_15_gram574_right := by decide +kernel

private def box36653_15_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram574_left.bind (run row36653Orientation.signs 8 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a154506261526052438053603260215054108210421040855062605265808150))).map Grid.toRows)
private def box36653_15_gram575_run0 : Option (Grid 11) := box36653_15_gram575_run0Rows.map Grid.ofRows
private theorem box36653_15_gram575_run0_eq : (box36653_15_gram574_left.bind (run row36653Orientation.signs 8 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a154506261526052438053603260215054108210421040855062605265808150)) = box36653_15_gram575_run0 := by decide +kernel

private def box36653_15_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram575_run0.bind (run row36653Orientation.signs 8 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a1545062615260524380536032602150))).map Grid.toRows)
private def box36653_15_gram575_run8 : Option (Grid 11) := box36653_15_gram575_run8Rows.map Grid.ofRows
private theorem box36653_15_gram575_run8_eq : (box36653_15_gram575_run0.bind (run row36653Orientation.signs 8 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a1545062615260524380536032602150)) = box36653_15_gram575_run8 := by decide +kernel

private def box36653_15_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram575_run8.bind (run row36653Orientation.signs 8 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254))).map Grid.toRows)
private def box36653_15_gram575_run16 : Option (Grid 11) := box36653_15_gram575_run16Rows.map Grid.ofRows
private theorem box36653_15_gram575_run16_eq : (box36653_15_gram575_run8.bind (run row36653Orientation.signs 8 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254)) = box36653_15_gram575_run16 := by decide +kernel

private def box36653_15_gram575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram575_run16.bind (run row36653Orientation.signs 8 0xa153a143a482a3423160635043506520))).map Grid.toRows)
private def box36653_15_gram575_run24 : Option (Grid 11) := box36653_15_gram575_run24Rows.map Grid.ofRows
private theorem box36653_15_gram575_run24_eq : (box36653_15_gram575_run16.bind (run row36653Orientation.signs 8 0xa153a143a482a3423160635043506520)) = box36653_15_gram575_run24 := by decide +kernel

private theorem box36653_15_gram575_run : box36653_15_gram574_left.bind (run row36653Orientation.signs 32 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a154506261526052438053603260215054108210421040855062605265808150) = box36653_15_gram575_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a154506261526052438053603260215054108210421040855062605265808150 box36653_15_gram575_run0_eq (run_from_eq row36653Orientation.signs 8 16 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a1545062615260524380536032602150 box36653_15_gram575_run8_eq (run_from_eq row36653Orientation.signs 8 8 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254 box36653_15_gram575_run16_eq (box36653_15_gram575_run24_eq)))

def box36653_15_gram575 : Tree 11 := .close 32 0xa153a143a482a342316063504350652053208210421032a8438553a4a354a254a154506261526052438053603260215054108210421040855062605265808150
private theorem box36653_15_gram575_checked : box36653_15_gram575.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram574_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram575_run (by decide +kernel)

private def box36653_15_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram574_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_15_gram576_run0 : Option (Grid 11) := box36653_15_gram576_run0Rows.map Grid.ofRows
private theorem box36653_15_gram576_run0_eq : (box36653_15_gram574_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_15_gram576_run0 := by decide +kernel

private theorem box36653_15_gram576_run : box36653_15_gram574_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_15_gram576_run0 :=
  box36653_15_gram576_run0_eq

private def box36653_15_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram576_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram576_left : Option (Grid 11) := box36653_15_gram576_leftRows.map Grid.ofRows
private theorem box36653_15_gram576_left_eq : splitChild? row36653Orientation.signs box36653_15_gram576_run0 0 0 0 5 (127423732327198) false = box36653_15_gram576_left := by decide +kernel

private def box36653_15_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram576_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram576_right : Option (Grid 11) := box36653_15_gram576_rightRows.map Grid.ofRows
private theorem box36653_15_gram576_right_eq : splitChild? row36653Orientation.signs box36653_15_gram576_run0 0 0 0 5 (127423732327198) true = box36653_15_gram576_right := by decide +kernel

private def box36653_15_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram576_left.bind (run row36653Orientation.signs 8 0x5360326082104286a2858152821081528210421021505320))).map Grid.toRows)
private def box36653_15_gram577_run0 : Option (Grid 11) := box36653_15_gram577_run0Rows.map Grid.ofRows
private theorem box36653_15_gram577_run0_eq : (box36653_15_gram576_left.bind (run row36653Orientation.signs 8 0x5360326082104286a2858152821081528210421021505320)) = box36653_15_gram577_run0 := by decide +kernel

private def box36653_15_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram577_run0.bind (run row36653Orientation.signs 4 0x5360326082104286))).map Grid.toRows)
private def box36653_15_gram577_run8 : Option (Grid 11) := box36653_15_gram577_run8Rows.map Grid.ofRows
private theorem box36653_15_gram577_run8_eq : (box36653_15_gram577_run0.bind (run row36653Orientation.signs 4 0x5360326082104286)) = box36653_15_gram577_run8 := by decide +kernel

private theorem box36653_15_gram577_run : box36653_15_gram576_left.bind (run row36653Orientation.signs 12 0x5360326082104286a2858152821081528210421021505320) = box36653_15_gram577_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x5360326082104286a2858152821081528210421021505320 box36653_15_gram577_run0_eq (box36653_15_gram577_run8_eq)

private def box36653_15_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram577_run8 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram577_left : Option (Grid 11) := box36653_15_gram577_leftRows.map Grid.ofRows
private theorem box36653_15_gram577_left_eq : splitChild? row36653Orientation.signs box36653_15_gram577_run8 0 0 0 8 (176538294099918) false = box36653_15_gram577_left := by decide +kernel

private def box36653_15_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram577_run8 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram577_right : Option (Grid 11) := box36653_15_gram577_rightRows.map Grid.ofRows
private theorem box36653_15_gram577_right_eq : splitChild? row36653Orientation.signs box36653_15_gram577_run8 0 0 0 8 (176538294099918) true = box36653_15_gram577_right := by decide +kernel

private def box36653_15_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram577_left.bind (run row36653Orientation.signs 3 0x53a8a3424380))).map Grid.toRows)
private def box36653_15_gram578_run0 : Option (Grid 11) := box36653_15_gram578_run0Rows.map Grid.ofRows
private theorem box36653_15_gram578_run0_eq : (box36653_15_gram577_left.bind (run row36653Orientation.signs 3 0x53a8a3424380)) = box36653_15_gram578_run0 := by decide +kernel

private theorem box36653_15_gram578_run : box36653_15_gram577_left.bind (run row36653Orientation.signs 3 0x53a8a3424380) = box36653_15_gram578_run0 :=
  box36653_15_gram578_run0_eq

private def box36653_15_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram578_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram578_left : Option (Grid 11) := box36653_15_gram578_leftRows.map Grid.ofRows
private theorem box36653_15_gram578_left_eq : splitChild? row36653Orientation.signs box36653_15_gram578_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram578_left := by decide +kernel

private def box36653_15_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram578_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram578_right : Option (Grid 11) := box36653_15_gram578_rightRows.map Grid.ofRows
private theorem box36653_15_gram578_right_eq : splitChild? row36653Orientation.signs box36653_15_gram578_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram578_right := by decide +kernel

private def box36653_15_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram578_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150))).map Grid.toRows)
private def box36653_15_gram579_run0 : Option (Grid 11) := box36653_15_gram579_run0Rows.map Grid.ofRows
private theorem box36653_15_gram579_run0_eq : (box36653_15_gram578_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150)) = box36653_15_gram579_run0 := by decide +kernel

private theorem box36653_15_gram579_run : box36653_15_gram578_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150) = box36653_15_gram579_run0 :=
  box36653_15_gram579_run0_eq

def box36653_15_gram579 : Tree 11 := .close 8 0x532053a832a8a285a354543131808150
private theorem box36653_15_gram579_checked : box36653_15_gram579.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram578_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram579_run (by decide +kernel)

private def box36653_15_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram578_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a2853285))).map Grid.toRows)
private def box36653_15_gram580_run0 : Option (Grid 11) := box36653_15_gram580_run0Rows.map Grid.ofRows
private theorem box36653_15_gram580_run0_eq : (box36653_15_gram578_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a2853285)) = box36653_15_gram580_run0 := by decide +kernel

private def box36653_15_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram580_run0.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_15_gram580_run8 : Option (Grid 11) := box36653_15_gram580_run8Rows.map Grid.ofRows
private theorem box36653_15_gram580_run8_eq : (box36653_15_gram580_run0.bind (run row36653Orientation.signs 1 0x5320)) = box36653_15_gram580_run8 := by decide +kernel

private theorem box36653_15_gram580_run : box36653_15_gram578_right.bind (run row36653Orientation.signs 9 0x532053a832a8a3545431312053a8a2853285) = box36653_15_gram580_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x532053a832a8a3545431312053a8a2853285 box36653_15_gram580_run0_eq (box36653_15_gram580_run8_eq)

def box36653_15_gram580 : Tree 11 := .close 9 0x532053a832a8a3545431312053a8a2853285
private theorem box36653_15_gram580_checked : box36653_15_gram580.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram578_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram580_run (by decide +kernel)

def box36653_15_gram578 : Tree 11 := .split 3 0x53a8a3424380 5 8 (-127423732327198) box36653_15_gram579 box36653_15_gram580
private theorem box36653_15_gram578_checked : box36653_15_gram578.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram577_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram578_run box36653_15_gram578_left_eq box36653_15_gram578_right_eq box36653_15_gram579_checked box36653_15_gram580_checked

private def box36653_15_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram577_right.bind (run row36653Orientation.signs 8 0x50323260325053a832a86052a34243804286a285408565808210))).map Grid.toRows)
private def box36653_15_gram581_run0 : Option (Grid 11) := box36653_15_gram581_run0Rows.map Grid.ofRows
private theorem box36653_15_gram581_run0_eq : (box36653_15_gram577_right.bind (run row36653Orientation.signs 8 0x50323260325053a832a86052a34243804286a285408565808210)) = box36653_15_gram581_run0 := by decide +kernel

private def box36653_15_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram581_run0.bind (run row36653Orientation.signs 5 0x50323260325053a832a8))).map Grid.toRows)
private def box36653_15_gram581_run8 : Option (Grid 11) := box36653_15_gram581_run8Rows.map Grid.ofRows
private theorem box36653_15_gram581_run8_eq : (box36653_15_gram581_run0.bind (run row36653Orientation.signs 5 0x50323260325053a832a8)) = box36653_15_gram581_run8 := by decide +kernel

private theorem box36653_15_gram581_run : box36653_15_gram577_right.bind (run row36653Orientation.signs 13 0x50323260325053a832a86052a34243804286a285408565808210) = box36653_15_gram581_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x50323260325053a832a86052a34243804286a285408565808210 box36653_15_gram581_run0_eq (box36653_15_gram581_run8_eq)

def box36653_15_gram581 : Tree 11 := .close 13 0x50323260325053a832a86052a34243804286a285408565808210
private theorem box36653_15_gram581_checked : box36653_15_gram581.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram577_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram581_run (by decide +kernel)

def box36653_15_gram577 : Tree 11 := .split 12 0x5360326082104286a2858152821081528210421021505320 0 8 (176538294099918) box36653_15_gram578 box36653_15_gram581
private theorem box36653_15_gram577_checked : box36653_15_gram577.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram576_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram577_run box36653_15_gram577_left_eq box36653_15_gram577_right_eq box36653_15_gram578_checked box36653_15_gram581_checked

private def box36653_15_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram576_right.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085a0528052605242514051658021506520))).map Grid.toRows)
private def box36653_15_gram582_run0 : Option (Grid 11) := box36653_15_gram582_run0Rows.map Grid.ofRows
private theorem box36653_15_gram582_run0_eq : (box36653_15_gram576_right.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085a0528052605242514051658021506520)) = box36653_15_gram582_run0 := by decide +kernel

private def box36653_15_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram582_run0.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085))).map Grid.toRows)
private def box36653_15_gram582_run8 : Option (Grid 11) := box36653_15_gram582_run8Rows.map Grid.ofRows
private theorem box36653_15_gram582_run8_eq : (box36653_15_gram582_run0.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085)) = box36653_15_gram582_run8 := by decide +kernel

private def box36653_15_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram582_run8.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260))).map Grid.toRows)
private def box36653_15_gram582_run16 : Option (Grid 11) := box36653_15_gram582_run16Rows.map Grid.ofRows
private theorem box36653_15_gram582_run16_eq : (box36653_15_gram582_run8.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260)) = box36653_15_gram582_run16 := by decide +kernel

private def box36653_15_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram582_run16.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054))).map Grid.toRows)
private def box36653_15_gram582_run24 : Option (Grid 11) := box36653_15_gram582_run24Rows.map Grid.ofRows
private theorem box36653_15_gram582_run24_eq : (box36653_15_gram582_run16.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054)) = box36653_15_gram582_run24 := by decide +kernel

private def box36653_15_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram582_run24.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360))).map Grid.toRows)
private def box36653_15_gram582_run32 : Option (Grid 11) := box36653_15_gram582_run32Rows.map Grid.ofRows
private theorem box36653_15_gram582_run32_eq : (box36653_15_gram582_run24.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360)) = box36653_15_gram582_run32 := by decide +kernel

private def box36653_15_gram582_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram582_run32.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a64361436052653154313260))).map Grid.toRows)
private def box36653_15_gram582_run40 : Option (Grid 11) := box36653_15_gram582_run40Rows.map Grid.ofRows
private theorem box36653_15_gram582_run40_eq : (box36653_15_gram582_run32.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385a3542153a64361436052653154313260)) = box36653_15_gram582_run40 := by decide +kernel

private def box36653_15_gram582_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram582_run40.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385))).map Grid.toRows)
private def box36653_15_gram582_run48 : Option (Grid 11) := box36653_15_gram582_run48Rows.map Grid.ofRows
private theorem box36653_15_gram582_run48_eq : (box36653_15_gram582_run40.bind (run row36653Orientation.signs 8 0xa45343615431436031605320612063a8a6854385)) = box36653_15_gram582_run48 := by decide +kernel

private def box36653_15_gram582_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram582_run48.bind (run row36653Orientation.signs 2 0xa4534361))).map Grid.toRows)
private def box36653_15_gram582_run56 : Option (Grid 11) := box36653_15_gram582_run56Rows.map Grid.ofRows
private theorem box36653_15_gram582_run56_eq : (box36653_15_gram582_run48.bind (run row36653Orientation.signs 2 0xa4534361)) = box36653_15_gram582_run56 := by decide +kernel

private theorem box36653_15_gram582_run : box36653_15_gram576_right.bind (run row36653Orientation.signs 58 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085a0528052605242514051658021506520) = box36653_15_gram582_run56 :=
  run_from_eq row36653Orientation.signs 8 50 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085a0528052605242514051658021506520 box36653_15_gram582_run0_eq (run_from_eq row36653Orientation.signs 8 42 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085 box36653_15_gram582_run8_eq (run_from_eq row36653Orientation.signs 8 34 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260 box36653_15_gram582_run16_eq (run_from_eq row36653Orientation.signs 8 26 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054 box36653_15_gram582_run24_eq (run_from_eq row36653Orientation.signs 8 18 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360 box36653_15_gram582_run32_eq (run_from_eq row36653Orientation.signs 8 10 0xa45343615431436031605320612063a8a6854385a3542153a64361436052653154313260 box36653_15_gram582_run40_eq (run_from_eq row36653Orientation.signs 8 2 0xa45343615431436031605320612063a8a6854385 box36653_15_gram582_run48_eq (box36653_15_gram582_run56_eq)))))))

def box36653_15_gram582 : Tree 11 := .close 58 0xa45343615431436031605320612063a8a6854385a3542153a643614360526531543132603160325053a832a861436052a3604360316065106410a685a285a3656184a054a64381526052a3426431438053608260816031606150652061205410a6854085a0528052605242514051658021506520
private theorem box36653_15_gram582_checked : box36653_15_gram582.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram576_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram582_run (by decide +kernel)

def box36653_15_gram576 : Tree 11 := .split 1 0xa285 0 5 (127423732327198) box36653_15_gram577 box36653_15_gram582
private theorem box36653_15_gram576_checked : box36653_15_gram576.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram574_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram576_run box36653_15_gram576_left_eq box36653_15_gram576_right_eq box36653_15_gram577_checked box36653_15_gram582_checked

def box36653_15_gram574 : Tree 11 := .split 9 0x428653208210408581526052658081308210 5 8 (-151981013213558) box36653_15_gram575 box36653_15_gram576
private theorem box36653_15_gram574_checked : box36653_15_gram574.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram536_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram574_run box36653_15_gram574_left_eq box36653_15_gram574_right_eq box36653_15_gram575_checked box36653_15_gram576_checked

def box36653_15_gram536 : Tree 11 := .split 1 0x2150 0 8 (151981013213558) box36653_15_gram537 box36653_15_gram574
theorem box36653_15_gram536_checked : box36653_15_gram536.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram535_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram536_run box36653_15_gram536_left_eq box36653_15_gram536_right_eq box36653_15_gram537_checked box36653_15_gram574_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
