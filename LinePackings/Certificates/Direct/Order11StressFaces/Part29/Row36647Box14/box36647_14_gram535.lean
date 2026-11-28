module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram535_run : box36647_14_gram519_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram519_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram519_right

private def box36647_14_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram519_right 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram535_left : Option (Grid 11) := box36647_14_gram535_leftRows.map Grid.ofRows
private theorem box36647_14_gram535_left_eq : splitChild? row36647Orientation.signs box36647_14_gram519_right 0 0 4 6 (-188337404563329) false = box36647_14_gram535_left := by decide +kernel

private def box36647_14_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram519_right 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram535_right : Option (Grid 11) := box36647_14_gram535_rightRows.map Grid.ofRows
private theorem box36647_14_gram535_right_eq : splitChild? row36647Orientation.signs box36647_14_gram519_right 0 0 4 6 (-188337404563329) true = box36647_14_gram535_right := by decide +kernel

private def box36647_14_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram535_left.bind (run row36647Orientation.signs 7 0x429692a66194a964915486949564))).map Grid.toRows)
private def box36647_14_gram536_run0 : Option (Grid 11) := box36647_14_gram536_run0Rows.map Grid.ofRows
private theorem box36647_14_gram536_run0_eq : (box36647_14_gram535_left.bind (run row36647Orientation.signs 7 0x429692a66194a964915486949564)) = box36647_14_gram536_run0 := by decide +kernel

private theorem box36647_14_gram536_run : box36647_14_gram535_left.bind (run row36647Orientation.signs 7 0x429692a66194a964915486949564) = box36647_14_gram536_run0 :=
  box36647_14_gram536_run0_eq

private def box36647_14_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram536_run0 0 0 5 6 (163498258252306) false).map Grid.toRows)
private def box36647_14_gram536_left : Option (Grid 11) := box36647_14_gram536_leftRows.map Grid.ofRows
private theorem box36647_14_gram536_left_eq : splitChild? row36647Orientation.signs box36647_14_gram536_run0 0 0 5 6 (163498258252306) false = box36647_14_gram536_left := by decide +kernel

private def box36647_14_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram536_run0 0 0 5 6 (163498258252306) true).map Grid.toRows)
private def box36647_14_gram536_right : Option (Grid 11) := box36647_14_gram536_rightRows.map Grid.ofRows
private theorem box36647_14_gram536_right_eq : splitChild? row36647Orientation.signs box36647_14_gram536_run0 0 0 5 6 (163498258252306) true = box36647_14_gram536_right := by decide +kernel

private def box36647_14_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram536_left.bind (run row36647Orientation.signs 8 0x405182a9985485a6a96421a6a465a265506260525061))).map Grid.toRows)
private def box36647_14_gram537_run0 : Option (Grid 11) := box36647_14_gram537_run0Rows.map Grid.ofRows
private theorem box36647_14_gram537_run0_eq : (box36647_14_gram536_left.bind (run row36647Orientation.signs 8 0x405182a9985485a6a96421a6a465a265506260525061)) = box36647_14_gram537_run0 := by decide +kernel

private def box36647_14_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram537_run0.bind (run row36647Orientation.signs 3 0x405182a99854))).map Grid.toRows)
private def box36647_14_gram537_run8 : Option (Grid 11) := box36647_14_gram537_run8Rows.map Grid.ofRows
private theorem box36647_14_gram537_run8_eq : (box36647_14_gram537_run0.bind (run row36647Orientation.signs 3 0x405182a99854)) = box36647_14_gram537_run8 := by decide +kernel

private theorem box36647_14_gram537_run : box36647_14_gram536_left.bind (run row36647Orientation.signs 11 0x405182a9985485a6a96421a6a465a265506260525061) = box36647_14_gram537_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x405182a9985485a6a96421a6a465a265506260525061 box36647_14_gram537_run0_eq (box36647_14_gram537_run8_eq)

private def box36647_14_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram537_run8 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram537_left : Option (Grid 11) := box36647_14_gram537_leftRows.map Grid.ofRows
private theorem box36647_14_gram537_left_eq : splitChild? row36647Orientation.signs box36647_14_gram537_run8 0 0 4 5 (21905282244463) false = box36647_14_gram537_left := by decide +kernel

private def box36647_14_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram537_run8 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram537_right : Option (Grid 11) := box36647_14_gram537_rightRows.map Grid.ofRows
private theorem box36647_14_gram537_right_eq : splitChild? row36647Orientation.signs box36647_14_gram537_run8 0 0 4 5 (21905282244463) true = box36647_14_gram537_right := by decide +kernel

private def box36647_14_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram537_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6915481548672))).map Grid.toRows)
private def box36647_14_gram538_run0 : Option (Grid 11) := box36647_14_gram538_run0Rows.map Grid.ofRows
private theorem box36647_14_gram538_run0_eq : (box36647_14_gram537_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6915481548672)) = box36647_14_gram538_run0 := by decide +kernel

private theorem box36647_14_gram538_run : box36647_14_gram537_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6915481548672) = box36647_14_gram538_run0 :=
  box36647_14_gram538_run0_eq

private def box36647_14_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram538_run0 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram538_left : Option (Grid 11) := box36647_14_gram538_leftRows.map Grid.ofRows
private theorem box36647_14_gram538_left_eq : splitChild? row36647Orientation.signs box36647_14_gram538_run0 0 0 4 6 (-194501557241806) false = box36647_14_gram538_left := by decide +kernel

private def box36647_14_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram538_run0 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram538_right : Option (Grid 11) := box36647_14_gram538_rightRows.map Grid.ofRows
private theorem box36647_14_gram538_right_eq : splitChild? row36647Orientation.signs box36647_14_gram538_run0 0 0 4 6 (-194501557241806) true = box36647_14_gram538_right := by decide +kernel

private def box36647_14_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram538_left.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a67496a465426586946194956486546154))).map Grid.toRows)
private def box36647_14_gram539_run0 : Option (Grid 11) := box36647_14_gram539_run0Rows.map Grid.ofRows
private theorem box36647_14_gram539_run0_eq : (box36647_14_gram538_left.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a67496a465426586946194956486546154)) = box36647_14_gram539_run0 := by decide +kernel

private def box36647_14_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram539_run0.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a6))).map Grid.toRows)
private def box36647_14_gram539_run8 : Option (Grid 11) := box36647_14_gram539_run8Rows.map Grid.ofRows
private theorem box36647_14_gram539_run8_eq : (box36647_14_gram539_run0.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a6)) = box36647_14_gram539_run8 := by decide +kernel

private def box36647_14_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram539_run8.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854))).map Grid.toRows)
private def box36647_14_gram539_run16 : Option (Grid 11) := box36647_14_gram539_run16Rows.map Grid.ofRows
private theorem box36647_14_gram539_run16_eq : (box36647_14_gram539_run8.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854)) = box36647_14_gram539_run16 := by decide +kernel

private def box36647_14_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram539_run16.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a9))).map Grid.toRows)
private def box36647_14_gram539_run24 : Option (Grid 11) := box36647_14_gram539_run24Rows.map Grid.ofRows
private theorem box36647_14_gram539_run24_eq : (box36647_14_gram539_run16.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a9)) = box36647_14_gram539_run24 := by decide +kernel

private def box36647_14_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram539_run24.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a961))).map Grid.toRows)
private def box36647_14_gram539_run32 : Option (Grid 11) := box36647_14_gram539_run32Rows.map Grid.ofRows
private theorem box36647_14_gram539_run32_eq : (box36647_14_gram539_run24.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a961)) = box36647_14_gram539_run32 := by decide +kernel

private def box36647_14_gram539_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram539_run32.bind (run row36647Orientation.signs 1 0xa098))).map Grid.toRows)
private def box36647_14_gram539_run40 : Option (Grid 11) := box36647_14_gram539_run40Rows.map Grid.ofRows
private theorem box36647_14_gram539_run40_eq : (box36647_14_gram539_run32.bind (run row36647Orientation.signs 1 0xa098)) = box36647_14_gram539_run40 := by decide +kernel

private theorem box36647_14_gram539_run : box36647_14_gram538_left.bind (run row36647Orientation.signs 41 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a67496a465426586946194956486546154) = box36647_14_gram539_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a67496a465426586946194956486546154 box36647_14_gram539_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a6 box36647_14_gram539_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854 box36647_14_gram539_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a9 box36647_14_gram539_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa098a065a08450849854605250424081a961 box36647_14_gram539_run32_eq (box36647_14_gram539_run40_eq)))))

def box36647_14_gram539 : Tree 11 := .close 41 0xa098a065a08450849854605250424081a96190615061905140518120821082a981a985a642969276216580656194a9649854865476549254915450626052506185a67496a465426586946194956486546154
private theorem box36647_14_gram539_checked : box36647_14_gram539.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram538_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram539_run (by decide +kernel)

private def box36647_14_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram538_right.bind (run row36647Orientation.signs 8 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052506185a6a46542656194956486546154))).map Grid.toRows)
private def box36647_14_gram540_run0 : Option (Grid 11) := box36647_14_gram540_run0Rows.map Grid.ofRows
private theorem box36647_14_gram540_run0_eq : (box36647_14_gram538_right.bind (run row36647Orientation.signs 8 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052506185a6a46542656194956486546154)) = box36647_14_gram540_run0 := by decide +kernel

private def box36647_14_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram540_run0.bind (run row36647Orientation.signs 8 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052))).map Grid.toRows)
private def box36647_14_gram540_run8 : Option (Grid 11) := box36647_14_gram540_run8Rows.map Grid.ofRows
private theorem box36647_14_gram540_run8_eq : (box36647_14_gram540_run0.bind (run row36647Orientation.signs 8 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052)) = box36647_14_gram540_run8 := by decide +kernel

private def box36647_14_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram540_run8.bind (run row36647Orientation.signs 8 0x40854065508460525042408140518120821082a985a6))).map Grid.toRows)
private def box36647_14_gram540_run16 : Option (Grid 11) := box36647_14_gram540_run16Rows.map Grid.ofRows
private theorem box36647_14_gram540_run16_eq : (box36647_14_gram540_run8.bind (run row36647Orientation.signs 8 0x40854065508460525042408140518120821082a985a6)) = box36647_14_gram540_run16 := by decide +kernel

private def box36647_14_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram540_run16.bind (run row36647Orientation.signs 3 0x408540655084))).map Grid.toRows)
private def box36647_14_gram540_run24 : Option (Grid 11) := box36647_14_gram540_run24Rows.map Grid.ofRows
private theorem box36647_14_gram540_run24_eq : (box36647_14_gram540_run16.bind (run row36647Orientation.signs 3 0x408540655084)) = box36647_14_gram540_run24 := by decide +kernel

private theorem box36647_14_gram540_run : box36647_14_gram538_right.bind (run row36647Orientation.signs 27 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052506185a6a46542656194956486546154) = box36647_14_gram540_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052506185a6a46542656194956486546154 box36647_14_gram540_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052 box36647_14_gram540_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x40854065508460525042408140518120821082a985a6 box36647_14_gram540_run16_eq (box36647_14_gram540_run24_eq)))

def box36647_14_gram540 : Tree 11 := .close 27 0x40854065508460525042408140518120821082a985a681a621658065a9649854865461546052506185a6a46542656194956486546154
private theorem box36647_14_gram540_checked : box36647_14_gram540.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram538_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram540_run (by decide +kernel)

def box36647_14_gram538 : Tree 11 := .split 8 0x85a6865485a6865485a6915481548672 4 6 (-194501557241806) box36647_14_gram539 box36647_14_gram540
private theorem box36647_14_gram538_checked : box36647_14_gram538.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram537_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram538_run box36647_14_gram538_left_eq box36647_14_gram538_right_eq box36647_14_gram539_checked box36647_14_gram540_checked

private def box36647_14_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram537_right.bind (run row36647Orientation.signs 8 0x805450626052823085a99854a96150619041804185a981a961949154a062a961619495649154815461548672))).map Grid.toRows)
private def box36647_14_gram541_run0 : Option (Grid 11) := box36647_14_gram541_run0Rows.map Grid.ofRows
private theorem box36647_14_gram541_run0_eq : (box36647_14_gram537_right.bind (run row36647Orientation.signs 8 0x805450626052823085a99854a96150619041804185a981a961949154a062a961619495649154815461548672)) = box36647_14_gram541_run0 := by decide +kernel

private def box36647_14_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram541_run0.bind (run row36647Orientation.signs 8 0x805450626052823085a99854a96150619041804185a981a961949154))).map Grid.toRows)
private def box36647_14_gram541_run8 : Option (Grid 11) := box36647_14_gram541_run8Rows.map Grid.ofRows
private theorem box36647_14_gram541_run8_eq : (box36647_14_gram541_run0.bind (run row36647Orientation.signs 8 0x805450626052823085a99854a96150619041804185a981a961949154)) = box36647_14_gram541_run8 := by decide +kernel

private def box36647_14_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram541_run8.bind (run row36647Orientation.signs 6 0x805450626052823085a99854))).map Grid.toRows)
private def box36647_14_gram541_run16 : Option (Grid 11) := box36647_14_gram541_run16Rows.map Grid.ofRows
private theorem box36647_14_gram541_run16_eq : (box36647_14_gram541_run8.bind (run row36647Orientation.signs 6 0x805450626052823085a99854)) = box36647_14_gram541_run16 := by decide +kernel

private theorem box36647_14_gram541_run : box36647_14_gram537_right.bind (run row36647Orientation.signs 22 0x805450626052823085a99854a96150619041804185a981a961949154a062a961619495649154815461548672) = box36647_14_gram541_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x805450626052823085a99854a96150619041804185a981a961949154a062a961619495649154815461548672 box36647_14_gram541_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x805450626052823085a99854a96150619041804185a981a961949154 box36647_14_gram541_run8_eq (box36647_14_gram541_run16_eq))

private def box36647_14_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram541_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram541_left : Option (Grid 11) := box36647_14_gram541_leftRows.map Grid.ofRows
private theorem box36647_14_gram541_left_eq : splitChild? row36647Orientation.signs box36647_14_gram541_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram541_left := by decide +kernel

private def box36647_14_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram541_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram541_right : Option (Grid 11) := box36647_14_gram541_rightRows.map Grid.ofRows
private theorem box36647_14_gram541_right_eq : splitChild? row36647Orientation.signs box36647_14_gram541_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram541_right := by decide +kernel

private def box36647_14_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram541_left.bind (run row36647Orientation.signs 8 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a682964265a16521658694956486546154))).map Grid.toRows)
private def box36647_14_gram542_run0 : Option (Grid 11) := box36647_14_gram542_run0Rows.map Grid.ofRows
private theorem box36647_14_gram542_run0_eq : (box36647_14_gram541_left.bind (run row36647Orientation.signs 8 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a682964265a16521658694956486546154)) = box36647_14_gram542_run0 := by decide +kernel

private def box36647_14_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram542_run0.bind (run row36647Orientation.signs 8 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a6))).map Grid.toRows)
private def box36647_14_gram542_run8 : Option (Grid 11) := box36647_14_gram542_run8Rows.map Grid.ofRows
private theorem box36647_14_gram542_run8_eq : (box36647_14_gram542_run0.bind (run row36647Orientation.signs 8 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a6)) = box36647_14_gram542_run8 := by decide +kernel

private def box36647_14_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram542_run8.bind (run row36647Orientation.signs 8 0x5084508250424081405180418120821085a982a9429698549254))).map Grid.toRows)
private def box36647_14_gram542_run16 : Option (Grid 11) := box36647_14_gram542_run16Rows.map Grid.ofRows
private theorem box36647_14_gram542_run16_eq : (box36647_14_gram542_run8.bind (run row36647Orientation.signs 8 0x5084508250424081405180418120821085a982a9429698549254)) = box36647_14_gram542_run16 := by decide +kernel

private def box36647_14_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram542_run16.bind (run row36647Orientation.signs 5 0x50845082504240814051))).map Grid.toRows)
private def box36647_14_gram542_run24 : Option (Grid 11) := box36647_14_gram542_run24Rows.map Grid.ofRows
private theorem box36647_14_gram542_run24_eq : (box36647_14_gram542_run16.bind (run row36647Orientation.signs 5 0x50845082504240814051)) = box36647_14_gram542_run24 := by decide +kernel

private theorem box36647_14_gram542_run : box36647_14_gram541_left.bind (run row36647Orientation.signs 29 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a682964265a16521658694956486546154) = box36647_14_gram542_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a682964265a16521658694956486546154 box36647_14_gram542_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a6 box36647_14_gram542_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5084508250424081405180418120821085a982a9429698549254 box36647_14_gram542_run16_eq (box36647_14_gram542_run24_eq)))

def box36647_14_gram542 : Tree 11 := .close 29 0x5084508250424081405180418120821085a982a94296985492548154a96150618041812085a982a981a682964265a16521658694956486546154
private theorem box36647_14_gram542_checked : box36647_14_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram541_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram542_run (by decide +kernel)

private def box36647_14_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram541_right.bind (run row36647Orientation.signs 8 0xa654a4828290821082a990a898549254a961a06190618041812085a982a981a64265a1652165956486546154))).map Grid.toRows)
private def box36647_14_gram543_run0 : Option (Grid 11) := box36647_14_gram543_run0Rows.map Grid.ofRows
private theorem box36647_14_gram543_run0_eq : (box36647_14_gram541_right.bind (run row36647Orientation.signs 8 0xa654a4828290821082a990a898549254a961a06190618041812085a982a981a64265a1652165956486546154)) = box36647_14_gram543_run0 := by decide +kernel

private def box36647_14_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram543_run0.bind (run row36647Orientation.signs 8 0xa654a4828290821082a990a898549254a961a06190618041812085a9))).map Grid.toRows)
private def box36647_14_gram543_run8 : Option (Grid 11) := box36647_14_gram543_run8Rows.map Grid.ofRows
private theorem box36647_14_gram543_run8_eq : (box36647_14_gram543_run0.bind (run row36647Orientation.signs 8 0xa654a4828290821082a990a898549254a961a06190618041812085a9)) = box36647_14_gram543_run8 := by decide +kernel

private def box36647_14_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram543_run8.bind (run row36647Orientation.signs 6 0xa654a4828290821082a990a8))).map Grid.toRows)
private def box36647_14_gram543_run16 : Option (Grid 11) := box36647_14_gram543_run16Rows.map Grid.ofRows
private theorem box36647_14_gram543_run16_eq : (box36647_14_gram543_run8.bind (run row36647Orientation.signs 6 0xa654a4828290821082a990a8)) = box36647_14_gram543_run16 := by decide +kernel

private theorem box36647_14_gram543_run : box36647_14_gram541_right.bind (run row36647Orientation.signs 22 0xa654a4828290821082a990a898549254a961a06190618041812085a982a981a64265a1652165956486546154) = box36647_14_gram543_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0xa654a4828290821082a990a898549254a961a06190618041812085a982a981a64265a1652165956486546154 box36647_14_gram543_run0_eq (run_from_eq row36647Orientation.signs 8 6 0xa654a4828290821082a990a898549254a961a06190618041812085a9 box36647_14_gram543_run8_eq (box36647_14_gram543_run16_eq))

def box36647_14_gram543 : Tree 11 := .close 22 0xa654a4828290821082a990a898549254a961a06190618041812085a982a981a64265a1652165956486546154
private theorem box36647_14_gram543_checked : box36647_14_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram541_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram543_run (by decide +kernel)

def box36647_14_gram541 : Tree 11 := .split 22 0x805450626052823085a99854a96150619041804185a981a961949154a062a961619495649154815461548672 4 6 (-194501557241806) box36647_14_gram542 box36647_14_gram543
private theorem box36647_14_gram541_checked : box36647_14_gram541.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram537_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram541_run box36647_14_gram541_left_eq box36647_14_gram541_right_eq box36647_14_gram542_checked box36647_14_gram543_checked

def box36647_14_gram537 : Tree 11 := .split 11 0x405182a9985485a6a96421a6a465a265506260525061 4 5 (21905282244463) box36647_14_gram538 box36647_14_gram541
private theorem box36647_14_gram537_checked : box36647_14_gram537.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram536_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram537_run box36647_14_gram537_left_eq box36647_14_gram537_right_eq box36647_14_gram538_checked box36647_14_gram541_checked

private def box36647_14_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram536_right.bind (run row36647Orientation.signs 8 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a67465a265426595645062765260525061))).map Grid.toRows)
private def box36647_14_gram544_run0 : Option (Grid 11) := box36647_14_gram544_run0Rows.map Grid.ofRows
private theorem box36647_14_gram544_run0_eq : (box36647_14_gram536_right.bind (run row36647Orientation.signs 8 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a67465a265426595645062765260525061)) = box36647_14_gram544_run0 := by decide +kernel

private def box36647_14_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram544_run0.bind (run row36647Orientation.signs 8 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a6))).map Grid.toRows)
private def box36647_14_gram544_run8 : Option (Grid 11) := box36647_14_gram544_run8Rows.map Grid.ofRows
private theorem box36647_14_gram544_run8_eq : (box36647_14_gram544_run0.bind (run row36647Orientation.signs 8 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a6)) = box36647_14_gram544_run8 := by decide +kernel

private def box36647_14_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram544_run8.bind (run row36647Orientation.signs 8 0x21a9749642965062605285a9a961506140518095))).map Grid.toRows)
private def box36647_14_gram544_run16 : Option (Grid 11) := box36647_14_gram544_run16Rows.map Grid.ofRows
private theorem box36647_14_gram544_run16_eq : (box36647_14_gram544_run8.bind (run row36647Orientation.signs 8 0x21a9749642965062605285a9a961506140518095)) = box36647_14_gram544_run16 := by decide +kernel

private def box36647_14_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram544_run16.bind (run row36647Orientation.signs 2 0x21a97496))).map Grid.toRows)
private def box36647_14_gram544_run24 : Option (Grid 11) := box36647_14_gram544_run24Rows.map Grid.ofRows
private theorem box36647_14_gram544_run24_eq : (box36647_14_gram544_run16.bind (run row36647Orientation.signs 2 0x21a97496)) = box36647_14_gram544_run24 := by decide +kernel

private theorem box36647_14_gram544_run : box36647_14_gram536_right.bind (run row36647Orientation.signs 26 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a67465a265426595645062765260525061) = box36647_14_gram544_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a67465a265426595645062765260525061 box36647_14_gram544_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a6 box36647_14_gram544_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x21a9749642965062605285a9a961506140518095 box36647_14_gram544_run16_eq (box36647_14_gram544_run24_eq)))

private def box36647_14_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram544_run24 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram544_left : Option (Grid 11) := box36647_14_gram544_leftRows.map Grid.ofRows
private theorem box36647_14_gram544_left_eq : splitChild? row36647Orientation.signs box36647_14_gram544_run24 0 0 4 5 (21905282244463) false = box36647_14_gram544_left := by decide +kernel

private def box36647_14_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram544_run24 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram544_right : Option (Grid 11) := box36647_14_gram544_rightRows.map Grid.ofRows
private theorem box36647_14_gram544_right_eq : splitChild? row36647Orientation.signs box36647_14_gram544_run24 0 0 4 5 (21905282244463) true = box36647_14_gram544_right := by decide +kernel

private def box36647_14_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram544_left.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a94296819542656194956498549254915481547154615480544051))).map Grid.toRows)
private def box36647_14_gram545_run0 : Option (Grid 11) := box36647_14_gram545_run0Rows.map Grid.ofRows
private theorem box36647_14_gram545_run0_eq : (box36647_14_gram544_left.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a94296819542656194956498549254915481547154615480544051)) = box36647_14_gram545_run0 := by decide +kernel

private def box36647_14_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram545_run0.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a942968195426561949564))).map Grid.toRows)
private def box36647_14_gram545_run8 : Option (Grid 11) := box36647_14_gram545_run8Rows.map Grid.ofRows
private theorem box36647_14_gram545_run8_eq : (box36647_14_gram545_run0.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a942968195426561949564)) = box36647_14_gram545_run8 := by decide +kernel

private def box36647_14_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram545_run8.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041))).map Grid.toRows)
private def box36647_14_gram545_run16 : Option (Grid 11) := box36647_14_gram545_run16Rows.map Grid.ofRows
private theorem box36647_14_gram545_run16_eq : (box36647_14_gram545_run8.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041)) = box36647_14_gram545_run16 := by decide +kernel

private def box36647_14_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram545_run16.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a0625062))).map Grid.toRows)
private def box36647_14_gram545_run24 : Option (Grid 11) := box36647_14_gram545_run24Rows.map Grid.ofRows
private theorem box36647_14_gram545_run24_eq : (box36647_14_gram545_run16.bind (run row36647Orientation.signs 8 0x9820821082a990a89276908598549254a9828072a0625062)) = box36647_14_gram545_run24 := by decide +kernel

private def box36647_14_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram545_run24.bind (run row36647Orientation.signs 4 0x9820821082a990a8))).map Grid.toRows)
private def box36647_14_gram545_run32 : Option (Grid 11) := box36647_14_gram545_run32Rows.map Grid.ofRows
private theorem box36647_14_gram545_run32_eq : (box36647_14_gram545_run24.bind (run row36647Orientation.signs 4 0x9820821082a990a8)) = box36647_14_gram545_run32 := by decide +kernel

private theorem box36647_14_gram545_run : box36647_14_gram544_left.bind (run row36647Orientation.signs 36 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a94296819542656194956498549254915481547154615480544051) = box36647_14_gram545_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a94296819542656194956498549254915481547154615480544051 box36647_14_gram545_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a942968195426561949564 box36647_14_gram545_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041 box36647_14_gram545_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x9820821082a990a89276908598549254a9828072a0625062 box36647_14_gram545_run24_eq (box36647_14_gram545_run32_eq))))

def box36647_14_gram545 : Tree 11 := .close 36 0x9820821082a990a89276908598549254a9828072a062506260528742a961a0615061905190417041821085a982a94296819542656194956498549254915481547154615480544051
private theorem box36647_14_gram545_checked : box36647_14_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram544_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram545_run (by decide +kernel)

private def box36647_14_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram544_right.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a4657465426561949564985476546354925491548154715461548054))).map Grid.toRows)
private def box36647_14_gram546_run0 : Option (Grid 11) := box36647_14_gram546_run0Rows.map Grid.ofRows
private theorem box36647_14_gram546_run0_eq : (box36647_14_gram544_right.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a4657465426561949564985476546354925491548154715461548054)) = box36647_14_gram546_run0 := by decide +kernel

private def box36647_14_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram546_run0.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a46574654265619495649854))).map Grid.toRows)
private def box36647_14_gram546_run8 : Option (Grid 11) := box36647_14_gram546_run8Rows.map Grid.ofRows
private theorem box36647_14_gram546_run8_eq : (box36647_14_gram546_run0.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a46574654265619495649854)) = box36647_14_gram546_run8 := by decide +kernel

private def box36647_14_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram546_run8.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a942963176))).map Grid.toRows)
private def box36647_14_gram546_run16 : Option (Grid 11) := box36647_14_gram546_run16Rows.map Grid.ofRows
private theorem box36647_14_gram546_run16_eq : (box36647_14_gram546_run8.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a942963176)) = box36647_14_gram546_run16 := by decide +kernel

private def box36647_14_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram546_run16.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361))).map Grid.toRows)
private def box36647_14_gram546_run24 : Option (Grid 11) := box36647_14_gram546_run24Rows.map Grid.ofRows
private theorem box36647_14_gram546_run24_eq : (box36647_14_gram546_run16.bind (run row36647Orientation.signs 8 0xa92090a8a09892549054a083a092a062a34290814081a961a361)) = box36647_14_gram546_run24 := by decide +kernel

private def box36647_14_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram546_run24.bind (run row36647Orientation.signs 5 0xa92090a8a09892549054))).map Grid.toRows)
private def box36647_14_gram546_run32 : Option (Grid 11) := box36647_14_gram546_run32Rows.map Grid.ofRows
private theorem box36647_14_gram546_run32_eq : (box36647_14_gram546_run24.bind (run row36647Orientation.signs 5 0xa92090a8a09892549054)) = box36647_14_gram546_run32 := by decide +kernel

private theorem box36647_14_gram546_run : box36647_14_gram544_right.bind (run row36647Orientation.signs 37 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a4657465426561949564985476546354925491548154715461548054) = box36647_14_gram546_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a4657465426561949564985476546354925491548154715461548054 box36647_14_gram546_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a46574654265619495649854 box36647_14_gram546_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a942963176 box36647_14_gram546_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa92090a8a09892549054a083a092a062a34290814081a961a361 box36647_14_gram546_run24_eq (box36647_14_gram546_run32_eq))))

def box36647_14_gram546 : Tree 11 := .close 37 0xa92090a8a09892549054a083a092a062a34290814081a961a361905180418120821082a921a94296317681954375a4657465426561949564985476546354925491548154715461548054
private theorem box36647_14_gram546_checked : box36647_14_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram544_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram546_run (by decide +kernel)

def box36647_14_gram544 : Tree 11 := .split 26 0x21a9749642965062605285a9a961506140518095619498549254915450626052905185a67465a265426595645062765260525061 4 5 (21905282244463) box36647_14_gram545 box36647_14_gram546
private theorem box36647_14_gram544_checked : box36647_14_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram536_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram544_run box36647_14_gram544_left_eq box36647_14_gram544_right_eq box36647_14_gram545_checked box36647_14_gram546_checked

def box36647_14_gram536 : Tree 11 := .split 7 0x429692a66194a964915486949564 5 6 (163498258252306) box36647_14_gram537 box36647_14_gram544
private theorem box36647_14_gram536_checked : box36647_14_gram536.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram535_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram536_run box36647_14_gram536_left_eq box36647_14_gram536_right_eq box36647_14_gram537_checked box36647_14_gram544_checked

private def box36647_14_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram535_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_14_gram547_run0 : Option (Grid 11) := box36647_14_gram547_run0Rows.map Grid.ofRows
private theorem box36647_14_gram547_run0_eq : (box36647_14_gram535_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_14_gram547_run0 := by decide +kernel

private theorem box36647_14_gram547_run : box36647_14_gram535_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_14_gram547_run0 :=
  box36647_14_gram547_run0_eq

private def box36647_14_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram547_run0 0 0 5 6 (163498258252306) false).map Grid.toRows)
private def box36647_14_gram547_left : Option (Grid 11) := box36647_14_gram547_leftRows.map Grid.ofRows
private theorem box36647_14_gram547_left_eq : splitChild? row36647Orientation.signs box36647_14_gram547_run0 0 0 5 6 (163498258252306) false = box36647_14_gram547_left := by decide +kernel

private def box36647_14_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram547_run0 0 0 5 6 (163498258252306) true).map Grid.toRows)
private def box36647_14_gram547_right : Option (Grid 11) := box36647_14_gram547_rightRows.map Grid.ofRows
private theorem box36647_14_gram547_right_eq : splitChild? row36647Orientation.signs box36647_14_gram547_run0 0 0 5 6 (163498258252306) true = box36647_14_gram547_right := by decide +kernel

private def box36647_14_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram547_left.bind (run row36647Orientation.signs 8 0x85a68654a062605285a686a443a821a6a465a265))).map Grid.toRows)
private def box36647_14_gram548_run0 : Option (Grid 11) := box36647_14_gram548_run0Rows.map Grid.ofRows
private theorem box36647_14_gram548_run0_eq : (box36647_14_gram547_left.bind (run row36647Orientation.signs 8 0x85a68654a062605285a686a443a821a6a465a265)) = box36647_14_gram548_run0 := by decide +kernel

private def box36647_14_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram548_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_14_gram548_run8 : Option (Grid 11) := box36647_14_gram548_run8Rows.map Grid.ofRows
private theorem box36647_14_gram548_run8_eq : (box36647_14_gram548_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_14_gram548_run8 := by decide +kernel

private theorem box36647_14_gram548_run : box36647_14_gram547_left.bind (run row36647Orientation.signs 10 0x85a68654a062605285a686a443a821a6a465a265) = box36647_14_gram548_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a68654a062605285a686a443a821a6a465a265 box36647_14_gram548_run0_eq (box36647_14_gram548_run8_eq)

private def box36647_14_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram548_run8 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram548_left : Option (Grid 11) := box36647_14_gram548_leftRows.map Grid.ofRows
private theorem box36647_14_gram548_left_eq : splitChild? row36647Orientation.signs box36647_14_gram548_run8 0 0 4 5 (21905282244463) false = box36647_14_gram548_left := by decide +kernel

private def box36647_14_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram548_run8 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram548_right : Option (Grid 11) := box36647_14_gram548_rightRows.map Grid.ofRows
private theorem box36647_14_gram548_right_eq : splitChild? row36647Orientation.signs box36647_14_gram548_run8 0 0 4 5 (21905282244463) true = box36647_14_gram548_right := by decide +kernel

private def box36647_14_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram548_left.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a4654265619495648654635491548154715442515041))).map Grid.toRows)
private def box36647_14_gram549_run0 : Option (Grid 11) := box36647_14_gram549_run0Rows.map Grid.ofRows
private theorem box36647_14_gram549_run0_eq : (box36647_14_gram548_left.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a4654265619495648654635491548154715442515041)) = box36647_14_gram549_run0 := by decide +kernel

private def box36647_14_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run0.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a46542656194))).map Grid.toRows)
private def box36647_14_gram549_run8 : Option (Grid 11) := box36647_14_gram549_run8Rows.map Grid.ofRows
private theorem box36647_14_gram549_run8_eq : (box36647_14_gram549_run0.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a46542656194)) = box36647_14_gram549_run8 := by decide +kernel

private def box36647_14_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run8.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654))).map Grid.toRows)
private def box36647_14_gram549_run16 : Option (Grid 11) := box36647_14_gram549_run16Rows.map Grid.ofRows
private theorem box36647_14_gram549_run16_eq : (box36647_14_gram549_run8.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654)) = box36647_14_gram549_run16 := by decide +kernel

private def box36647_14_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run16.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a686542154))).map Grid.toRows)
private def box36647_14_gram549_run24 : Option (Grid 11) := box36647_14_gram549_run24Rows.map Grid.ofRows
private theorem box36647_14_gram549_run24_eq : (box36647_14_gram549_run16.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a686542154)) = box36647_14_gram549_run24 := by decide +kernel

private def box36647_14_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run24.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054))).map Grid.toRows)
private def box36647_14_gram549_run32 : Option (Grid 11) := box36647_14_gram549_run32Rows.map Grid.ofRows
private theorem box36647_14_gram549_run32_eq : (box36647_14_gram549_run24.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054)) = box36647_14_gram549_run32 := by decide +kernel

private def box36647_14_gram549_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run32.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a061))).map Grid.toRows)
private def box36647_14_gram549_run40 : Option (Grid 11) := box36647_14_gram549_run40Rows.map Grid.ofRows
private theorem box36647_14_gram549_run40_eq : (box36647_14_gram549_run32.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a061)) = box36647_14_gram549_run40 := by decide +kernel

private def box36647_14_gram549_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run40.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a6865463545342))).map Grid.toRows)
private def box36647_14_gram549_run48 : Option (Grid 11) := box36647_14_gram549_run48Rows.map Grid.ofRows
private theorem box36647_14_gram549_run48_eq : (box36647_14_gram549_run40.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a6865463545342)) = box36647_14_gram549_run48 := by decide +kernel

private def box36647_14_gram549_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run48.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1))).map Grid.toRows)
private def box36647_14_gram549_run56 : Option (Grid 11) := box36647_14_gram549_run56Rows.map Grid.ofRows
private theorem box36647_14_gram549_run56_eq : (box36647_14_gram549_run48.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1)) = box36647_14_gram549_run56 := by decide +kernel

private def box36647_14_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run56.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5))).map Grid.toRows)
private def box36647_14_gram549_run64 : Option (Grid 11) := box36647_14_gram549_run64Rows.map Grid.ofRows
private theorem box36647_14_gram549_run64_eq : (box36647_14_gram549_run56.bind (run row36647Orientation.signs 8 0x4082408180414031316082308120321043a840a882a686a5)) = box36647_14_gram549_run64 := by decide +kernel

private def box36647_14_gram549_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram549_run64.bind (run row36647Orientation.signs 4 0x4082408180414031))).map Grid.toRows)
private def box36647_14_gram549_run72 : Option (Grid 11) := box36647_14_gram549_run72Rows.map Grid.ofRows
private theorem box36647_14_gram549_run72_eq : (box36647_14_gram549_run64.bind (run row36647Orientation.signs 4 0x4082408180414031)) = box36647_14_gram549_run72 := by decide +kernel

private theorem box36647_14_gram549_run : box36647_14_gram548_left.bind (run row36647Orientation.signs 76 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a4654265619495648654635491548154715442515041) = box36647_14_gram549_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a4654265619495648654635491548154715442515041 box36647_14_gram549_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a46542656194 box36647_14_gram549_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654 box36647_14_gram549_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a686542154 box36647_14_gram549_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054 box36647_14_gram549_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a061 box36647_14_gram549_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a6865463545342 box36647_14_gram549_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1 box36647_14_gram549_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x4082408180414031316082308120321043a840a882a686a5 box36647_14_gram549_run64_eq (box36647_14_gram549_run72_eq)))))))))

def box36647_14_gram549 : Tree 11 := .close 76 0x4082408180414031316082308120321043a840a882a686a5635481548054a0838542534263a132a1a36131608230321085a686546354534263a132a1316085a6638486544382a06132703120821082a985a6985486548054605270614051502185a681a6865421546052506185a6a16521658065a9648654925461545062605285a6a4654265619495648654635491548154715442515041
private theorem box36647_14_gram549_checked : box36647_14_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram548_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram549_run (by decide +kernel)

private def box36647_14_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram548_right.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a9614051502192549154615421546152426521656194a964956491548154))).map Grid.toRows)
private def box36647_14_gram550_run0 : Option (Grid 11) := box36647_14_gram550_run0Rows.map Grid.ofRows
private theorem box36647_14_gram550_run0_eq : (box36647_14_gram548_right.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a9614051502192549154615421546152426521656194a964956491548154)) = box36647_14_gram550_run0 := by decide +kernel

private def box36647_14_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram550_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a961405150219254915461542154))).map Grid.toRows)
private def box36647_14_gram550_run8 : Option (Grid 11) := box36647_14_gram550_run8Rows.map Grid.ofRows
private theorem box36647_14_gram550_run8_eq : (box36647_14_gram550_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a961405150219254915461542154)) = box36647_14_gram550_run8 := by decide +kernel

private def box36647_14_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram550_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a1659854))).map Grid.toRows)
private def box36647_14_gram550_run16 : Option (Grid 11) := box36647_14_gram550_run16Rows.map Grid.ofRows
private theorem box36647_14_gram550_run16_eq : (box36647_14_gram550_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a1659854)) = box36647_14_gram550_run16 := by decide +kernel

private def box36647_14_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram550_run16.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a998548054))).map Grid.toRows)
private def box36647_14_gram550_run24 : Option (Grid 11) := box36647_14_gram550_run24Rows.map Grid.ofRows
private theorem box36647_14_gram550_run24_eq : (box36647_14_gram550_run16.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a06180418120821082a981a998548054)) = box36647_14_gram550_run24 := by decide +kernel

private def box36647_14_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram550_run24.bind (run row36647Orientation.signs 5 0x8140812040a8a0844081))).map Grid.toRows)
private def box36647_14_gram550_run32 : Option (Grid 11) := box36647_14_gram550_run32Rows.map Grid.ofRows
private theorem box36647_14_gram550_run32_eq : (box36647_14_gram550_run24.bind (run row36647Orientation.signs 5 0x8140812040a8a0844081)) = box36647_14_gram550_run32 := by decide +kernel

private theorem box36647_14_gram550_run : box36647_14_gram548_right.bind (run row36647Orientation.signs 37 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a9614051502192549154615421546152426521656194a964956491548154) = box36647_14_gram550_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a9614051502192549154615421546152426521656194a964956491548154 box36647_14_gram550_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a961405150219254915461542154 box36647_14_gram550_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a1659854 box36647_14_gram550_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x8140812040a8a0844081a06180418120821082a981a998548054 box36647_14_gram550_run24_eq (box36647_14_gram550_run32_eq))))

def box36647_14_gram550 : Tree 11 := .close 37 0x8140812040a8a0844081a06180418120821082a981a9985480546052a9615061804185a981a6a16598546152a9614051502192549154615421546152426521656194a964956491548154
private theorem box36647_14_gram550_checked : box36647_14_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram548_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram550_run (by decide +kernel)

def box36647_14_gram548 : Tree 11 := .split 10 0x85a68654a062605285a686a443a821a6a465a265 4 5 (21905282244463) box36647_14_gram549 box36647_14_gram550
private theorem box36647_14_gram548_checked : box36647_14_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram547_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram548_run box36647_14_gram548_left_eq box36647_14_gram548_right_eq box36647_14_gram549_checked box36647_14_gram550_checked

private def box36647_14_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram547_right.bind (run row36647Orientation.signs 8 0xa964405185a621a5a265956450626052))).map Grid.toRows)
private def box36647_14_gram551_run0 : Option (Grid 11) := box36647_14_gram551_run0Rows.map Grid.ofRows
private theorem box36647_14_gram551_run0_eq : (box36647_14_gram547_right.bind (run row36647Orientation.signs 8 0xa964405185a621a5a265956450626052)) = box36647_14_gram551_run0 := by decide +kernel

private theorem box36647_14_gram551_run : box36647_14_gram547_right.bind (run row36647Orientation.signs 8 0xa964405185a621a5a265956450626052) = box36647_14_gram551_run0 :=
  box36647_14_gram551_run0_eq

private def box36647_14_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram551_run0 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram551_left : Option (Grid 11) := box36647_14_gram551_leftRows.map Grid.ofRows
private theorem box36647_14_gram551_left_eq : splitChild? row36647Orientation.signs box36647_14_gram551_run0 0 0 4 5 (21905282244463) false = box36647_14_gram551_left := by decide +kernel

private def box36647_14_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram551_run0 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram551_right : Option (Grid 11) := box36647_14_gram551_rightRows.map Grid.ofRows
private theorem box36647_14_gram551_right_eq : splitChild? row36647Orientation.signs box36647_14_gram551_run0 0 0 4 5 (21905282244463) true = box36647_14_gram551_right := by decide +kernel

private def box36647_14_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram551_left.bind (run row36647Orientation.signs 8 0x82a9985450626052905185a950626052a961619498549254915450614251216561949564915481546154))).map Grid.toRows)
private def box36647_14_gram552_run0 : Option (Grid 11) := box36647_14_gram552_run0Rows.map Grid.ofRows
private theorem box36647_14_gram552_run0_eq : (box36647_14_gram551_left.bind (run row36647Orientation.signs 8 0x82a9985450626052905185a950626052a961619498549254915450614251216561949564915481546154)) = box36647_14_gram552_run0 := by decide +kernel

private def box36647_14_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram552_run0.bind (run row36647Orientation.signs 8 0x82a9985450626052905185a950626052a9616194985492549154))).map Grid.toRows)
private def box36647_14_gram552_run8 : Option (Grid 11) := box36647_14_gram552_run8Rows.map Grid.ofRows
private theorem box36647_14_gram552_run8_eq : (box36647_14_gram552_run0.bind (run row36647Orientation.signs 8 0x82a9985450626052905185a950626052a9616194985492549154)) = box36647_14_gram552_run8 := by decide +kernel

private def box36647_14_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram552_run8.bind (run row36647Orientation.signs 5 0x82a99854506260529051))).map Grid.toRows)
private def box36647_14_gram552_run16 : Option (Grid 11) := box36647_14_gram552_run16Rows.map Grid.ofRows
private theorem box36647_14_gram552_run16_eq : (box36647_14_gram552_run8.bind (run row36647Orientation.signs 5 0x82a99854506260529051)) = box36647_14_gram552_run16 := by decide +kernel

private theorem box36647_14_gram552_run : box36647_14_gram551_left.bind (run row36647Orientation.signs 21 0x82a9985450626052905185a950626052a961619498549254915450614251216561949564915481546154) = box36647_14_gram552_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x82a9985450626052905185a950626052a961619498549254915450614251216561949564915481546154 box36647_14_gram552_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x82a9985450626052905185a950626052a9616194985492549154 box36647_14_gram552_run8_eq (box36647_14_gram552_run16_eq))

private def box36647_14_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram552_run16 0 0 4 6 (-182173251884853) false).map Grid.toRows)
private def box36647_14_gram552_left : Option (Grid 11) := box36647_14_gram552_leftRows.map Grid.ofRows
private theorem box36647_14_gram552_left_eq : splitChild? row36647Orientation.signs box36647_14_gram552_run16 0 0 4 6 (-182173251884853) false = box36647_14_gram552_left := by decide +kernel

private def box36647_14_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram552_run16 0 0 4 6 (-182173251884853) true).map Grid.toRows)
private def box36647_14_gram552_right : Option (Grid 11) := box36647_14_gram552_rightRows.map Grid.ofRows
private theorem box36647_14_gram552_right_eq : splitChild? row36647Orientation.signs box36647_14_gram552_run16 0 0 4 6 (-182173251884853) true = box36647_14_gram552_right := by decide +kernel

private def box36647_14_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram552_left.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408150618120821085a981958095a4654265216595646154))).map Grid.toRows)
private def box36647_14_gram553_run0 : Option (Grid 11) := box36647_14_gram553_run0Rows.map Grid.ofRows
private theorem box36647_14_gram553_run0_eq : (box36647_14_gram552_left.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408150618120821085a981958095a4654265216595646154)) = box36647_14_gram553_run0 := by decide +kernel

private def box36647_14_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram553_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054605250424081506181208210))).map Grid.toRows)
private def box36647_14_gram553_run8 : Option (Grid 11) := box36647_14_gram553_run8Rows.map Grid.ofRows
private theorem box36647_14_gram553_run8_eq : (box36647_14_gram553_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054605250424081506181208210)) = box36647_14_gram553_run8 := by decide +kernel

private def box36647_14_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram553_run8.bind (run row36647Orientation.signs 3 0x40a8a065a084))).map Grid.toRows)
private def box36647_14_gram553_run16 : Option (Grid 11) := box36647_14_gram553_run16Rows.map Grid.ofRows
private theorem box36647_14_gram553_run16_eq : (box36647_14_gram553_run8.bind (run row36647Orientation.signs 3 0x40a8a065a084)) = box36647_14_gram553_run16 := by decide +kernel

private theorem box36647_14_gram553_run : box36647_14_gram552_left.bind (run row36647Orientation.signs 19 0x40a8a065a0845084805460525042408150618120821085a981958095a4654265216595646154) = box36647_14_gram553_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a8a065a0845084805460525042408150618120821085a981958095a4654265216595646154 box36647_14_gram553_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a065a08450848054605250424081506181208210 box36647_14_gram553_run8_eq (box36647_14_gram553_run16_eq))

def box36647_14_gram553 : Tree 11 := .close 19 0x40a8a065a0845084805460525042408150618120821085a981958095a4654265216595646154
private theorem box36647_14_gram553_checked : box36647_14_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram552_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram553_run (by decide +kernel)

private def box36647_14_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram552_right.bind (run row36647Orientation.signs 8 0x10545042408140515021812082a95098809598549254815421548542a9619051821085a98195809542652165619495646154))).map Grid.toRows)
private def box36647_14_gram554_run0 : Option (Grid 11) := box36647_14_gram554_run0Rows.map Grid.ofRows
private theorem box36647_14_gram554_run0_eq : (box36647_14_gram552_right.bind (run row36647Orientation.signs 8 0x10545042408140515021812082a95098809598549254815421548542a9619051821085a98195809542652165619495646154)) = box36647_14_gram554_run0 := by decide +kernel

private def box36647_14_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram554_run0.bind (run row36647Orientation.signs 8 0x10545042408140515021812082a95098809598549254815421548542a96190518210))).map Grid.toRows)
private def box36647_14_gram554_run8 : Option (Grid 11) := box36647_14_gram554_run8Rows.map Grid.ofRows
private theorem box36647_14_gram554_run8_eq : (box36647_14_gram554_run0.bind (run row36647Orientation.signs 8 0x10545042408140515021812082a95098809598549254815421548542a96190518210)) = box36647_14_gram554_run8 := by decide +kernel

private def box36647_14_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram554_run8.bind (run row36647Orientation.signs 8 0x10545042408140515021812082a950988095))).map Grid.toRows)
private def box36647_14_gram554_run16 : Option (Grid 11) := box36647_14_gram554_run16Rows.map Grid.ofRows
private theorem box36647_14_gram554_run16_eq : (box36647_14_gram554_run8.bind (run row36647Orientation.signs 8 0x10545042408140515021812082a950988095)) = box36647_14_gram554_run16 := by decide +kernel

private def box36647_14_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram554_run16.bind (run row36647Orientation.signs 1 0x1054))).map Grid.toRows)
private def box36647_14_gram554_run24 : Option (Grid 11) := box36647_14_gram554_run24Rows.map Grid.ofRows
private theorem box36647_14_gram554_run24_eq : (box36647_14_gram554_run16.bind (run row36647Orientation.signs 1 0x1054)) = box36647_14_gram554_run24 := by decide +kernel

private theorem box36647_14_gram554_run : box36647_14_gram552_right.bind (run row36647Orientation.signs 25 0x10545042408140515021812082a95098809598549254815421548542a9619051821085a98195809542652165619495646154) = box36647_14_gram554_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x10545042408140515021812082a95098809598549254815421548542a9619051821085a98195809542652165619495646154 box36647_14_gram554_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x10545042408140515021812082a95098809598549254815421548542a96190518210 box36647_14_gram554_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x10545042408140515021812082a950988095 box36647_14_gram554_run16_eq (box36647_14_gram554_run24_eq)))

def box36647_14_gram554 : Tree 11 := .close 25 0x10545042408140515021812082a95098809598549254815421548542a9619051821085a98195809542652165619495646154
private theorem box36647_14_gram554_checked : box36647_14_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram552_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram554_run (by decide +kernel)

def box36647_14_gram552 : Tree 11 := .split 21 0x82a9985450626052905185a950626052a961619498549254915450614251216561949564915481546154 4 6 (-182173251884853) box36647_14_gram553 box36647_14_gram554
private theorem box36647_14_gram552_checked : box36647_14_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram551_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram552_run box36647_14_gram552_left_eq box36647_14_gram552_right_eq box36647_14_gram553_checked box36647_14_gram554_checked

private def box36647_14_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram551_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a46521656194956492549154815461544251))).map Grid.toRows)
private def box36647_14_gram555_run0 : Option (Grid 11) := box36647_14_gram555_run0Rows.map Grid.ofRows
private theorem box36647_14_gram555_run0_eq : (box36647_14_gram551_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a46521656194956492549154815461544251)) = box36647_14_gram555_run0 := by decide +kernel

private def box36647_14_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram555_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a465))).map Grid.toRows)
private def box36647_14_gram555_run8 : Option (Grid 11) := box36647_14_gram555_run8Rows.map Grid.ofRows
private theorem box36647_14_gram555_run8_eq : (box36647_14_gram555_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a465)) = box36647_14_gram555_run8 := by decide +kernel

private def box36647_14_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram555_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254))).map Grid.toRows)
private def box36647_14_gram555_run16 : Option (Grid 11) := box36647_14_gram555_run16Rows.map Grid.ofRows
private theorem box36647_14_gram555_run16_eq : (box36647_14_gram555_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254)) = box36647_14_gram555_run16 := by decide +kernel

private def box36647_14_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram555_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a961))).map Grid.toRows)
private def box36647_14_gram555_run24 : Option (Grid 11) := box36647_14_gram555_run24Rows.map Grid.ofRows
private theorem box36647_14_gram555_run24_eq : (box36647_14_gram555_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a961)) = box36647_14_gram555_run24 := by decide +kernel

private def box36647_14_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram555_run24.bind (run row36647Orientation.signs 8 0x40a8a065a084508460525042408140518041502181208210))).map Grid.toRows)
private def box36647_14_gram555_run32 : Option (Grid 11) := box36647_14_gram555_run32Rows.map Grid.ofRows
private theorem box36647_14_gram555_run32_eq : (box36647_14_gram555_run24.bind (run row36647Orientation.signs 8 0x40a8a065a084508460525042408140518041502181208210)) = box36647_14_gram555_run32 := by decide +kernel

private def box36647_14_gram555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram555_run32.bind (run row36647Orientation.signs 4 0x40a8a065a0845084))).map Grid.toRows)
private def box36647_14_gram555_run40 : Option (Grid 11) := box36647_14_gram555_run40Rows.map Grid.ofRows
private theorem box36647_14_gram555_run40_eq : (box36647_14_gram555_run32.bind (run row36647Orientation.signs 4 0x40a8a065a0845084)) = box36647_14_gram555_run40 := by decide +kernel

private theorem box36647_14_gram555_run : box36647_14_gram551_right.bind (run row36647Orientation.signs 44 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a46521656194956492549154815461544251) = box36647_14_gram555_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a46521656194956492549154815461544251 box36647_14_gram555_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a465 box36647_14_gram555_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254 box36647_14_gram555_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a961 box36647_14_gram555_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a065a084508460525042408140518041502181208210 box36647_14_gram555_run32_eq (box36647_14_gram555_run40_eq)))))

def box36647_14_gram555 : Tree 11 := .close 44 0x40a8a065a08450846052504240814051804150218120821085a982a942969854925421548054a9614051804185a981a94296619498549254915450626052a961506142514296a46521656194956492549154815461544251
private theorem box36647_14_gram555_checked : box36647_14_gram555.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram551_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram555_run (by decide +kernel)

def box36647_14_gram551 : Tree 11 := .split 8 0xa964405185a621a5a265956450626052 4 5 (21905282244463) box36647_14_gram552 box36647_14_gram555
private theorem box36647_14_gram551_checked : box36647_14_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram547_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram551_run box36647_14_gram551_left_eq box36647_14_gram551_right_eq box36647_14_gram552_checked box36647_14_gram555_checked

def box36647_14_gram547 : Tree 11 := .split 4 0x6194915442a69564 5 6 (163498258252306) box36647_14_gram548 box36647_14_gram551
private theorem box36647_14_gram547_checked : box36647_14_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram535_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram547_run box36647_14_gram547_left_eq box36647_14_gram547_right_eq box36647_14_gram548_checked box36647_14_gram551_checked

def box36647_14_gram535 : Tree 11 := .split 0 0x0 4 6 (-188337404563329) box36647_14_gram536 box36647_14_gram547
theorem box36647_14_gram535_checked : box36647_14_gram535.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram519_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram535_run box36647_14_gram535_left_eq box36647_14_gram535_right_eq box36647_14_gram536_checked box36647_14_gram547_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
