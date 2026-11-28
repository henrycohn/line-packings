module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram687_run : box17503_7_gram659_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram659_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram659_right

private def box17503_7_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram659_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram687_left : Option (Grid 11) := box17503_7_gram687_leftRows.map Grid.ofRows
private theorem box17503_7_gram687_left_eq : splitChild? row17503Orientation.signs box17503_7_gram659_right 0 0 1 8 (173097215861337) false = box17503_7_gram687_left := by decide +kernel

private def box17503_7_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram659_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram687_right : Option (Grid 11) := box17503_7_gram687_rightRows.map Grid.ofRows
private theorem box17503_7_gram687_right_eq : splitChild? row17503Orientation.signs box17503_7_gram659_right 0 0 1 8 (173097215861337) true = box17503_7_gram687_right := by decide +kernel

private def box17503_7_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram687_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram688_run0 : Option (Grid 11) := box17503_7_gram688_run0Rows.map Grid.ofRows
private theorem box17503_7_gram688_run0_eq : (box17503_7_gram687_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram688_run0 := by decide +kernel

private theorem box17503_7_gram688_run : box17503_7_gram687_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram688_run0 :=
  box17503_7_gram688_run0_eq

private def box17503_7_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram688_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram688_left : Option (Grid 11) := box17503_7_gram688_leftRows.map Grid.ofRows
private theorem box17503_7_gram688_left_eq : splitChild? row17503Orientation.signs box17503_7_gram688_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram688_left := by decide +kernel

private def box17503_7_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram688_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram688_right : Option (Grid 11) := box17503_7_gram688_rightRows.map Grid.ofRows
private theorem box17503_7_gram688_right_eq : splitChild? row17503Orientation.signs box17503_7_gram688_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram688_right := by decide +kernel

private def box17503_7_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram688_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_7_gram689_run0 : Option (Grid 11) := box17503_7_gram689_run0Rows.map Grid.ofRows
private theorem box17503_7_gram689_run0_eq : (box17503_7_gram688_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_7_gram689_run0 := by decide +kernel

private theorem box17503_7_gram689_run : box17503_7_gram688_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_7_gram689_run0 :=
  box17503_7_gram689_run0_eq

private def box17503_7_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram689_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram689_left : Option (Grid 11) := box17503_7_gram689_leftRows.map Grid.ofRows
private theorem box17503_7_gram689_left_eq : splitChild? row17503Orientation.signs box17503_7_gram689_run0 0 0 1 10 (108957103927980) false = box17503_7_gram689_left := by decide +kernel

private def box17503_7_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram689_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram689_right : Option (Grid 11) := box17503_7_gram689_rightRows.map Grid.ofRows
private theorem box17503_7_gram689_right_eq : splitChild? row17503Orientation.signs box17503_7_gram689_run0 0 0 1 10 (108957103927980) true = box17503_7_gram689_right := by decide +kernel

private def box17503_7_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram689_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_7_gram690_run0 : Option (Grid 11) := box17503_7_gram690_run0Rows.map Grid.ofRows
private theorem box17503_7_gram690_run0_eq : (box17503_7_gram689_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_7_gram690_run0 := by decide +kernel

private theorem box17503_7_gram690_run : box17503_7_gram689_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_7_gram690_run0 :=
  box17503_7_gram690_run0_eq

private def box17503_7_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram690_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram690_left : Option (Grid 11) := box17503_7_gram690_leftRows.map Grid.ofRows
private theorem box17503_7_gram690_left_eq : splitChild? row17503Orientation.signs box17503_7_gram690_run0 0 0 1 8 (160817496562848) false = box17503_7_gram690_left := by decide +kernel

private def box17503_7_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram690_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram690_right : Option (Grid 11) := box17503_7_gram690_rightRows.map Grid.ofRows
private theorem box17503_7_gram690_right_eq : splitChild? row17503Orientation.signs box17503_7_gram690_run0 0 0 1 8 (160817496562848) true = box17503_7_gram690_right := by decide +kernel

private def box17503_7_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram690_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8918487a387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram691_run0 : Option (Grid 11) := box17503_7_gram691_run0Rows.map Grid.ofRows
private theorem box17503_7_gram691_run0_eq : (box17503_7_gram690_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8918487a387a184a1a3819381a0818031)) = box17503_7_gram691_run0 := by decide +kernel

private def box17503_7_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram691_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8))).map Grid.toRows)
private def box17503_7_gram691_run8 : Option (Grid 11) := box17503_7_gram691_run8Rows.map Grid.ofRows
private theorem box17503_7_gram691_run8_eq : (box17503_7_gram691_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8)) = box17503_7_gram691_run8 := by decide +kernel

private def box17503_7_gram691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram691_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a981))).map Grid.toRows)
private def box17503_7_gram691_run16 : Option (Grid 11) := box17503_7_gram691_run16Rows.map Grid.ofRows
private theorem box17503_7_gram691_run16_eq : (box17503_7_gram691_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a981)) = box17503_7_gram691_run16 := by decide +kernel

private def box17503_7_gram691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram691_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram691_run24 : Option (Grid 11) := box17503_7_gram691_run24Rows.map Grid.ofRows
private theorem box17503_7_gram691_run24_eq : (box17503_7_gram691_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram691_run24 := by decide +kernel

private theorem box17503_7_gram691_run : box17503_7_gram690_left.bind (run row17503Orientation.signs 25 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8918487a387a184a1a3819381a0818031) = box17503_7_gram691_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8918487a387a184a1a3819381a0818031 box17503_7_gram691_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8 box17503_7_gram691_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a25121a0927697a1a981 box17503_7_gram691_run16_eq (box17503_7_gram691_run24_eq)))

def box17503_7_gram691 : Tree 11 := .close 25 0x809490a2905292a1a25121a0927697a1a9814081a25172519031215075a851a850a8918487a387a184a1a3819381a0818031
private theorem box17503_7_gram691_checked : box17503_7_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram690_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram691_run (by decide +kernel)

private def box17503_7_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram690_right.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a94153a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram692_run0 : Option (Grid 11) := box17503_7_gram692_run0Rows.map Grid.ofRows
private theorem box17503_7_gram692_run0_eq : (box17503_7_gram690_right.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a94153a891a851a850a884a1a381a0818031)) = box17503_7_gram692_run0 := by decide +kernel

private def box17503_7_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram692_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a941))).map Grid.toRows)
private def box17503_7_gram692_run8 : Option (Grid 11) := box17503_7_gram692_run8Rows.map Grid.ofRows
private theorem box17503_7_gram692_run8_eq : (box17503_7_gram692_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a941)) = box17503_7_gram692_run8 := by decide +kernel

private def box17503_7_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram692_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a2512150))).map Grid.toRows)
private def box17503_7_gram692_run16 : Option (Grid 11) := box17503_7_gram692_run16Rows.map Grid.ofRows
private theorem box17503_7_gram692_run16_eq : (box17503_7_gram692_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a2512150)) = box17503_7_gram692_run16 := by decide +kernel

private def box17503_7_gram692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram692_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285))).map Grid.toRows)
private def box17503_7_gram692_run24 : Option (Grid 11) := box17503_7_gram692_run24Rows.map Grid.ofRows
private theorem box17503_7_gram692_run24_eq : (box17503_7_gram692_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a285)) = box17503_7_gram692_run24 := by decide +kernel

private def box17503_7_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram692_run24.bind (run row17503Orientation.signs 4 0x9352953292a1a251))).map Grid.toRows)
private def box17503_7_gram692_run32 : Option (Grid 11) := box17503_7_gram692_run32Rows.map Grid.ofRows
private theorem box17503_7_gram692_run32_eq : (box17503_7_gram692_run24.bind (run row17503Orientation.signs 4 0x9352953292a1a251)) = box17503_7_gram692_run32 := by decide +kernel

private theorem box17503_7_gram692_run : box17503_7_gram690_right.bind (run row17503Orientation.signs 36 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a94153a891a851a850a884a1a381a0818031) = box17503_7_gram692_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a94153a891a851a850a884a1a381a0818031 box17503_7_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a941 box17503_7_gram692_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a2512150 box17503_7_gram692_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9352953292a1a251532121a05120a210321021a99276a285 box17503_7_gram692_run24_eq (box17503_7_gram692_run32_eq))))

def box17503_7_gram692 : Tree 11 := .close 36 0x9352953292a1a251532121a05120a210321021a99276a285725182a021a0954375a154a1a251215051a85198954397a154a193814381a94153a891a851a850a884a1a381a0818031
private theorem box17503_7_gram692_checked : box17503_7_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram690_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram692_run (by decide +kernel)

def box17503_7_gram690 : Tree 11 := .split 2 0xa031a381 1 8 (160817496562848) box17503_7_gram691 box17503_7_gram692
private theorem box17503_7_gram690_checked : box17503_7_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram689_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram690_run box17503_7_gram690_left_eq box17503_7_gram690_right_eq box17503_7_gram691_checked box17503_7_gram692_checked

private def box17503_7_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram689_right.bind (run row17503Orientation.signs 5 0x75a891a891a451a4a941))).map Grid.toRows)
private def box17503_7_gram693_run0 : Option (Grid 11) := box17503_7_gram693_run0Rows.map Grid.ofRows
private theorem box17503_7_gram693_run0_eq : (box17503_7_gram689_right.bind (run row17503Orientation.signs 5 0x75a891a891a451a4a941)) = box17503_7_gram693_run0 := by decide +kernel

private theorem box17503_7_gram693_run : box17503_7_gram689_right.bind (run row17503Orientation.signs 5 0x75a891a891a451a4a941) = box17503_7_gram693_run0 :=
  box17503_7_gram693_run0_eq

private def box17503_7_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram693_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram693_left : Option (Grid 11) := box17503_7_gram693_leftRows.map Grid.ofRows
private theorem box17503_7_gram693_left_eq : splitChild? row17503Orientation.signs box17503_7_gram693_run0 0 0 1 8 (160817496562848) false = box17503_7_gram693_left := by decide +kernel

private def box17503_7_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram693_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram693_right : Option (Grid 11) := box17503_7_gram693_rightRows.map Grid.ofRows
private theorem box17503_7_gram693_right_eq : splitChild? row17503Orientation.signs box17503_7_gram693_run0 0 0 1 8 (160817496562848) true = box17503_7_gram693_right := by decide +kernel

private def box17503_7_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram693_left.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a850a8a083908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram694_run0 : Option (Grid 11) := box17503_7_gram694_run0Rows.map Grid.ofRows
private theorem box17503_7_gram694_run0_eq : (box17503_7_gram693_left.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a850a8a083908384a1a3819381a0818031)) = box17503_7_gram694_run0 := by decide +kernel

private def box17503_7_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram694_run0.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a8))).map Grid.toRows)
private def box17503_7_gram694_run8 : Option (Grid 11) := box17503_7_gram694_run8Rows.map Grid.ofRows
private theorem box17503_7_gram694_run8_eq : (box17503_7_gram694_run0.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a8)) = box17503_7_gram694_run8 := by decide +kernel

private def box17503_7_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram694_run8.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a1))).map Grid.toRows)
private def box17503_7_gram694_run16 : Option (Grid 11) := box17503_7_gram694_run16Rows.map Grid.ofRows
private theorem box17503_7_gram694_run16_eq : (box17503_7_gram694_run8.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a1)) = box17503_7_gram694_run16 := by decide +kernel

private def box17503_7_gram694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram694_run16.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a285))).map Grid.toRows)
private def box17503_7_gram694_run24 : Option (Grid 11) := box17503_7_gram694_run24Rows.map Grid.ofRows
private theorem box17503_7_gram694_run24_eq : (box17503_7_gram694_run16.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a285)) = box17503_7_gram694_run24 := by decide +kernel

private def box17503_7_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram694_run24.bind (run row17503Orientation.signs 5 0xa940a92040989276a285))).map Grid.toRows)
private def box17503_7_gram694_run32 : Option (Grid 11) := box17503_7_gram694_run32Rows.map Grid.ofRows
private theorem box17503_7_gram694_run32_eq : (box17503_7_gram694_run24.bind (run row17503Orientation.signs 5 0xa940a92040989276a285)) = box17503_7_gram694_run32 := by decide +kernel

private theorem box17503_7_gram694_run : box17503_7_gram693_left.bind (run row17503Orientation.signs 37 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a850a8a083908384a1a3819381a0818031) = box17503_7_gram694_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a850a8a083908384a1a3819381a0818031 box17503_7_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a8 box17503_7_gram694_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a1 box17503_7_gram694_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a92040989276a28590a2905292a1725182a021a09276a285 box17503_7_gram694_run24_eq (box17503_7_gram694_run32_eq))))

def box17503_7_gram694 : Tree 11 := .close 37 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a19081725182a021a0a943954375a154a190a140a14381a081a251215051a850a8a083908384a1a3819381a0818031
private theorem box17503_7_gram694_checked : box17503_7_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram693_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram694_run (by decide +kernel)

private def box17503_7_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram693_right.bind (run row17503Orientation.signs 8 0x51987451403195a8954354a14381a941903153a891a851a884a1a381938184318031))).map Grid.toRows)
private def box17503_7_gram695_run0 : Option (Grid 11) := box17503_7_gram695_run0Rows.map Grid.ofRows
private theorem box17503_7_gram695_run0_eq : (box17503_7_gram693_right.bind (run row17503Orientation.signs 8 0x51987451403195a8954354a14381a941903153a891a851a884a1a381938184318031)) = box17503_7_gram695_run0 := by decide +kernel

private def box17503_7_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram695_run0.bind (run row17503Orientation.signs 8 0x51987451403195a8954354a14381a9419031))).map Grid.toRows)
private def box17503_7_gram695_run8 : Option (Grid 11) := box17503_7_gram695_run8Rows.map Grid.ofRows
private theorem box17503_7_gram695_run8_eq : (box17503_7_gram695_run0.bind (run row17503Orientation.signs 8 0x51987451403195a8954354a14381a9419031)) = box17503_7_gram695_run8 := by decide +kernel

private def box17503_7_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram695_run8.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_7_gram695_run16 : Option (Grid 11) := box17503_7_gram695_run16Rows.map Grid.ofRows
private theorem box17503_7_gram695_run16_eq : (box17503_7_gram695_run8.bind (run row17503Orientation.signs 1 0x5198)) = box17503_7_gram695_run16 := by decide +kernel

private theorem box17503_7_gram695_run : box17503_7_gram693_right.bind (run row17503Orientation.signs 17 0x51987451403195a8954354a14381a941903153a891a851a884a1a381938184318031) = box17503_7_gram695_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51987451403195a8954354a14381a941903153a891a851a884a1a381938184318031 box17503_7_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51987451403195a8954354a14381a9419031 box17503_7_gram695_run8_eq (box17503_7_gram695_run16_eq))

private def box17503_7_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram695_run16 0 0 1 10 (115292786108718) false).map Grid.toRows)
private def box17503_7_gram695_left : Option (Grid 11) := box17503_7_gram695_leftRows.map Grid.ofRows
private theorem box17503_7_gram695_left_eq : splitChild? row17503Orientation.signs box17503_7_gram695_run16 0 0 1 10 (115292786108718) false = box17503_7_gram695_left := by decide +kernel

private def box17503_7_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram695_run16 0 0 1 10 (115292786108718) true).map Grid.toRows)
private def box17503_7_gram695_right : Option (Grid 11) := box17503_7_gram695_rightRows.map Grid.ofRows
private theorem box17503_7_gram695_right_eq : splitChild? row17503Orientation.signs box17503_7_gram695_run16 0 0 1 10 (115292786108718) true = box17503_7_gram695_right := by decide +kernel

private def box17503_7_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram695_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a075a1a081a251a03151a897a1a381a941))).map Grid.toRows)
private def box17503_7_gram696_run0 : Option (Grid 11) := box17503_7_gram696_run0Rows.map Grid.ofRows
private theorem box17503_7_gram696_run0_eq : (box17503_7_gram695_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a075a1a081a251a03151a897a1a381a941)) = box17503_7_gram696_run0 := by decide +kernel

private def box17503_7_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram696_run0.bind (run row17503Orientation.signs 7 0x312032a921a99276a251725121a0))).map Grid.toRows)
private def box17503_7_gram696_run8 : Option (Grid 11) := box17503_7_gram696_run8Rows.map Grid.ofRows
private theorem box17503_7_gram696_run8_eq : (box17503_7_gram696_run0.bind (run row17503Orientation.signs 7 0x312032a921a99276a251725121a0)) = box17503_7_gram696_run8 := by decide +kernel

private theorem box17503_7_gram696_run : box17503_7_gram695_left.bind (run row17503Orientation.signs 15 0x312032a921a99276a251725121a075a1a081a251a03151a897a1a381a941) = box17503_7_gram696_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a99276a251725121a075a1a081a251a03151a897a1a381a941 box17503_7_gram696_run0_eq (box17503_7_gram696_run8_eq)

def box17503_7_gram696 : Tree 11 := .close 15 0x312032a921a99276a251725121a075a1a081a251a03151a897a1a381a941
private theorem box17503_7_gram696_checked : box17503_7_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram695_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram696_run (by decide +kernel)

private def box17503_7_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram695_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a4718387a175a184a174a154a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram697_run0 : Option (Grid 11) := box17503_7_gram697_run0Rows.map Grid.ofRows
private theorem box17503_7_gram697_run0_eq : (box17503_7_gram695_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a4718387a175a184a174a154a140a1a381a081)) = box17503_7_gram697_run0 := by decide +kernel

private def box17503_7_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram697_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a47183))).map Grid.toRows)
private def box17503_7_gram697_run8 : Option (Grid 11) := box17503_7_gram697_run8Rows.map Grid.ofRows
private theorem box17503_7_gram697_run8_eq : (box17503_7_gram697_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a47183)) = box17503_7_gram697_run8 := by decide +kernel

private def box17503_7_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram697_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251))).map Grid.toRows)
private def box17503_7_gram697_run16 : Option (Grid 11) := box17503_7_gram697_run16Rows.map Grid.ofRows
private theorem box17503_7_gram697_run16_eq : (box17503_7_gram697_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251)) = box17503_7_gram697_run16 := by decide +kernel

private def box17503_7_gram697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram697_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183))).map Grid.toRows)
private def box17503_7_gram697_run24 : Option (Grid 11) := box17503_7_gram697_run24Rows.map Grid.ofRows
private theorem box17503_7_gram697_run24_eq : (box17503_7_gram697_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183)) = box17503_7_gram697_run24 := by decide +kernel

private def box17503_7_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram697_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1))).map Grid.toRows)
private def box17503_7_gram697_run32 : Option (Grid 11) := box17503_7_gram697_run32Rows.map Grid.ofRows
private theorem box17503_7_gram697_run32_eq : (box17503_7_gram697_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1)) = box17503_7_gram697_run32 := by decide +kernel

private def box17503_7_gram697_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram697_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a251))).map Grid.toRows)
private def box17503_7_gram697_run40 : Option (Grid 11) := box17503_7_gram697_run40Rows.map Grid.ofRows
private theorem box17503_7_gram697_run40_eq : (box17503_7_gram697_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a992763295905297a192a1a251)) = box17503_7_gram697_run40 := by decide +kernel

private def box17503_7_gram697_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram697_run40.bind (run row17503Orientation.signs 5 0xa941a92191802130a210))).map Grid.toRows)
private def box17503_7_gram697_run48 : Option (Grid 11) := box17503_7_gram697_run48Rows.map Grid.ofRows
private theorem box17503_7_gram697_run48_eq : (box17503_7_gram697_run40.bind (run row17503Orientation.signs 5 0xa941a92191802130a210)) = box17503_7_gram697_run48 := by decide +kernel

private theorem box17503_7_gram697_run : box17503_7_gram695_right.bind (run row17503Orientation.signs 53 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a4718387a175a184a174a154a140a1a381a081) = box17503_7_gram697_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a4718387a175a184a174a154a140a1a381a081 box17503_7_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a47183 box17503_7_gram697_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251 box17503_7_gram697_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183 box17503_7_gram697_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1 box17503_7_gram697_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a92191802130a210321021a992763295905297a192a1a251 box17503_7_gram697_run40_eq (box17503_7_gram697_run48_eq))))))

def box17503_7_gram697 : Tree 11 := .close 53 0xa941a92191802130a210321021a992763295905297a192a1a25172512130321092763295718397a192a1a2517251215095a85198927687a57183504397a187a175a19381438190817251a94153a891a851a8519891a471a4718387a175a184a174a154a140a1a381a081
private theorem box17503_7_gram697_checked : box17503_7_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram695_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram697_run (by decide +kernel)

def box17503_7_gram695 : Tree 11 := .split 17 0x51987451403195a8954354a14381a941903153a891a851a884a1a381938184318031 1 10 (115292786108718) box17503_7_gram696 box17503_7_gram697
private theorem box17503_7_gram695_checked : box17503_7_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram693_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram695_run box17503_7_gram695_left_eq box17503_7_gram695_right_eq box17503_7_gram696_checked box17503_7_gram697_checked

def box17503_7_gram693 : Tree 11 := .split 5 0x75a891a891a451a4a941 1 8 (160817496562848) box17503_7_gram694 box17503_7_gram695
private theorem box17503_7_gram693_checked : box17503_7_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram689_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram693_run box17503_7_gram693_left_eq box17503_7_gram693_right_eq box17503_7_gram694_checked box17503_7_gram695_checked

def box17503_7_gram689 : Tree 11 := .split 1 0x91a8 1 10 (108957103927980) box17503_7_gram690 box17503_7_gram693
private theorem box17503_7_gram689_checked : box17503_7_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram688_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram689_run box17503_7_gram689_left_eq box17503_7_gram689_right_eq box17503_7_gram690_checked box17503_7_gram693_checked

private theorem box17503_7_gram698_run : box17503_7_gram688_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram688_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram688_right

private def box17503_7_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram688_right 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram698_left : Option (Grid 11) := box17503_7_gram698_leftRows.map Grid.ofRows
private theorem box17503_7_gram698_left_eq : splitChild? row17503Orientation.signs box17503_7_gram688_right 0 0 1 10 (108957103927980) false = box17503_7_gram698_left := by decide +kernel

private def box17503_7_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram688_right 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram698_right : Option (Grid 11) := box17503_7_gram698_rightRows.map Grid.ofRows
private theorem box17503_7_gram698_right_eq : splitChild? row17503Orientation.signs box17503_7_gram688_right 0 0 1 10 (108957103927980) true = box17503_7_gram698_right := by decide +kernel

private def box17503_7_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram698_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28575a182a0a081a251a03151a8a381))).map Grid.toRows)
private def box17503_7_gram699_run0 : Option (Grid 11) := box17503_7_gram699_run0Rows.map Grid.ofRows
private theorem box17503_7_gram699_run0_eq : (box17503_7_gram698_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28575a182a0a081a251a03151a8a381)) = box17503_7_gram699_run0 := by decide +kernel

private def box17503_7_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram699_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram699_run8 : Option (Grid 11) := box17503_7_gram699_run8Rows.map Grid.ofRows
private theorem box17503_7_gram699_run8_eq : (box17503_7_gram699_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_7_gram699_run8 := by decide +kernel

private theorem box17503_7_gram699_run : box17503_7_gram698_left.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0a28582a0a28575a182a0a081a251a03151a8a381) = box17503_7_gram699_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28575a182a0a081a251a03151a8a381 box17503_7_gram699_run0_eq (box17503_7_gram699_run8_eq)

private def box17503_7_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram699_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram699_left : Option (Grid 11) := box17503_7_gram699_leftRows.map Grid.ofRows
private theorem box17503_7_gram699_left_eq : splitChild? row17503Orientation.signs box17503_7_gram699_run8 0 0 1 8 (160817496562848) false = box17503_7_gram699_left := by decide +kernel

private def box17503_7_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram699_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram699_right : Option (Grid 11) := box17503_7_gram699_rightRows.map Grid.ofRows
private theorem box17503_7_gram699_right_eq : splitChild? row17503Orientation.signs box17503_7_gram699_run8 0 0 1 8 (160817496562848) true = box17503_7_gram699_right := by decide +kernel

private def box17503_7_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram699_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1a081))).map Grid.toRows)
private def box17503_7_gram700_run0 : Option (Grid 11) := box17503_7_gram700_run0Rows.map Grid.ofRows
private theorem box17503_7_gram700_run0_eq : (box17503_7_gram699_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1a081)) = box17503_7_gram700_run0 := by decide +kernel

private def box17503_7_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram700_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_7_gram700_run8 : Option (Grid 11) := box17503_7_gram700_run8Rows.map Grid.ofRows
private theorem box17503_7_gram700_run8_eq : (box17503_7_gram700_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_7_gram700_run8 := by decide +kernel

private theorem box17503_7_gram700_run : box17503_7_gram699_left.bind (run row17503Orientation.signs 9 0x927697a192a1a981725121a0918484a1a081) = box17503_7_gram700_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a981725121a0918484a1a081 box17503_7_gram700_run0_eq (box17503_7_gram700_run8_eq)

def box17503_7_gram700 : Tree 11 := .close 9 0x927697a192a1a981725121a0918484a1a081
private theorem box17503_7_gram700_checked : box17503_7_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram699_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram700_run (by decide +kernel)

private def box17503_7_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram699_right.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram701_run0 : Option (Grid 11) := box17503_7_gram701_run0Rows.map Grid.ofRows
private theorem box17503_7_gram701_run0_eq : (box17503_7_gram699_right.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_7_gram701_run0 := by decide +kernel

private def box17503_7_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram701_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a8))).map Grid.toRows)
private def box17503_7_gram701_run8 : Option (Grid 11) := box17503_7_gram701_run8Rows.map Grid.ofRows
private theorem box17503_7_gram701_run8_eq : (box17503_7_gram701_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a8)) = box17503_7_gram701_run8 := by decide +kernel

private def box17503_7_gram701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram701_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a985a285954354a1))).map Grid.toRows)
private def box17503_7_gram701_run16 : Option (Grid 11) := box17503_7_gram701_run16Rows.map Grid.ofRows
private theorem box17503_7_gram701_run16_eq : (box17503_7_gram701_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a985a285954354a1)) = box17503_7_gram701_run16 := by decide +kernel

private def box17503_7_gram701_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram701_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram701_run24 : Option (Grid 11) := box17503_7_gram701_run24Rows.map Grid.ofRows
private theorem box17503_7_gram701_run24_eq : (box17503_7_gram701_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram701_run24 := by decide +kernel

private theorem box17503_7_gram701_run : box17503_7_gram699_right.bind (run row17503Orientation.signs 25 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_7_gram701_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a850a890a4918484a140a1a381a0818031 box17503_7_gram701_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a8 box17503_7_gram701_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a19276a985a285954354a1 box17503_7_gram701_run16_eq (box17503_7_gram701_run24_eq)))

def box17503_7_gram701 : Tree 11 := .close 25 0x809490a2905292a19276a985a285954354a193814381725182a021a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_7_gram701_checked : box17503_7_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram699_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram701_run (by decide +kernel)

def box17503_7_gram699 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0a28582a0a28575a182a0a081a251a03151a8a381 1 8 (160817496562848) box17503_7_gram700 box17503_7_gram701
private theorem box17503_7_gram699_checked : box17503_7_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram698_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram699_run box17503_7_gram699_left_eq box17503_7_gram699_right_eq box17503_7_gram700_checked box17503_7_gram701_checked

private def box17503_7_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram698_right.bind (run row17503Orientation.signs 7 0x90319381a03191a891a451a4a381))).map Grid.toRows)
private def box17503_7_gram702_run0 : Option (Grid 11) := box17503_7_gram702_run0Rows.map Grid.ofRows
private theorem box17503_7_gram702_run0_eq : (box17503_7_gram698_right.bind (run row17503Orientation.signs 7 0x90319381a03191a891a451a4a381)) = box17503_7_gram702_run0 := by decide +kernel

private theorem box17503_7_gram702_run : box17503_7_gram698_right.bind (run row17503Orientation.signs 7 0x90319381a03191a891a451a4a381) = box17503_7_gram702_run0 :=
  box17503_7_gram702_run0_eq

private def box17503_7_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram702_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram702_left : Option (Grid 11) := box17503_7_gram702_leftRows.map Grid.ofRows
private theorem box17503_7_gram702_left_eq : splitChild? row17503Orientation.signs box17503_7_gram702_run0 0 0 1 8 (160817496562848) false = box17503_7_gram702_left := by decide +kernel

private def box17503_7_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram702_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram702_right : Option (Grid 11) := box17503_7_gram702_rightRows.map Grid.ofRows
private theorem box17503_7_gram702_right_eq : splitChild? row17503Orientation.signs box17503_7_gram702_run0 0 0 1 8 (160817496562848) true = box17503_7_gram702_right := by decide +kernel

private def box17503_7_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram702_left.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a851a850a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram703_run0 : Option (Grid 11) := box17503_7_gram703_run0Rows.map Grid.ofRows
private theorem box17503_7_gram703_run0_eq : (box17503_7_gram702_left.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a851a850a8918484a1a981a381a0818031)) = box17503_7_gram703_run0 := by decide +kernel

private def box17503_7_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram703_run0.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a8))).map Grid.toRows)
private def box17503_7_gram703_run8 : Option (Grid 11) := box17503_7_gram703_run8Rows.map Grid.ofRows
private theorem box17503_7_gram703_run8_eq : (box17503_7_gram703_run0.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a8)) = box17503_7_gram703_run8 := by decide +kernel

private def box17503_7_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram703_run8.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a1725182a0))).map Grid.toRows)
private def box17503_7_gram703_run16 : Option (Grid 11) := box17503_7_gram703_run16Rows.map Grid.ofRows
private theorem box17503_7_gram703_run16_eq : (box17503_7_gram703_run8.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954397a1725182a0)) = box17503_7_gram703_run16 := by decide +kernel

private def box17503_7_gram703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram703_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_7_gram703_run24 : Option (Grid 11) := box17503_7_gram703_run24Rows.map Grid.ofRows
private theorem box17503_7_gram703_run24_eq : (box17503_7_gram703_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_7_gram703_run24 := by decide +kernel

private theorem box17503_7_gram703_run : box17503_7_gram702_left.bind (run row17503Orientation.signs 25 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a851a850a8918484a1a981a381a0818031) = box17503_7_gram703_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a851a850a8918484a1a981a381a0818031 box17503_7_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a8 box17503_7_gram703_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a2859285954397a1725182a0 box17503_7_gram703_run16_eq (box17503_7_gram703_run24_eq)))

def box17503_7_gram703 : Tree 11 := .close 25 0x21a772969276a2859285954397a1725182a0a94375a154a193814381a251215053a851a850a8918484a1a981a381a0818031
private theorem box17503_7_gram703_checked : box17503_7_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram702_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram703_run (by decide +kernel)

private def box17503_7_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram702_right.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8908484a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram704_run0 : Option (Grid 11) := box17503_7_gram704_run0Rows.map Grid.ofRows
private theorem box17503_7_gram704_run0_eq : (box17503_7_gram702_right.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8908484a190a140a1a981a381a0818031)) = box17503_7_gram704_run0 := by decide +kernel

private def box17503_7_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram704_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram704_run8 : Option (Grid 11) := box17503_7_gram704_run8Rows.map Grid.ofRows
private theorem box17503_7_gram704_run8_eq : (box17503_7_gram704_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8)) = box17503_7_gram704_run8 := by decide +kernel

private def box17503_7_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram704_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a1))).map Grid.toRows)
private def box17503_7_gram704_run16 : Option (Grid 11) := box17503_7_gram704_run16Rows.map Grid.ofRows
private theorem box17503_7_gram704_run16_eq : (box17503_7_gram704_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a1)) = box17503_7_gram704_run16 := by decide +kernel

private def box17503_7_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram704_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a17251))).map Grid.toRows)
private def box17503_7_gram704_run24 : Option (Grid 11) := box17503_7_gram704_run24Rows.map Grid.ofRows
private theorem box17503_7_gram704_run24_eq : (box17503_7_gram704_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a17251)) = box17503_7_gram704_run24 := by decide +kernel

private def box17503_7_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram704_run24.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a1))).map Grid.toRows)
private def box17503_7_gram704_run32 : Option (Grid 11) := box17503_7_gram704_run32Rows.map Grid.ofRows
private theorem box17503_7_gram704_run32_eq : (box17503_7_gram704_run24.bind (run row17503Orientation.signs 8 0xa291a251a94121a091805120a21021a99276905297a192a1)) = box17503_7_gram704_run32 := by decide +kernel

private def box17503_7_gram704_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram704_run32.bind (run row17503Orientation.signs 4 0xa291a251a94121a0))).map Grid.toRows)
private def box17503_7_gram704_run40 : Option (Grid 11) := box17503_7_gram704_run40Rows.map Grid.ofRows
private theorem box17503_7_gram704_run40_eq : (box17503_7_gram704_run32.bind (run row17503Orientation.signs 4 0xa291a251a94121a0)) = box17503_7_gram704_run40 := by decide +kernel

private theorem box17503_7_gram704_run : box17503_7_gram702_right.bind (run row17503Orientation.signs 44 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8908484a190a140a1a981a381a0818031) = box17503_7_gram704_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8908484a190a140a1a981a381a0818031 box17503_7_gram704_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8 box17503_7_gram704_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a1 box17503_7_gram704_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a17251 box17503_7_gram704_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a251a94121a091805120a21021a99276905297a192a1 box17503_7_gram704_run32_eq (box17503_7_gram704_run40_eq)))))

def box17503_7_gram704 : Tree 11 := .close 44 0xa291a251a94121a091805120a21021a99276905297a192a19081725121a09276a28591a497a1725182a021a091a8a985a943954375a154a193814381a251215053a891a851a850a8908484a190a140a1a981a381a0818031
private theorem box17503_7_gram704_checked : box17503_7_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram702_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram704_run (by decide +kernel)

def box17503_7_gram702 : Tree 11 := .split 7 0x90319381a03191a891a451a4a381 1 8 (160817496562848) box17503_7_gram703 box17503_7_gram704
private theorem box17503_7_gram702_checked : box17503_7_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram698_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram702_run box17503_7_gram702_left_eq box17503_7_gram702_right_eq box17503_7_gram703_checked box17503_7_gram704_checked

def box17503_7_gram698 : Tree 11 := .split 0 0x0 1 10 (108957103927980) box17503_7_gram699 box17503_7_gram702
private theorem box17503_7_gram698_checked : box17503_7_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram688_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram698_run box17503_7_gram698_left_eq box17503_7_gram698_right_eq box17503_7_gram699_checked box17503_7_gram702_checked

def box17503_7_gram688 : Tree 11 := .split 1 0x8031 8 10 (-108957103927982) box17503_7_gram689 box17503_7_gram698
private theorem box17503_7_gram688_checked : box17503_7_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram687_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram688_run box17503_7_gram688_left_eq box17503_7_gram688_right_eq box17503_7_gram689_checked box17503_7_gram698_checked

private def box17503_7_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram687_right.bind (run row17503Orientation.signs 3 0x938191a88431))).map Grid.toRows)
private def box17503_7_gram705_run0 : Option (Grid 11) := box17503_7_gram705_run0Rows.map Grid.ofRows
private theorem box17503_7_gram705_run0_eq : (box17503_7_gram687_right.bind (run row17503Orientation.signs 3 0x938191a88431)) = box17503_7_gram705_run0 := by decide +kernel

private theorem box17503_7_gram705_run : box17503_7_gram687_right.bind (run row17503Orientation.signs 3 0x938191a88431) = box17503_7_gram705_run0 :=
  box17503_7_gram705_run0_eq

private def box17503_7_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram705_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram705_left : Option (Grid 11) := box17503_7_gram705_leftRows.map Grid.ofRows
private theorem box17503_7_gram705_left_eq : splitChild? row17503Orientation.signs box17503_7_gram705_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram705_left := by decide +kernel

private def box17503_7_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram705_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram705_right : Option (Grid 11) := box17503_7_gram705_rightRows.map Grid.ofRows
private theorem box17503_7_gram705_right_eq : splitChild? row17503Orientation.signs box17503_7_gram705_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram705_right := by decide +kernel

private def box17503_7_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram705_left.bind (run row17503Orientation.signs 6 0x903175a891a851a8a285a081))).map Grid.toRows)
private def box17503_7_gram706_run0 : Option (Grid 11) := box17503_7_gram706_run0Rows.map Grid.ofRows
private theorem box17503_7_gram706_run0_eq : (box17503_7_gram705_left.bind (run row17503Orientation.signs 6 0x903175a891a851a8a285a081)) = box17503_7_gram706_run0 := by decide +kernel

private theorem box17503_7_gram706_run : box17503_7_gram705_left.bind (run row17503Orientation.signs 6 0x903175a891a851a8a285a081) = box17503_7_gram706_run0 :=
  box17503_7_gram706_run0_eq

private def box17503_7_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram706_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram706_left : Option (Grid 11) := box17503_7_gram706_leftRows.map Grid.ofRows
private theorem box17503_7_gram706_left_eq : splitChild? row17503Orientation.signs box17503_7_gram706_run0 0 0 1 10 (108957103927980) false = box17503_7_gram706_left := by decide +kernel

private def box17503_7_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram706_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram706_right : Option (Grid 11) := box17503_7_gram706_rightRows.map Grid.ofRows
private theorem box17503_7_gram706_right_eq : splitChild? row17503Orientation.signs box17503_7_gram706_run0 0 0 1 10 (108957103927980) true = box17503_7_gram706_right := by decide +kernel

private def box17503_7_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram706_left.bind (run row17503Orientation.signs 8 0x53a854a17451a31051a875a184a154a190a1a941))).map Grid.toRows)
private def box17503_7_gram707_run0 : Option (Grid 11) := box17503_7_gram707_run0Rows.map Grid.ofRows
private theorem box17503_7_gram707_run0_eq : (box17503_7_gram706_left.bind (run row17503Orientation.signs 8 0x53a854a17451a31051a875a184a154a190a1a941)) = box17503_7_gram707_run0 := by decide +kernel

private def box17503_7_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram707_run0.bind (run row17503Orientation.signs 2 0x53a854a1))).map Grid.toRows)
private def box17503_7_gram707_run8 : Option (Grid 11) := box17503_7_gram707_run8Rows.map Grid.ofRows
private theorem box17503_7_gram707_run8_eq : (box17503_7_gram707_run0.bind (run row17503Orientation.signs 2 0x53a854a1)) = box17503_7_gram707_run8 := by decide +kernel

private theorem box17503_7_gram707_run : box17503_7_gram706_left.bind (run row17503Orientation.signs 10 0x53a854a17451a31051a875a184a154a190a1a941) = box17503_7_gram707_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a854a17451a31051a875a184a154a190a1a941 box17503_7_gram707_run0_eq (box17503_7_gram707_run8_eq)

private def box17503_7_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram707_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram707_left : Option (Grid 11) := box17503_7_gram707_leftRows.map Grid.ofRows
private theorem box17503_7_gram707_left_eq : splitChild? row17503Orientation.signs box17503_7_gram707_run8 0 0 1 8 (185376935159826) false = box17503_7_gram707_left := by decide +kernel

private def box17503_7_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram707_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram707_right : Option (Grid 11) := box17503_7_gram707_rightRows.map Grid.ofRows
private theorem box17503_7_gram707_right_eq : splitChild? row17503Orientation.signs box17503_7_gram707_run8 0 0 1 8 (185376935159826) true = box17503_7_gram707_right := by decide +kernel

private def box17503_7_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram707_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a341a04140315198438195a8954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram708_run0 : Option (Grid 11) := box17503_7_gram708_run0Rows.map Grid.ofRows
private theorem box17503_7_gram708_run0_eq : (box17503_7_gram707_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a341a04140315198438195a8954384a193814381a0818031)) = box17503_7_gram708_run0 := by decide +kernel

private def box17503_7_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram708_run0.bind (run row17503Orientation.signs 7 0xa25121a0a251a341a04140315198))).map Grid.toRows)
private def box17503_7_gram708_run8 : Option (Grid 11) := box17503_7_gram708_run8Rows.map Grid.ofRows
private theorem box17503_7_gram708_run8_eq : (box17503_7_gram708_run0.bind (run row17503Orientation.signs 7 0xa25121a0a251a341a04140315198)) = box17503_7_gram708_run8 := by decide +kernel

private theorem box17503_7_gram708_run : box17503_7_gram707_left.bind (run row17503Orientation.signs 15 0xa25121a0a251a341a04140315198438195a8954384a193814381a0818031) = box17503_7_gram708_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a251a341a04140315198438195a8954384a193814381a0818031 box17503_7_gram708_run0_eq (box17503_7_gram708_run8_eq)

private def box17503_7_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram708_run8 0 0 1 10 (102621421747242) false).map Grid.toRows)
private def box17503_7_gram708_left : Option (Grid 11) := box17503_7_gram708_leftRows.map Grid.ofRows
private theorem box17503_7_gram708_left_eq : splitChild? row17503Orientation.signs box17503_7_gram708_run8 0 0 1 10 (102621421747242) false = box17503_7_gram708_left := by decide +kernel

private def box17503_7_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram708_run8 0 0 1 10 (102621421747242) true).map Grid.toRows)
private def box17503_7_gram708_right : Option (Grid 11) := box17503_7_gram708_rightRows.map Grid.ofRows
private theorem box17503_7_gram708_right_eq : splitChild? row17503Orientation.signs box17503_7_gram708_run8 0 0 1 10 (102621421747242) true = box17503_7_gram708_right := by decide +kernel

private def box17503_7_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram708_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a871a497a175a174a1a381a081a251a941a04121a0))).map Grid.toRows)
private def box17503_7_gram709_run0 : Option (Grid 11) := box17503_7_gram709_run0Rows.map Grid.ofRows
private theorem box17503_7_gram709_run0_eq : (box17503_7_gram708_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a871a497a175a174a1a381a081a251a941a04121a0)) = box17503_7_gram709_run0 := by decide +kernel

private def box17503_7_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram709_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a871a497a1))).map Grid.toRows)
private def box17503_7_gram709_run8 : Option (Grid 11) := box17503_7_gram709_run8Rows.map Grid.ofRows
private theorem box17503_7_gram709_run8_eq : (box17503_7_gram709_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a871a497a1)) = box17503_7_gram709_run8 := by decide +kernel

private def box17503_7_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram709_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_7_gram709_run16 : Option (Grid 11) := box17503_7_gram709_run16Rows.map Grid.ofRows
private theorem box17503_7_gram709_run16_eq : (box17503_7_gram709_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_7_gram709_run16 := by decide +kernel

private theorem box17503_7_gram709_run : box17503_7_gram708_left.bind (run row17503Orientation.signs 18 0x312032a921a99276a251725121a051a871a497a175a174a1a381a081a251a941a04121a0) = box17503_7_gram709_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a99276a251725121a051a871a497a175a174a1a381a081a251a941a04121a0 box17503_7_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a99276a251725121a051a871a497a1 box17503_7_gram709_run8_eq (box17503_7_gram709_run16_eq))

def box17503_7_gram709 : Tree 11 := .close 18 0x312032a921a99276a251725121a051a871a497a175a174a1a381a081a251a941a04121a0
private theorem box17503_7_gram709_checked : box17503_7_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram709_run (by decide +kernel)

private def box17503_7_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram708_right.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a471a475a184a174a1a381a081a25121a0))).map Grid.toRows)
private def box17503_7_gram710_run0 : Option (Grid 11) := box17503_7_gram710_run0Rows.map Grid.ofRows
private theorem box17503_7_gram710_run0_eq : (box17503_7_gram708_right.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a471a475a184a174a1a381a081a25121a0)) = box17503_7_gram710_run0 := by decide +kernel

private def box17503_7_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram710_run0.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a4))).map Grid.toRows)
private def box17503_7_gram710_run8 : Option (Grid 11) := box17503_7_gram710_run8Rows.map Grid.ofRows
private theorem box17503_7_gram710_run8_eq : (box17503_7_gram710_run0.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a4)) = box17503_7_gram710_run8 := by decide +kernel

private def box17503_7_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram710_run8.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a251))).map Grid.toRows)
private def box17503_7_gram710_run16 : Option (Grid 11) := box17503_7_gram710_run16Rows.map Grid.ofRows
private theorem box17503_7_gram710_run16_eq : (box17503_7_gram710_run8.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a251)) = box17503_7_gram710_run16 := by decide +kernel

private def box17503_7_gram710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram710_run16.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276))).map Grid.toRows)
private def box17503_7_gram710_run24 : Option (Grid 11) := box17503_7_gram710_run24Rows.map Grid.ofRows
private theorem box17503_7_gram710_run24_eq : (box17503_7_gram710_run16.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276)) = box17503_7_gram710_run24 := by decide +kernel

private def box17503_7_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram710_run24.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a17251))).map Grid.toRows)
private def box17503_7_gram710_run32 : Option (Grid 11) := box17503_7_gram710_run32Rows.map Grid.ofRows
private theorem box17503_7_gram710_run32_eq : (box17503_7_gram710_run24.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a17251)) = box17503_7_gram710_run32 := by decide +kernel

private def box17503_7_gram710_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram710_run32.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276))).map Grid.toRows)
private def box17503_7_gram710_run40 : Option (Grid 11) := box17503_7_gram710_run40Rows.map Grid.ofRows
private theorem box17503_7_gram710_run40_eq : (box17503_7_gram710_run32.bind (run row17503Orientation.signs 8 0x21a77296a285219442939243824393814280918032109276)) = box17503_7_gram710_run40 := by decide +kernel

private def box17503_7_gram710_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram710_run40.bind (run row17503Orientation.signs 4 0x21a77296a2852194))).map Grid.toRows)
private def box17503_7_gram710_run48 : Option (Grid 11) := box17503_7_gram710_run48Rows.map Grid.ofRows
private theorem box17503_7_gram710_run48_eq : (box17503_7_gram710_run40.bind (run row17503Orientation.signs 4 0x21a77296a2852194)) = box17503_7_gram710_run48 := by decide +kernel

private theorem box17503_7_gram710_run : box17503_7_gram708_right.bind (run row17503Orientation.signs 52 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a471a475a184a174a1a381a081a25121a0) = box17503_7_gram710_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a471a475a184a174a1a381a081a25121a0 box17503_7_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a4 box17503_7_gram710_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a251 box17503_7_gram710_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276 box17503_7_gram710_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a17251 box17503_7_gram710_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a285219442939243824393814280918032109276 box17503_7_gram710_run40_eq (box17503_7_gram710_run48_eq))))))

def box17503_7_gram710 : Tree 11 := .close 52 0x21a77296a285219442939243824393814280918032109276427682a582954253905292a142a172514251403121a0321064a995a872969276504397a175a154a192a143819081a2517251a94121a053a891a851a8519891a471a475a184a174a1a381a081a25121a0
private theorem box17503_7_gram710_checked : box17503_7_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram708_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram710_run (by decide +kernel)

def box17503_7_gram708 : Tree 11 := .split 15 0xa25121a0a251a341a04140315198438195a8954384a193814381a0818031 1 10 (102621421747242) box17503_7_gram709 box17503_7_gram710
private theorem box17503_7_gram708_checked : box17503_7_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram707_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram708_run box17503_7_gram708_left_eq box17503_7_gram708_right_eq box17503_7_gram709_checked box17503_7_gram710_checked

private def box17503_7_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram707_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031a21053a891a884a1a3814381a0818431))).map Grid.toRows)
private def box17503_7_gram711_run0 : Option (Grid 11) := box17503_7_gram711_run0Rows.map Grid.ofRows
private theorem box17503_7_gram711_run0_eq : (box17503_7_gram707_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031a21053a891a884a1a3814381a0818431)) = box17503_7_gram711_run0 := by decide +kernel

private def box17503_7_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram711_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031))).map Grid.toRows)
private def box17503_7_gram711_run8 : Option (Grid 11) := box17503_7_gram711_run8Rows.map Grid.ofRows
private theorem box17503_7_gram711_run8_eq : (box17503_7_gram711_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031)) = box17503_7_gram711_run8 := by decide +kernel

private def box17503_7_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram711_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a0))).map Grid.toRows)
private def box17503_7_gram711_run16 : Option (Grid 11) := box17503_7_gram711_run16Rows.map Grid.ofRows
private theorem box17503_7_gram711_run16_eq : (box17503_7_gram711_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a0)) = box17503_7_gram711_run16 := by decide +kernel

private def box17503_7_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram711_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251823121303210))).map Grid.toRows)
private def box17503_7_gram711_run24 : Option (Grid 11) := box17503_7_gram711_run24Rows.map Grid.ofRows
private theorem box17503_7_gram711_run24_eq : (box17503_7_gram711_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251823121303210)) = box17503_7_gram711_run24 := by decide +kernel

private def box17503_7_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram711_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_7_gram711_run32 : Option (Grid 11) := box17503_7_gram711_run32Rows.map Grid.ofRows
private theorem box17503_7_gram711_run32_eq : (box17503_7_gram711_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_7_gram711_run32 := by decide +kernel

private theorem box17503_7_gram711_run : box17503_7_gram707_right.bind (run row17503Orientation.signs 36 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031a21053a891a884a1a3814381a0818431) = box17503_7_gram711_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031a21053a891a884a1a3814381a0818431 box17503_7_gram711_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031 box17503_7_gram711_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a0 box17503_7_gram711_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a285976292a1a2517251823121303210 box17503_7_gram711_run24_eq (box17503_7_gram711_run32_eq))))

def box17503_7_gram711 : Tree 11 := .close 36 0x21a7219772969276a285976292a1a251725182312130321032a8729682a575a192a1a251a34121a05198954397a193814381a941a0414031a21053a891a884a1a3814381a0818431
private theorem box17503_7_gram711_checked : box17503_7_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram707_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram711_run (by decide +kernel)

def box17503_7_gram707 : Tree 11 := .split 10 0x53a854a17451a31051a875a184a154a190a1a941 1 8 (185376935159826) box17503_7_gram708 box17503_7_gram711
private theorem box17503_7_gram707_checked : box17503_7_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram706_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram707_run box17503_7_gram707_left_eq box17503_7_gram707_right_eq box17503_7_gram708_checked box17503_7_gram711_checked

private def box17503_7_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram706_right.bind (run row17503Orientation.signs 8 0x619464a995a8954354a190a193814381a94153a891a891a451a484a1))).map Grid.toRows)
private def box17503_7_gram712_run0 : Option (Grid 11) := box17503_7_gram712_run0Rows.map Grid.ofRows
private theorem box17503_7_gram712_run0_eq : (box17503_7_gram706_right.bind (run row17503Orientation.signs 8 0x619464a995a8954354a190a193814381a94153a891a891a451a484a1)) = box17503_7_gram712_run0 := by decide +kernel

private def box17503_7_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram712_run0.bind (run row17503Orientation.signs 6 0x619464a995a8954354a190a1))).map Grid.toRows)
private def box17503_7_gram712_run8 : Option (Grid 11) := box17503_7_gram712_run8Rows.map Grid.ofRows
private theorem box17503_7_gram712_run8_eq : (box17503_7_gram712_run0.bind (run row17503Orientation.signs 6 0x619464a995a8954354a190a1)) = box17503_7_gram712_run8 := by decide +kernel

private theorem box17503_7_gram712_run : box17503_7_gram706_right.bind (run row17503Orientation.signs 14 0x619464a995a8954354a190a193814381a94153a891a891a451a484a1) = box17503_7_gram712_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619464a995a8954354a190a193814381a94153a891a891a451a484a1 box17503_7_gram712_run0_eq (box17503_7_gram712_run8_eq)

private def box17503_7_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram712_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram712_left : Option (Grid 11) := box17503_7_gram712_leftRows.map Grid.ofRows
private theorem box17503_7_gram712_left_eq : splitChild? row17503Orientation.signs box17503_7_gram712_run8 0 0 1 8 (185376935159826) false = box17503_7_gram712_left := by decide +kernel

private def box17503_7_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram712_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram712_right : Option (Grid 11) := box17503_7_gram712_rightRows.map Grid.ofRows
private theorem box17503_7_gram712_right_eq : splitChild? row17503Orientation.signs box17503_7_gram712_run8 0 0 1 8 (185376935159826) true = box17503_7_gram712_right := by decide +kernel

private def box17503_7_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram712_left.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a85198718387a1a3814381a08190818031))).map Grid.toRows)
private def box17503_7_gram713_run0 : Option (Grid 11) := box17503_7_gram713_run0Rows.map Grid.ofRows
private theorem box17503_7_gram713_run0_eq : (box17503_7_gram712_left.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a85198718387a1a3814381a08190818031)) = box17503_7_gram713_run0 := by decide +kernel

private def box17503_7_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram713_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a8))).map Grid.toRows)
private def box17503_7_gram713_run8 : Option (Grid 11) := box17503_7_gram713_run8Rows.map Grid.ofRows
private theorem box17503_7_gram713_run8_eq : (box17503_7_gram713_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a8)) = box17503_7_gram713_run8 := by decide +kernel

private def box17503_7_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram713_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612060526571))).map Grid.toRows)
private def box17503_7_gram713_run16 : Option (Grid 11) := box17503_7_gram713_run16Rows.map Grid.ofRows
private theorem box17503_7_gram713_run16_eq : (box17503_7_gram713_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612060526571)) = box17503_7_gram713_run16 := by decide +kernel

private def box17503_7_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram713_run16.bind (run row17503Orientation.signs 8 0x806460526571869064808630612063109076))).map Grid.toRows)
private def box17503_7_gram713_run24 : Option (Grid 11) := box17503_7_gram713_run24Rows.map Grid.ofRows
private theorem box17503_7_gram713_run24_eq : (box17503_7_gram713_run16.bind (run row17503Orientation.signs 8 0x806460526571869064808630612063109076)) = box17503_7_gram713_run24 := by decide +kernel

private def box17503_7_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram713_run24.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_7_gram713_run32 : Option (Grid 11) := box17503_7_gram713_run32Rows.map Grid.ofRows
private theorem box17503_7_gram713_run32_eq : (box17503_7_gram713_run24.bind (run row17503Orientation.signs 1 0x8064)) = box17503_7_gram713_run32 := by decide +kernel

private theorem box17503_7_gram713_run : box17503_7_gram712_left.bind (run row17503Orientation.signs 33 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a85198718387a1a3814381a08190818031) = box17503_7_gram713_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a85198718387a1a3814381a08190818031 box17503_7_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a8 box17503_7_gram713_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x80646052657186906480863061206310907661946052657164802150612060526571 box17503_7_gram713_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x806460526571869064808630612063109076 box17503_7_gram713_run24_eq (box17503_7_gram713_run32_eq))))

def box17503_7_gram713 : Tree 11 := .close 33 0x80646052657186906480863061206310907661946052657164802150612060526571504397a175a154a170a1403153a861a85198718387a1a3814381a08190818031
private theorem box17503_7_gram713_checked : box17503_7_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram712_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram713_run (by decide +kernel)

private def box17503_7_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram712_right.bind (run row17503Orientation.signs 8 0x312032a882a5a25121a0a21051a8a381a081))).map Grid.toRows)
private def box17503_7_gram714_run0 : Option (Grid 11) := box17503_7_gram714_run0Rows.map Grid.ofRows
private theorem box17503_7_gram714_run0_eq : (box17503_7_gram712_right.bind (run row17503Orientation.signs 8 0x312032a882a5a25121a0a21051a8a381a081)) = box17503_7_gram714_run0 := by decide +kernel

private def box17503_7_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram714_run0.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_7_gram714_run8 : Option (Grid 11) := box17503_7_gram714_run8Rows.map Grid.ofRows
private theorem box17503_7_gram714_run8_eq : (box17503_7_gram714_run0.bind (run row17503Orientation.signs 1 0x3120)) = box17503_7_gram714_run8 := by decide +kernel

private theorem box17503_7_gram714_run : box17503_7_gram712_right.bind (run row17503Orientation.signs 9 0x312032a882a5a25121a0a21051a8a381a081) = box17503_7_gram714_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x312032a882a5a25121a0a21051a8a381a081 box17503_7_gram714_run0_eq (box17503_7_gram714_run8_eq)

def box17503_7_gram714 : Tree 11 := .close 9 0x312032a882a5a25121a0a21051a8a381a081
private theorem box17503_7_gram714_checked : box17503_7_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram712_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram714_run (by decide +kernel)

def box17503_7_gram712 : Tree 11 := .split 14 0x619464a995a8954354a190a193814381a94153a891a891a451a484a1 1 8 (185376935159826) box17503_7_gram713 box17503_7_gram714
private theorem box17503_7_gram712_checked : box17503_7_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram706_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram712_run box17503_7_gram712_left_eq box17503_7_gram712_right_eq box17503_7_gram713_checked box17503_7_gram714_checked

def box17503_7_gram706 : Tree 11 := .split 6 0x903175a891a851a8a285a081 1 10 (108957103927980) box17503_7_gram707 box17503_7_gram712
private theorem box17503_7_gram706_checked : box17503_7_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram705_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram706_run box17503_7_gram706_left_eq box17503_7_gram706_right_eq box17503_7_gram707_checked box17503_7_gram712_checked

private def box17503_7_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram705_right.bind (run row17503Orientation.signs 3 0x903175a851a8))).map Grid.toRows)
private def box17503_7_gram715_run0 : Option (Grid 11) := box17503_7_gram715_run0Rows.map Grid.ofRows
private theorem box17503_7_gram715_run0_eq : (box17503_7_gram705_right.bind (run row17503Orientation.signs 3 0x903175a851a8)) = box17503_7_gram715_run0 := by decide +kernel

private theorem box17503_7_gram715_run : box17503_7_gram705_right.bind (run row17503Orientation.signs 3 0x903175a851a8) = box17503_7_gram715_run0 :=
  box17503_7_gram715_run0_eq

private def box17503_7_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram715_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram715_left : Option (Grid 11) := box17503_7_gram715_leftRows.map Grid.ofRows
private theorem box17503_7_gram715_left_eq : splitChild? row17503Orientation.signs box17503_7_gram715_run0 0 0 1 10 (108957103927980) false = box17503_7_gram715_left := by decide +kernel

private def box17503_7_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram715_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram715_right : Option (Grid 11) := box17503_7_gram715_rightRows.map Grid.ofRows
private theorem box17503_7_gram715_right_eq : splitChild? row17503Orientation.signs box17503_7_gram715_run0 0 0 1 10 (108957103927980) true = box17503_7_gram715_right := by decide +kernel

private def box17503_7_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram715_left.bind (run row17503Orientation.signs 6 0x71a474a1745154a151a875a1))).map Grid.toRows)
private def box17503_7_gram716_run0 : Option (Grid 11) := box17503_7_gram716_run0Rows.map Grid.ofRows
private theorem box17503_7_gram716_run0_eq : (box17503_7_gram715_left.bind (run row17503Orientation.signs 6 0x71a474a1745154a151a875a1)) = box17503_7_gram716_run0 := by decide +kernel

private theorem box17503_7_gram716_run : box17503_7_gram715_left.bind (run row17503Orientation.signs 6 0x71a474a1745154a151a875a1) = box17503_7_gram716_run0 :=
  box17503_7_gram716_run0_eq

private def box17503_7_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram716_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram716_left : Option (Grid 11) := box17503_7_gram716_leftRows.map Grid.ofRows
private theorem box17503_7_gram716_left_eq : splitChild? row17503Orientation.signs box17503_7_gram716_run0 0 0 1 8 (185376935159826) false = box17503_7_gram716_left := by decide +kernel

private def box17503_7_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram716_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram716_right : Option (Grid 11) := box17503_7_gram716_rightRows.map Grid.ofRows
private theorem box17503_7_gram716_right_eq : splitChild? row17503Orientation.signs box17503_7_gram716_run0 0 0 1 8 (185376935159826) true = box17503_7_gram716_right := by decide +kernel

private def box17503_7_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram716_left.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381a081a251a03153a851a884a1a3818031))).map Grid.toRows)
private def box17503_7_gram717_run0 : Option (Grid 11) := box17503_7_gram717_run0Rows.map Grid.ofRows
private theorem box17503_7_gram717_run0_eq : (box17503_7_gram716_left.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381a081a251a03153a851a884a1a3818031)) = box17503_7_gram717_run0 := by decide +kernel

private def box17503_7_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram717_run0.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381))).map Grid.toRows)
private def box17503_7_gram717_run8 : Option (Grid 11) := box17503_7_gram717_run8Rows.map Grid.ofRows
private theorem box17503_7_gram717_run8_eq : (box17503_7_gram717_run0.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381)) = box17503_7_gram717_run8 := by decide +kernel

private def box17503_7_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram717_run8.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a941))).map Grid.toRows)
private def box17503_7_gram717_run16 : Option (Grid 11) := box17503_7_gram717_run16Rows.map Grid.ofRows
private theorem box17503_7_gram717_run16_eq : (box17503_7_gram717_run8.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a941)) = box17503_7_gram717_run16 := by decide +kernel

private def box17503_7_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram717_run16.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0))).map Grid.toRows)
private def box17503_7_gram717_run24 : Option (Grid 11) := box17503_7_gram717_run24Rows.map Grid.ofRows
private theorem box17503_7_gram717_run24_eq : (box17503_7_gram717_run16.bind (run row17503Orientation.signs 8 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0)) = box17503_7_gram717_run24 := by decide +kernel

private def box17503_7_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram717_run24.bind (run row17503Orientation.signs 7 0x5041502121a05120a21021a94098))).map Grid.toRows)
private def box17503_7_gram717_run32 : Option (Grid 11) := box17503_7_gram717_run32Rows.map Grid.ofRows
private theorem box17503_7_gram717_run32_eq : (box17503_7_gram717_run24.bind (run row17503Orientation.signs 7 0x5041502121a05120a21021a94098)) = box17503_7_gram717_run32 := by decide +kernel

private theorem box17503_7_gram717_run : box17503_7_gram716_left.bind (run row17503Orientation.signs 39 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381a081a251a03153a851a884a1a3818031) = box17503_7_gram717_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381a081a251a03153a851a884a1a3818031 box17503_7_gram717_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381 box17503_7_gram717_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a941 box17503_7_gram717_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0 box17503_7_gram717_run24_eq (box17503_7_gram717_run32_eq))))

def box17503_7_gram717 : Tree 11 := .close 39 0x5041502121a05120a21021a940989276905297a192a1a2517251a94121a0927691a4954397a19381a2517251a94121a091a850a8a985954375a154a14381a081a251a03153a851a884a1a3818031
private theorem box17503_7_gram717_checked : box17503_7_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram716_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram717_run (by decide +kernel)

private def box17503_7_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram716_right.bind (run row17503Orientation.signs 8 0xa04140315198954354a193814381a94153a891a851a884a1a381a0818431))).map Grid.toRows)
private def box17503_7_gram718_run0 : Option (Grid 11) := box17503_7_gram718_run0Rows.map Grid.ofRows
private theorem box17503_7_gram718_run0_eq : (box17503_7_gram716_right.bind (run row17503Orientation.signs 8 0xa04140315198954354a193814381a94153a891a851a884a1a381a0818431)) = box17503_7_gram718_run0 := by decide +kernel

private def box17503_7_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram718_run0.bind (run row17503Orientation.signs 7 0xa04140315198954354a193814381))).map Grid.toRows)
private def box17503_7_gram718_run8 : Option (Grid 11) := box17503_7_gram718_run8Rows.map Grid.ofRows
private theorem box17503_7_gram718_run8_eq : (box17503_7_gram718_run0.bind (run row17503Orientation.signs 7 0xa04140315198954354a193814381)) = box17503_7_gram718_run8 := by decide +kernel

private theorem box17503_7_gram718_run : box17503_7_gram716_right.bind (run row17503Orientation.signs 15 0xa04140315198954354a193814381a94153a891a851a884a1a381a0818431) = box17503_7_gram718_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa04140315198954354a193814381a94153a891a851a884a1a381a0818431 box17503_7_gram718_run0_eq (box17503_7_gram718_run8_eq)

private def box17503_7_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram718_run8 0 0 8 10 (-102621421747244) false).map Grid.toRows)
private def box17503_7_gram718_left : Option (Grid 11) := box17503_7_gram718_leftRows.map Grid.ofRows
private theorem box17503_7_gram718_left_eq : splitChild? row17503Orientation.signs box17503_7_gram718_run8 0 0 8 10 (-102621421747244) false = box17503_7_gram718_left := by decide +kernel

private def box17503_7_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram718_run8 0 0 8 10 (-102621421747244) true).map Grid.toRows)
private def box17503_7_gram718_right : Option (Grid 11) := box17503_7_gram718_rightRows.map Grid.ofRows
private theorem box17503_7_gram718_right_eq : splitChild? row17503Orientation.signs box17503_7_gram718_run8 0 0 8 10 (-102621421747244) true = box17503_7_gram718_right := by decide +kernel

private def box17503_7_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram718_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a081))).map Grid.toRows)
private def box17503_7_gram719_run0 : Option (Grid 11) := box17503_7_gram719_run0Rows.map Grid.ofRows
private theorem box17503_7_gram719_run0_eq : (box17503_7_gram718_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a081)) = box17503_7_gram719_run0 := by decide +kernel

private def box17503_7_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram719_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0519891a4))).map Grid.toRows)
private def box17503_7_gram719_run8 : Option (Grid 11) := box17503_7_gram719_run8Rows.map Grid.ofRows
private theorem box17503_7_gram719_run8_eq : (box17503_7_gram719_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0519891a4)) = box17503_7_gram719_run8 := by decide +kernel

private def box17503_7_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram719_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_7_gram719_run16 : Option (Grid 11) := box17503_7_gram719_run16Rows.map Grid.ofRows
private theorem box17503_7_gram719_run16_eq : (box17503_7_gram719_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_7_gram719_run16 := by decide +kernel

private theorem box17503_7_gram719_run : box17503_7_gram718_left.bind (run row17503Orientation.signs 20 0x321032a921a9927697a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a081) = box17503_7_gram719_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a081 box17503_7_gram719_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a19381a2517251a94121a0519891a4 box17503_7_gram719_run8_eq (box17503_7_gram719_run16_eq))

def box17503_7_gram719 : Tree 11 := .close 20 0x321032a921a9927697a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a081
private theorem box17503_7_gram719_checked : box17503_7_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram718_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram719_run (by decide +kernel)

private def box17503_7_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram718_right.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a381a251))).map Grid.toRows)
private def box17503_7_gram720_run0 : Option (Grid 11) := box17503_7_gram720_run0Rows.map Grid.ofRows
private theorem box17503_7_gram720_run0_eq : (box17503_7_gram718_right.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a381a251)) = box17503_7_gram720_run0 := by decide +kernel

private def box17503_7_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram720_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1))).map Grid.toRows)
private def box17503_7_gram720_run8 : Option (Grid 11) := box17503_7_gram720_run8Rows.map Grid.ofRows
private theorem box17503_7_gram720_run8_eq : (box17503_7_gram720_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1)) = box17503_7_gram720_run8 := by decide +kernel

private def box17503_7_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram720_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a5829597a192a1))).map Grid.toRows)
private def box17503_7_gram720_run16 : Option (Grid 11) := box17503_7_gram720_run16Rows.map Grid.ofRows
private theorem box17503_7_gram720_run16_eq : (box17503_7_gram720_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a5829597a192a1)) = box17503_7_gram720_run16 := by decide +kernel

private def box17503_7_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram720_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram720_run24 : Option (Grid 11) := box17503_7_gram720_run24Rows.map Grid.ofRows
private theorem box17503_7_gram720_run24_eq : (box17503_7_gram720_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram720_run24 := by decide +kernel

private theorem box17503_7_gram720_run : box17503_7_gram718_right.bind (run row17503Orientation.signs 25 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a381a251) = box17503_7_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a381a251 box17503_7_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1 box17503_7_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9a298927682a5829597a192a1 box17503_7_gram720_run16_eq (box17503_7_gram720_run24_eq)))

def box17503_7_gram720 : Tree 11 := .close 25 0x321032a921a9a298927682a5829597a192a19381a2517251a94121a0519891a475a1a25121a095a891a851a8a985a381a251
private theorem box17503_7_gram720_checked : box17503_7_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram718_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram720_run (by decide +kernel)

def box17503_7_gram718 : Tree 11 := .split 15 0xa04140315198954354a193814381a94153a891a851a884a1a381a0818431 8 10 (-102621421747244) box17503_7_gram719 box17503_7_gram720
private theorem box17503_7_gram718_checked : box17503_7_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram716_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram718_run box17503_7_gram718_left_eq box17503_7_gram718_right_eq box17503_7_gram719_checked box17503_7_gram720_checked

def box17503_7_gram716 : Tree 11 := .split 6 0x71a474a1745154a151a875a1 1 8 (185376935159826) box17503_7_gram717 box17503_7_gram718
private theorem box17503_7_gram716_checked : box17503_7_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram715_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram716_run box17503_7_gram716_left_eq box17503_7_gram716_right_eq box17503_7_gram717_checked box17503_7_gram718_checked

private def box17503_7_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram715_right.bind (run row17503Orientation.signs 8 0x91a4a98595a8954354a193814381a94153a891a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_7_gram721_run0 : Option (Grid 11) := box17503_7_gram721_run0Rows.map Grid.ofRows
private theorem box17503_7_gram721_run0_eq : (box17503_7_gram715_right.bind (run row17503Orientation.signs 8 0x91a4a98595a8954354a193814381a94153a891a851a891a451a484a1a371)) = box17503_7_gram721_run0 := by decide +kernel

private def box17503_7_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram721_run0.bind (run row17503Orientation.signs 7 0x91a4a98595a8954354a193814381))).map Grid.toRows)
private def box17503_7_gram721_run8 : Option (Grid 11) := box17503_7_gram721_run8Rows.map Grid.ofRows
private theorem box17503_7_gram721_run8_eq : (box17503_7_gram721_run0.bind (run row17503Orientation.signs 7 0x91a4a98595a8954354a193814381)) = box17503_7_gram721_run8 := by decide +kernel

private theorem box17503_7_gram721_run : box17503_7_gram715_right.bind (run row17503Orientation.signs 15 0x91a4a98595a8954354a193814381a94153a891a851a891a451a484a1a371) = box17503_7_gram721_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a4a98595a8954354a193814381a94153a891a851a891a451a484a1a371 box17503_7_gram721_run0_eq (box17503_7_gram721_run8_eq)

private def box17503_7_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram721_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram721_left : Option (Grid 11) := box17503_7_gram721_leftRows.map Grid.ofRows
private theorem box17503_7_gram721_left_eq : splitChild? row17503Orientation.signs box17503_7_gram721_run8 0 0 1 8 (185376935159826) false = box17503_7_gram721_left := by decide +kernel

private def box17503_7_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram721_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram721_right : Option (Grid 11) := box17503_7_gram721_rightRows.map Grid.ofRows
private theorem box17503_7_gram721_right_eq : splitChild? row17503Orientation.signs box17503_7_gram721_run8 0 0 1 8 (185376935159826) true = box17503_7_gram721_right := by decide +kernel

private def box17503_7_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram721_left.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_7_gram722_run0 : Option (Grid 11) := box17503_7_gram722_run0Rows.map Grid.ofRows
private theorem box17503_7_gram722_run0_eq : (box17503_7_gram721_left.bind (run row17503Orientation.signs 1 0x5198)) = box17503_7_gram722_run0 := by decide +kernel

private theorem box17503_7_gram722_run : box17503_7_gram721_left.bind (run row17503Orientation.signs 1 0x5198) = box17503_7_gram722_run0 :=
  box17503_7_gram722_run0_eq

private def box17503_7_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram722_run0 0 0 8 10 (-102621421747244) false).map Grid.toRows)
private def box17503_7_gram722_left : Option (Grid 11) := box17503_7_gram722_leftRows.map Grid.ofRows
private theorem box17503_7_gram722_left_eq : splitChild? row17503Orientation.signs box17503_7_gram722_run0 0 0 8 10 (-102621421747244) false = box17503_7_gram722_left := by decide +kernel

private def box17503_7_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram722_run0 0 0 8 10 (-102621421747244) true).map Grid.toRows)
private def box17503_7_gram722_right : Option (Grid 11) := box17503_7_gram722_rightRows.map Grid.ofRows
private theorem box17503_7_gram722_right_eq : splitChild? row17503Orientation.signs box17503_7_gram722_run0 0 0 8 10 (-102621421747244) true = box17503_7_gram722_right := by decide +kernel

private def box17503_7_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram722_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381))).map Grid.toRows)
private def box17503_7_gram723_run0 : Option (Grid 11) := box17503_7_gram723_run0Rows.map Grid.ofRows
private theorem box17503_7_gram723_run0_eq : (box17503_7_gram722_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381)) = box17503_7_gram723_run0 := by decide +kernel

private def box17503_7_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram723_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121505198))).map Grid.toRows)
private def box17503_7_gram723_run8 : Option (Grid 11) := box17503_7_gram723_run8Rows.map Grid.ofRows
private theorem box17503_7_gram723_run8_eq : (box17503_7_gram723_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121505198)) = box17503_7_gram723_run8 := by decide +kernel

private def box17503_7_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram723_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_7_gram723_run16 : Option (Grid 11) := box17503_7_gram723_run16Rows.map Grid.ofRows
private theorem box17503_7_gram723_run16_eq : (box17503_7_gram723_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_7_gram723_run16 := by decide +kernel

private theorem box17503_7_gram723_run : box17503_7_gram722_left.bind (run row17503Orientation.signs 19 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381) = box17503_7_gram723_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381 box17503_7_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a9927697a19381a2517251a94121505198 box17503_7_gram723_run8_eq (box17503_7_gram723_run16_eq))

def box17503_7_gram723 : Tree 11 := .close 19 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381
private theorem box17503_7_gram723_checked : box17503_7_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram722_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram723_run (by decide +kernel)

private def box17503_7_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram722_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381))).map Grid.toRows)
private def box17503_7_gram724_run0 : Option (Grid 11) := box17503_7_gram724_run0Rows.map Grid.ofRows
private theorem box17503_7_gram724_run0_eq : (box17503_7_gram722_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381)) = box17503_7_gram724_run0 := by decide +kernel

private def box17503_7_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram724_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121505198))).map Grid.toRows)
private def box17503_7_gram724_run8 : Option (Grid 11) := box17503_7_gram724_run8Rows.map Grid.ofRows
private theorem box17503_7_gram724_run8_eq : (box17503_7_gram724_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121505198)) = box17503_7_gram724_run8 := by decide +kernel

private def box17503_7_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram724_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_7_gram724_run16 : Option (Grid 11) := box17503_7_gram724_run16Rows.map Grid.ofRows
private theorem box17503_7_gram724_run16_eq : (box17503_7_gram724_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_7_gram724_run16 := by decide +kernel

private theorem box17503_7_gram724_run : box17503_7_gram722_right.bind (run row17503Orientation.signs 19 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381) = box17503_7_gram724_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381 box17503_7_gram724_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a9927697a19381a2517251a94121505198 box17503_7_gram724_run8_eq (box17503_7_gram724_run16_eq))

def box17503_7_gram724 : Tree 11 := .close 19 0x312032a921a9927697a19381a2517251a9412150519891a475a1503153a891a851a8a985a381
private theorem box17503_7_gram724_checked : box17503_7_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram722_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram724_run (by decide +kernel)

def box17503_7_gram722 : Tree 11 := .split 1 0x5198 8 10 (-102621421747244) box17503_7_gram723 box17503_7_gram724
private theorem box17503_7_gram722_checked : box17503_7_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram721_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram722_run box17503_7_gram722_left_eq box17503_7_gram722_right_eq box17503_7_gram723_checked box17503_7_gram724_checked

private def box17503_7_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram721_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a21053a891a861a840a1a3814381a0818431))).map Grid.toRows)
private def box17503_7_gram725_run0 : Option (Grid 11) := box17503_7_gram725_run0Rows.map Grid.ofRows
private theorem box17503_7_gram725_run0_eq : (box17503_7_gram721_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a21053a891a861a840a1a3814381a0818431)) = box17503_7_gram725_run0 := by decide +kernel

private def box17503_7_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram725_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a210))).map Grid.toRows)
private def box17503_7_gram725_run8 : Option (Grid 11) := box17503_7_gram725_run8Rows.map Grid.ofRows
private theorem box17503_7_gram725_run8_eq : (box17503_7_gram725_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a210)) = box17503_7_gram725_run8 := by decide +kernel

private def box17503_7_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram725_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a9))).map Grid.toRows)
private def box17503_7_gram725_run16 : Option (Grid 11) := box17503_7_gram725_run16Rows.map Grid.ofRows
private theorem box17503_7_gram725_run16_eq : (box17503_7_gram725_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a9)) = box17503_7_gram725_run16 := by decide +kernel

private def box17503_7_gram725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram725_run16.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a25172513251213032107296))).map Grid.toRows)
private def box17503_7_gram725_run24 : Option (Grid 11) := box17503_7_gram725_run24Rows.map Grid.ofRows
private theorem box17503_7_gram725_run24_eq : (box17503_7_gram725_run16.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a27172614351a25172513251213032107296)) = box17503_7_gram725_run24 := by decide +kernel

private def box17503_7_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram725_run24.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a271))).map Grid.toRows)
private def box17503_7_gram725_run32 : Option (Grid 11) := box17503_7_gram725_run32Rows.map Grid.ofRows
private theorem box17503_7_gram725_run32_eq : (box17503_7_gram725_run24.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a16571a271)) = box17503_7_gram725_run32 := by decide +kernel

private def box17503_7_gram725_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram725_run32.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_7_gram725_run40 : Option (Grid 11) := box17503_7_gram725_run40Rows.map Grid.ofRows
private theorem box17503_7_gram725_run40_eq : (box17503_7_gram725_run32.bind (run row17503Orientation.signs 1 0x2176)) = box17503_7_gram725_run40 := by decide +kernel

private theorem box17503_7_gram725_run : box17503_7_gram721_right.bind (run row17503Orientation.signs 41 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a21053a891a861a840a1a3814381a0818431) = box17503_7_gram725_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a21053a891a861a840a1a3814381a0818431 box17503_7_gram725_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a210 box17503_7_gram725_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a9 box17503_7_gram725_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194645365926372615292a16571a27172614351a25172513251213032107296 box17503_7_gram725_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194645365926372615292a16571a271 box17503_7_gram725_run32_eq (box17503_7_gram725_run40_eq)))))

def box17503_7_gram725 : Tree 11 := .close 41 0x21766194645365926372615292a16571a27172614351a251725132512130321072963295619475a154a192a1a251215064a995a85198504397a19381a9414031a21053a891a861a840a1a3814381a0818431
private theorem box17503_7_gram725_checked : box17503_7_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram721_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram725_run (by decide +kernel)

def box17503_7_gram721 : Tree 11 := .split 15 0x91a4a98595a8954354a193814381a94153a891a851a891a451a484a1a371 1 8 (185376935159826) box17503_7_gram722 box17503_7_gram725
private theorem box17503_7_gram721_checked : box17503_7_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram715_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram721_run box17503_7_gram721_left_eq box17503_7_gram721_right_eq box17503_7_gram722_checked box17503_7_gram725_checked

def box17503_7_gram715 : Tree 11 := .split 3 0x903175a851a8 1 10 (108957103927980) box17503_7_gram716 box17503_7_gram721
private theorem box17503_7_gram715_checked : box17503_7_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram705_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram715_run box17503_7_gram715_left_eq box17503_7_gram715_right_eq box17503_7_gram716_checked box17503_7_gram721_checked

def box17503_7_gram705 : Tree 11 := .split 3 0x938191a88431 8 10 (-108957103927982) box17503_7_gram706 box17503_7_gram715
private theorem box17503_7_gram705_checked : box17503_7_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram687_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram705_run box17503_7_gram705_left_eq box17503_7_gram705_right_eq box17503_7_gram706_checked box17503_7_gram715_checked

def box17503_7_gram687 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram688 box17503_7_gram705
theorem box17503_7_gram687_checked : box17503_7_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram659_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram687_run box17503_7_gram687_left_eq box17503_7_gram687_right_eq box17503_7_gram688_checked box17503_7_gram705_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
