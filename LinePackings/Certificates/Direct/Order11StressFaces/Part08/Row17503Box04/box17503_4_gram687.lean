module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram686_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_4_gram687_run0 : Option (Grid 11) := box17503_4_gram687_run0Rows.map Grid.ofRows
private theorem box17503_4_gram687_run0_eq : (box17503_4_gram686_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_4_gram687_run0 := by decide +kernel

private theorem box17503_4_gram687_run : box17503_4_gram686_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_4_gram687_run0 :=
  box17503_4_gram687_run0_eq

private def box17503_4_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram687_run0 0 0 1 10 (145103347932143) false).map Grid.toRows)
private def box17503_4_gram687_left : Option (Grid 11) := box17503_4_gram687_leftRows.map Grid.ofRows
private theorem box17503_4_gram687_left_eq : splitChild? row17503Orientation.signs box17503_4_gram687_run0 0 0 1 10 (145103347932143) false = box17503_4_gram687_left := by decide +kernel

private def box17503_4_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram687_run0 0 0 1 10 (145103347932143) true).map Grid.toRows)
private def box17503_4_gram687_right : Option (Grid 11) := box17503_4_gram687_rightRows.map Grid.ofRows
private theorem box17503_4_gram687_right_eq : splitChild? row17503Orientation.signs box17503_4_gram687_run0 0 0 1 10 (145103347932143) true = box17503_4_gram687_right := by decide +kernel

private theorem box17503_4_gram688_run : box17503_4_gram687_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram687_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram687_left

private def box17503_4_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram687_left 0 0 8 10 (-42575925275775) false).map Grid.toRows)
private def box17503_4_gram688_left : Option (Grid 11) := box17503_4_gram688_leftRows.map Grid.ofRows
private theorem box17503_4_gram688_left_eq : splitChild? row17503Orientation.signs box17503_4_gram687_left 0 0 8 10 (-42575925275775) false = box17503_4_gram688_left := by decide +kernel

private def box17503_4_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram687_left 0 0 8 10 (-42575925275775) true).map Grid.toRows)
private def box17503_4_gram688_right : Option (Grid 11) := box17503_4_gram688_rightRows.map Grid.ofRows
private theorem box17503_4_gram688_right_eq : splitChild? row17503Orientation.signs box17503_4_gram687_left 0 0 8 10 (-42575925275775) true = box17503_4_gram688_right := by decide +kernel

private theorem box17503_4_gram689_run : box17503_4_gram688_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram688_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram688_left

private def box17503_4_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram688_left 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram689_left : Option (Grid 11) := box17503_4_gram689_leftRows.map Grid.ofRows
private theorem box17503_4_gram689_left_eq : splitChild? row17503Orientation.signs box17503_4_gram688_left 0 0 1 8 (47502543575728) false = box17503_4_gram689_left := by decide +kernel

private def box17503_4_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram688_left 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram689_right : Option (Grid 11) := box17503_4_gram689_rightRows.map Grid.ofRows
private theorem box17503_4_gram689_right_eq : splitChild? row17503Orientation.signs box17503_4_gram688_left 0 0 1 8 (47502543575728) true = box17503_4_gram689_right := by decide +kernel

private def box17503_4_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram689_left.bind (run row17503Orientation.signs 8 0xa81081a787a3a873a041a180a320a081a071a38787a17081a8718731))).map Grid.toRows)
private def box17503_4_gram690_run0 : Option (Grid 11) := box17503_4_gram690_run0Rows.map Grid.ofRows
private theorem box17503_4_gram690_run0_eq : (box17503_4_gram689_left.bind (run row17503Orientation.signs 8 0xa81081a787a3a873a041a180a320a081a071a38787a17081a8718731)) = box17503_4_gram690_run0 := by decide +kernel

private def box17503_4_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram690_run0.bind (run row17503Orientation.signs 6 0xa81081a787a3a873a041a180))).map Grid.toRows)
private def box17503_4_gram690_run8 : Option (Grid 11) := box17503_4_gram690_run8Rows.map Grid.ofRows
private theorem box17503_4_gram690_run8_eq : (box17503_4_gram690_run0.bind (run row17503Orientation.signs 6 0xa81081a787a3a873a041a180)) = box17503_4_gram690_run8 := by decide +kernel

private theorem box17503_4_gram690_run : box17503_4_gram689_left.bind (run row17503Orientation.signs 14 0xa81081a787a3a873a041a180a320a081a071a38787a17081a8718731) = box17503_4_gram690_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa81081a787a3a873a041a180a320a081a071a38787a17081a8718731 box17503_4_gram690_run0_eq (box17503_4_gram690_run8_eq)

def box17503_4_gram690 : Tree 11 := .close 14 0xa81081a787a3a873a041a180a320a081a071a38787a17081a8718731
private theorem box17503_4_gram690_checked : box17503_4_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram689_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram690_run (by decide +kernel)

private def box17503_4_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram689_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_4_gram691_run0 : Option (Grid 11) := box17503_4_gram691_run0Rows.map Grid.ofRows
private theorem box17503_4_gram691_run0_eq : (box17503_4_gram689_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_4_gram691_run0 := by decide +kernel

private theorem box17503_4_gram691_run : box17503_4_gram689_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_4_gram691_run0 :=
  box17503_4_gram691_run0_eq

private def box17503_4_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram691_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram691_left : Option (Grid 11) := box17503_4_gram691_leftRows.map Grid.ofRows
private theorem box17503_4_gram691_left_eq : splitChild? row17503Orientation.signs box17503_4_gram691_run0 0 0 1 10 (119471492268051) false = box17503_4_gram691_left := by decide +kernel

private def box17503_4_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram691_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram691_right : Option (Grid 11) := box17503_4_gram691_rightRows.map Grid.ofRows
private theorem box17503_4_gram691_right_eq : splitChild? row17503Orientation.signs box17503_4_gram691_run0 0 0 1 10 (119471492268051) true = box17503_4_gram691_right := by decide +kernel

private def box17503_4_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram691_left.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_4_gram692_run0 : Option (Grid 11) := box17503_4_gram692_run0Rows.map Grid.ofRows
private theorem box17503_4_gram692_run0_eq : (box17503_4_gram691_left.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_4_gram692_run0 := by decide +kernel

private theorem box17503_4_gram692_run : box17503_4_gram691_left.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_4_gram692_run0 :=
  box17503_4_gram692_run0_eq

def box17503_4_gram692 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_4_gram692_checked : box17503_4_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram691_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram692_run (by decide +kernel)

private def box17503_4_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram691_right.bind (run row17503Orientation.signs 8 0x40314310438184a0904140a1a081a04140314310403143104381408184a1))).map Grid.toRows)
private def box17503_4_gram693_run0 : Option (Grid 11) := box17503_4_gram693_run0Rows.map Grid.ofRows
private theorem box17503_4_gram693_run0_eq : (box17503_4_gram691_right.bind (run row17503Orientation.signs 8 0x40314310438184a0904140a1a081a04140314310403143104381408184a1)) = box17503_4_gram693_run0 := by decide +kernel

private def box17503_4_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram693_run0.bind (run row17503Orientation.signs 7 0x40314310438184a0904140a1a081))).map Grid.toRows)
private def box17503_4_gram693_run8 : Option (Grid 11) := box17503_4_gram693_run8Rows.map Grid.ofRows
private theorem box17503_4_gram693_run8_eq : (box17503_4_gram693_run0.bind (run row17503Orientation.signs 7 0x40314310438184a0904140a1a081)) = box17503_4_gram693_run8 := by decide +kernel

private theorem box17503_4_gram693_run : box17503_4_gram691_right.bind (run row17503Orientation.signs 15 0x40314310438184a0904140a1a081a04140314310403143104381408184a1) = box17503_4_gram693_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x40314310438184a0904140a1a081a04140314310403143104381408184a1 box17503_4_gram693_run0_eq (box17503_4_gram693_run8_eq)

private def box17503_4_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram693_run8 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram693_left : Option (Grid 11) := box17503_4_gram693_leftRows.map Grid.ofRows
private theorem box17503_4_gram693_left_eq : splitChild? row17503Orientation.signs box17503_4_gram693_run8 0 0 8 10 (-68207780939867) false = box17503_4_gram693_left := by decide +kernel

private def box17503_4_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram693_run8 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram693_right : Option (Grid 11) := box17503_4_gram693_rightRows.map Grid.ofRows
private theorem box17503_4_gram693_right_eq : splitChild? row17503Orientation.signs box17503_4_gram693_run8 0 0 8 10 (-68207780939867) true = box17503_4_gram693_right := by decide +kernel

private def box17503_4_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram693_left.bind (run row17503Orientation.signs 8 0x403143104381403184a0431040314310))).map Grid.toRows)
private def box17503_4_gram694_run0 : Option (Grid 11) := box17503_4_gram694_run0Rows.map Grid.ofRows
private theorem box17503_4_gram694_run0_eq : (box17503_4_gram693_left.bind (run row17503Orientation.signs 8 0x403143104381403184a0431040314310)) = box17503_4_gram694_run0 := by decide +kernel

private theorem box17503_4_gram694_run : box17503_4_gram693_left.bind (run row17503Orientation.signs 8 0x403143104381403184a0431040314310) = box17503_4_gram694_run0 :=
  box17503_4_gram694_run0_eq

private def box17503_4_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram694_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram694_left : Option (Grid 11) := box17503_4_gram694_leftRows.map Grid.ofRows
private theorem box17503_4_gram694_left_eq : splitChild? row17503Orientation.signs box17503_4_gram694_run0 0 0 1 8 (72313296189828) false = box17503_4_gram694_left := by decide +kernel

private def box17503_4_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram694_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram694_right : Option (Grid 11) := box17503_4_gram694_rightRows.map Grid.ofRows
private theorem box17503_4_gram694_right_eq : splitChild? row17503Orientation.signs box17503_4_gram694_run0 0 0 1 8 (72313296189828) true = box17503_4_gram694_right := by decide +kernel

private def box17503_4_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram694_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_4_gram695_run0 : Option (Grid 11) := box17503_4_gram695_run0Rows.map Grid.ofRows
private theorem box17503_4_gram695_run0_eq : (box17503_4_gram694_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_4_gram695_run0 := by decide +kernel

private theorem box17503_4_gram695_run : box17503_4_gram694_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_4_gram695_run0 :=
  box17503_4_gram695_run0_eq

def box17503_4_gram695 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_4_gram695_checked : box17503_4_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram694_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram695_run (by decide +kernel)

private def box17503_4_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram694_right.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a04310a21070a84381a0814081803184a0))).map Grid.toRows)
private def box17503_4_gram696_run0 : Option (Grid 11) := box17503_4_gram696_run0Rows.map Grid.ofRows
private theorem box17503_4_gram696_run0_eq : (box17503_4_gram694_right.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a04310a21070a84381a0814081803184a0)) = box17503_4_gram696_run0 := by decide +kernel

private def box17503_4_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram696_run0.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a0))).map Grid.toRows)
private def box17503_4_gram696_run8 : Option (Grid 11) := box17503_4_gram696_run8Rows.map Grid.ofRows
private theorem box17503_4_gram696_run8_eq : (box17503_4_gram696_run0.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a0)) = box17503_4_gram696_run8 := by decide +kernel

private def box17503_4_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram696_run8.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381))).map Grid.toRows)
private def box17503_4_gram696_run16 : Option (Grid 11) := box17503_4_gram696_run16Rows.map Grid.ofRows
private theorem box17503_4_gram696_run16_eq : (box17503_4_gram696_run8.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381)) = box17503_4_gram696_run16 := by decide +kernel

private def box17503_4_gram696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram696_run16.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184))).map Grid.toRows)
private def box17503_4_gram696_run24 : Option (Grid 11) := box17503_4_gram696_run24Rows.map Grid.ofRows
private theorem box17503_4_gram696_run24_eq : (box17503_4_gram696_run16.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184)) = box17503_4_gram696_run24 := by decide +kernel

private def box17503_4_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram696_run24.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1))).map Grid.toRows)
private def box17503_4_gram696_run32 : Option (Grid 11) := box17503_4_gram696_run32Rows.map Grid.ofRows
private theorem box17503_4_gram696_run32_eq : (box17503_4_gram696_run24.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1)) = box17503_4_gram696_run32 := by decide +kernel

private def box17503_4_gram696_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram696_run32.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230))).map Grid.toRows)
private def box17503_4_gram696_run40 : Option (Grid 11) := box17503_4_gram696_run40Rows.map Grid.ofRows
private theorem box17503_4_gram696_run40_eq : (box17503_4_gram696_run32.bind (run row17503Orientation.signs 8 0x809490529231403184a021a0958032707230)) = box17503_4_gram696_run40 := by decide +kernel

private def box17503_4_gram696_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram696_run40.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram696_run48 : Option (Grid 11) := box17503_4_gram696_run48Rows.map Grid.ofRows
private theorem box17503_4_gram696_run48_eq : (box17503_4_gram696_run40.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram696_run48 := by decide +kernel

private theorem box17503_4_gram696_run : box17503_4_gram694_right.bind (run row17503Orientation.signs 49 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a04310a21070a84381a0814081803184a0) = box17503_4_gram696_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a04310a21070a84381a0814081803184a0 box17503_4_gram696_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a0 box17503_4_gram696_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381 box17503_4_gram696_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184 box17503_4_gram696_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1 box17503_4_gram696_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529231403184a021a0958032707230 box17503_4_gram696_run40_eq (box17503_4_gram696_run48_eq))))))

def box17503_4_gram696 : Tree 11 := .close 49 0x809490529231403184a021a0958032707230431070a850a8a08772969384918487a1978143819231403184a0431093849184908487a34381a341403184a043104381403184a0431050a24381403184a021a04310a21070a84381a0814081803184a0
private theorem box17503_4_gram696_checked : box17503_4_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram694_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram696_run (by decide +kernel)

def box17503_4_gram694 : Tree 11 := .split 8 0x403143104381403184a0431040314310 1 8 (72313296189828) box17503_4_gram695 box17503_4_gram696
private theorem box17503_4_gram694_checked : box17503_4_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram693_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram694_run box17503_4_gram694_left_eq box17503_4_gram694_right_eq box17503_4_gram695_checked box17503_4_gram696_checked

private def box17503_4_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram693_right.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4a9814381a0818031403184a081a04310))).map Grid.toRows)
private def box17503_4_gram697_run0 : Option (Grid 11) := box17503_4_gram697_run0Rows.map Grid.ofRows
private theorem box17503_4_gram697_run0_eq : (box17503_4_gram693_right.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4a9814381a0818031403184a081a04310)) = box17503_4_gram697_run0 := by decide +kernel

private def box17503_4_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram697_run0.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4))).map Grid.toRows)
private def box17503_4_gram697_run8 : Option (Grid 11) := box17503_4_gram697_run8Rows.map Grid.ofRows
private theorem box17503_4_gram697_run8_eq : (box17503_4_gram697_run0.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4)) = box17503_4_gram697_run8 := by decide +kernel

private def box17503_4_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram697_run8.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081))).map Grid.toRows)
private def box17503_4_gram697_run16 : Option (Grid 11) := box17503_4_gram697_run16Rows.map Grid.ofRows
private theorem box17503_4_gram697_run16_eq : (box17503_4_gram697_run8.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081)) = box17503_4_gram697_run16 := by decide +kernel

private def box17503_4_gram697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram697_run16.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a8))).map Grid.toRows)
private def box17503_4_gram697_run24 : Option (Grid 11) := box17503_4_gram697_run24Rows.map Grid.ofRows
private theorem box17503_4_gram697_run24_eq : (box17503_4_gram697_run16.bind (run row17503Orientation.signs 8 0x9052908180419231403184a0958021304310321050a8)) = box17503_4_gram697_run24 := by decide +kernel

private def box17503_4_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram697_run24.bind (run row17503Orientation.signs 3 0x905290818041))).map Grid.toRows)
private def box17503_4_gram697_run32 : Option (Grid 11) := box17503_4_gram697_run32Rows.map Grid.ofRows
private theorem box17503_4_gram697_run32_eq : (box17503_4_gram697_run24.bind (run row17503Orientation.signs 3 0x905290818041)) = box17503_4_gram697_run32 := by decide +kernel

private theorem box17503_4_gram697_run : box17503_4_gram693_right.bind (run row17503Orientation.signs 35 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4a9814381a0818031403184a081a04310) = box17503_4_gram697_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4a9814381a0818031403184a081a04310 box17503_4_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4 box17503_4_gram697_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081 box17503_4_gram697_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9052908180419231403184a0958021304310321050a8 box17503_4_gram697_run24_eq (box17503_4_gram697_run32_eq))))

def box17503_4_gram697 : Tree 11 := .close 35 0x9052908180419231403184a0958021304310321050a881a791a49384908487a3a9814381a081a3418041403184a081a021a0431091a4a9814381a0818031403184a081a04310
private theorem box17503_4_gram697_checked : box17503_4_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram693_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram697_run (by decide +kernel)

def box17503_4_gram693 : Tree 11 := .split 15 0x40314310438184a0904140a1a081a04140314310403143104381408184a1 8 10 (-68207780939867) box17503_4_gram694 box17503_4_gram697
private theorem box17503_4_gram693_checked : box17503_4_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram693_run box17503_4_gram693_left_eq box17503_4_gram693_right_eq box17503_4_gram694_checked box17503_4_gram697_checked

def box17503_4_gram691 : Tree 11 := .split 4 0x4031438184a18031 1 10 (119471492268051) box17503_4_gram692 box17503_4_gram693
private theorem box17503_4_gram691_checked : box17503_4_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram689_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram691_run box17503_4_gram691_left_eq box17503_4_gram691_right_eq box17503_4_gram692_checked box17503_4_gram693_checked

def box17503_4_gram689 : Tree 11 := .split 0 0x0 1 8 (47502543575728) box17503_4_gram690 box17503_4_gram691
private theorem box17503_4_gram689_checked : box17503_4_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram688_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram689_run box17503_4_gram689_left_eq box17503_4_gram689_right_eq box17503_4_gram690_checked box17503_4_gram691_checked

private def box17503_4_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram688_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_4_gram698_run0 : Option (Grid 11) := box17503_4_gram698_run0Rows.map Grid.ofRows
private theorem box17503_4_gram698_run0_eq : (box17503_4_gram688_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_4_gram698_run0 := by decide +kernel

private theorem box17503_4_gram698_run : box17503_4_gram688_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_4_gram698_run0 :=
  box17503_4_gram698_run0_eq

private def box17503_4_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram698_run0 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram698_left : Option (Grid 11) := box17503_4_gram698_leftRows.map Grid.ofRows
private theorem box17503_4_gram698_left_eq : splitChild? row17503Orientation.signs box17503_4_gram698_run0 0 0 1 8 (47502543575728) false = box17503_4_gram698_left := by decide +kernel

private def box17503_4_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram698_run0 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram698_right : Option (Grid 11) := box17503_4_gram698_rightRows.map Grid.ofRows
private theorem box17503_4_gram698_right_eq : splitChild? row17503Orientation.signs box17503_4_gram698_run0 0 0 1 8 (47502543575728) true = box17503_4_gram698_right := by decide +kernel

private def box17503_4_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram698_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081))).map Grid.toRows)
private def box17503_4_gram699_run0 : Option (Grid 11) := box17503_4_gram699_run0Rows.map Grid.ofRows
private theorem box17503_4_gram699_run0_eq : (box17503_4_gram698_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081)) = box17503_4_gram699_run0 := by decide +kernel

private theorem box17503_4_gram699_run : box17503_4_gram698_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081) = box17503_4_gram699_run0 :=
  box17503_4_gram699_run0_eq

def box17503_4_gram699 : Tree 11 := .close 6 0x8041403184a040a14381a081
private theorem box17503_4_gram699_checked : box17503_4_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram698_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram699_run (by decide +kernel)

private def box17503_4_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram698_right.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3438140814031a38787a184a143818031))).map Grid.toRows)
private def box17503_4_gram700_run0 : Option (Grid 11) := box17503_4_gram700_run0Rows.map Grid.ofRows
private theorem box17503_4_gram700_run0_eq : (box17503_4_gram698_right.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3438140814031a38787a184a143818031)) = box17503_4_gram700_run0 := by decide +kernel

private def box17503_4_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram700_run0.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3))).map Grid.toRows)
private def box17503_4_gram700_run8 : Option (Grid 11) := box17503_4_gram700_run8Rows.map Grid.ofRows
private theorem box17503_4_gram700_run8_eq : (box17503_4_gram700_run0.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3)) = box17503_4_gram700_run8 := by decide +kernel

private def box17503_4_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram700_run8.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a341a1804381a04184a0a1804310))).map Grid.toRows)
private def box17503_4_gram700_run16 : Option (Grid 11) := box17503_4_gram700_run16Rows.map Grid.ofRows
private theorem box17503_4_gram700_run16_eq : (box17503_4_gram700_run8.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a341a1804381a04184a0a1804310)) = box17503_4_gram700_run16 := by decide +kernel

private def box17503_4_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram700_run16.bind (run row17503Orientation.signs 3 0x81a787a3a873))).map Grid.toRows)
private def box17503_4_gram700_run24 : Option (Grid 11) := box17503_4_gram700_run24Rows.map Grid.ofRows
private theorem box17503_4_gram700_run24_eq : (box17503_4_gram700_run16.bind (run row17503Orientation.signs 3 0x81a787a3a873)) = box17503_4_gram700_run24 := by decide +kernel

private theorem box17503_4_gram700_run : box17503_4_gram698_right.bind (run row17503Orientation.signs 27 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3438140814031a38787a184a143818031) = box17503_4_gram700_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3438140814031a38787a184a143818031 box17503_4_gram700_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3 box17503_4_gram700_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x81a787a3a87387a1a341a1804381a04184a0a1804310 box17503_4_gram700_run16_eq (box17503_4_gram700_run24_eq)))

def box17503_4_gram700 : Tree 11 := .close 27 0x81a787a3a87387a1a341a1804381a04184a0a1804310a38787a3a081a04140314310a38787a3438140814031a38787a184a143818031
private theorem box17503_4_gram700_checked : box17503_4_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram698_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram700_run (by decide +kernel)

def box17503_4_gram698 : Tree 11 := .split 1 0x84a1 1 8 (47502543575728) box17503_4_gram699 box17503_4_gram700
private theorem box17503_4_gram698_checked : box17503_4_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram688_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram698_run box17503_4_gram698_left_eq box17503_4_gram698_right_eq box17503_4_gram699_checked box17503_4_gram700_checked

def box17503_4_gram688 : Tree 11 := .split 0 0x0 8 10 (-42575925275775) box17503_4_gram689 box17503_4_gram698
private theorem box17503_4_gram688_checked : box17503_4_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram687_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram688_run box17503_4_gram688_left_eq box17503_4_gram688_right_eq box17503_4_gram689_checked box17503_4_gram698_checked

private def box17503_4_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram687_right.bind (run row17503Orientation.signs 3 0x431040a1a041))).map Grid.toRows)
private def box17503_4_gram701_run0 : Option (Grid 11) := box17503_4_gram701_run0Rows.map Grid.ofRows
private theorem box17503_4_gram701_run0_eq : (box17503_4_gram687_right.bind (run row17503Orientation.signs 3 0x431040a1a041)) = box17503_4_gram701_run0 := by decide +kernel

private theorem box17503_4_gram701_run : box17503_4_gram687_right.bind (run row17503Orientation.signs 3 0x431040a1a041) = box17503_4_gram701_run0 :=
  box17503_4_gram701_run0_eq

private def box17503_4_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram701_run0 0 0 8 10 (-42575925275775) false).map Grid.toRows)
private def box17503_4_gram701_left : Option (Grid 11) := box17503_4_gram701_leftRows.map Grid.ofRows
private theorem box17503_4_gram701_left_eq : splitChild? row17503Orientation.signs box17503_4_gram701_run0 0 0 8 10 (-42575925275775) false = box17503_4_gram701_left := by decide +kernel

private def box17503_4_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram701_run0 0 0 8 10 (-42575925275775) true).map Grid.toRows)
private def box17503_4_gram701_right : Option (Grid 11) := box17503_4_gram701_rightRows.map Grid.ofRows
private theorem box17503_4_gram701_right_eq : splitChild? row17503Orientation.signs box17503_4_gram701_run0 0 0 8 10 (-42575925275775) true = box17503_4_gram701_right := by decide +kernel

private theorem box17503_4_gram702_run : box17503_4_gram701_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram701_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram701_left

private def box17503_4_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram701_left 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram702_left : Option (Grid 11) := box17503_4_gram702_leftRows.map Grid.ofRows
private theorem box17503_4_gram702_left_eq : splitChild? row17503Orientation.signs box17503_4_gram701_left 0 0 1 8 (47502543575728) false = box17503_4_gram702_left := by decide +kernel

private def box17503_4_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram701_left 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram702_right : Option (Grid 11) := box17503_4_gram702_rightRows.map Grid.ofRows
private theorem box17503_4_gram702_right_eq : splitChild? row17503Orientation.signs box17503_4_gram701_left 0 0 1 8 (47502543575728) true = box17503_4_gram702_right := by decide +kernel

private def box17503_4_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram702_left.bind (run row17503Orientation.signs 8 0xa830a810a31080a4a084a08184314310a04340314310403143104381403184a14381))).map Grid.toRows)
private def box17503_4_gram703_run0 : Option (Grid 11) := box17503_4_gram703_run0Rows.map Grid.ofRows
private theorem box17503_4_gram703_run0_eq : (box17503_4_gram702_left.bind (run row17503Orientation.signs 8 0xa830a810a31080a4a084a08184314310a04340314310403143104381403184a14381)) = box17503_4_gram703_run0 := by decide +kernel

private def box17503_4_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram703_run0.bind (run row17503Orientation.signs 8 0xa830a810a31080a4a084a08184314310a043))).map Grid.toRows)
private def box17503_4_gram703_run8 : Option (Grid 11) := box17503_4_gram703_run8Rows.map Grid.ofRows
private theorem box17503_4_gram703_run8_eq : (box17503_4_gram703_run0.bind (run row17503Orientation.signs 8 0xa830a810a31080a4a084a08184314310a043)) = box17503_4_gram703_run8 := by decide +kernel

private def box17503_4_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram703_run8.bind (run row17503Orientation.signs 1 0xa830))).map Grid.toRows)
private def box17503_4_gram703_run16 : Option (Grid 11) := box17503_4_gram703_run16Rows.map Grid.ofRows
private theorem box17503_4_gram703_run16_eq : (box17503_4_gram703_run8.bind (run row17503Orientation.signs 1 0xa830)) = box17503_4_gram703_run16 := by decide +kernel

private theorem box17503_4_gram703_run : box17503_4_gram702_left.bind (run row17503Orientation.signs 17 0xa830a810a31080a4a084a08184314310a04340314310403143104381403184a14381) = box17503_4_gram703_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa830a810a31080a4a084a08184314310a04340314310403143104381403184a14381 box17503_4_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa830a810a31080a4a084a08184314310a043 box17503_4_gram703_run8_eq (box17503_4_gram703_run16_eq))

def box17503_4_gram703 : Tree 11 := .close 17 0xa830a810a31080a4a084a08184314310a04340314310403143104381403184a14381
private theorem box17503_4_gram703_checked : box17503_4_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram702_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram703_run (by decide +kernel)

private def box17503_4_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram702_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram704_run0 : Option (Grid 11) := box17503_4_gram704_run0Rows.map Grid.ofRows
private theorem box17503_4_gram704_run0_eq : (box17503_4_gram702_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram704_run0 := by decide +kernel

private theorem box17503_4_gram704_run : box17503_4_gram702_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram704_run0 :=
  box17503_4_gram704_run0_eq

private def box17503_4_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram704_run0 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram704_left : Option (Grid 11) := box17503_4_gram704_leftRows.map Grid.ofRows
private theorem box17503_4_gram704_left_eq : splitChild? row17503Orientation.signs box17503_4_gram704_run0 0 0 1 10 (170735203596235) false = box17503_4_gram704_left := by decide +kernel

private def box17503_4_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram704_run0 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram704_right : Option (Grid 11) := box17503_4_gram704_rightRows.map Grid.ofRows
private theorem box17503_4_gram704_right_eq : splitChild? row17503Orientation.signs box17503_4_gram704_run0 0 0 1 10 (170735203596235) true = box17503_4_gram704_right := by decide +kernel

private theorem box17503_4_gram705_run : box17503_4_gram704_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram704_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram704_left

private def box17503_4_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram704_left 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram705_left : Option (Grid 11) := box17503_4_gram705_leftRows.map Grid.ofRows
private theorem box17503_4_gram705_left_eq : splitChild? row17503Orientation.signs box17503_4_gram704_left 0 0 8 10 (-68207780939867) false = box17503_4_gram705_left := by decide +kernel

private def box17503_4_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram704_left 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram705_right : Option (Grid 11) := box17503_4_gram705_rightRows.map Grid.ofRows
private theorem box17503_4_gram705_right_eq : splitChild? row17503Orientation.signs box17503_4_gram704_left 0 0 8 10 (-68207780939867) true = box17503_4_gram705_right := by decide +kernel

private theorem box17503_4_gram706_run : box17503_4_gram705_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram705_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram705_left

private def box17503_4_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram705_left 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram706_left : Option (Grid 11) := box17503_4_gram706_leftRows.map Grid.ofRows
private theorem box17503_4_gram706_left_eq : splitChild? row17503Orientation.signs box17503_4_gram705_left 0 0 1 8 (72313296189828) false = box17503_4_gram706_left := by decide +kernel

private def box17503_4_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram705_left 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram706_right : Option (Grid 11) := box17503_4_gram706_rightRows.map Grid.ofRows
private theorem box17503_4_gram706_right_eq : splitChild? row17503Orientation.signs box17503_4_gram705_left 0 0 1 8 (72313296189828) true = box17503_4_gram706_right := by decide +kernel

private def box17503_4_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram706_left.bind (run row17503Orientation.signs 8 0x932132a021a021a8a285938491844381a04184a082a0a180a250a310431050a840a1a0818031))).map Grid.toRows)
private def box17503_4_gram707_run0 : Option (Grid 11) := box17503_4_gram707_run0Rows.map Grid.ofRows
private theorem box17503_4_gram707_run0_eq : (box17503_4_gram706_left.bind (run row17503Orientation.signs 8 0x932132a021a021a8a285938491844381a04184a082a0a180a250a310431050a840a1a0818031)) = box17503_4_gram707_run0 := by decide +kernel

private def box17503_4_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram707_run0.bind (run row17503Orientation.signs 8 0x932132a021a021a8a285938491844381a04184a082a0))).map Grid.toRows)
private def box17503_4_gram707_run8 : Option (Grid 11) := box17503_4_gram707_run8Rows.map Grid.ofRows
private theorem box17503_4_gram707_run8_eq : (box17503_4_gram707_run0.bind (run row17503Orientation.signs 8 0x932132a021a021a8a285938491844381a04184a082a0)) = box17503_4_gram707_run8 := by decide +kernel

private def box17503_4_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram707_run8.bind (run row17503Orientation.signs 3 0x932132a021a0))).map Grid.toRows)
private def box17503_4_gram707_run16 : Option (Grid 11) := box17503_4_gram707_run16Rows.map Grid.ofRows
private theorem box17503_4_gram707_run16_eq : (box17503_4_gram707_run8.bind (run row17503Orientation.signs 3 0x932132a021a0)) = box17503_4_gram707_run16 := by decide +kernel

private theorem box17503_4_gram707_run : box17503_4_gram706_left.bind (run row17503Orientation.signs 19 0x932132a021a021a8a285938491844381a04184a082a0a180a250a310431050a840a1a0818031) = box17503_4_gram707_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x932132a021a021a8a285938491844381a04184a082a0a180a250a310431050a840a1a0818031 box17503_4_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x932132a021a021a8a285938491844381a04184a082a0 box17503_4_gram707_run8_eq (box17503_4_gram707_run16_eq))

def box17503_4_gram707 : Tree 11 := .close 19 0x932132a021a021a8a285938491844381a04184a082a0a180a250a310431050a840a1a0818031
private theorem box17503_4_gram707_checked : box17503_4_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram706_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram707_run (by decide +kernel)

private def box17503_4_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram706_right.bind (run row17503Orientation.signs 8 0x438191849084906260524081904184a050a891a440a1a0818031))).map Grid.toRows)
private def box17503_4_gram708_run0 : Option (Grid 11) := box17503_4_gram708_run0Rows.map Grid.ofRows
private theorem box17503_4_gram708_run0_eq : (box17503_4_gram706_right.bind (run row17503Orientation.signs 8 0x438191849084906260524081904184a050a891a440a1a0818031)) = box17503_4_gram708_run0 := by decide +kernel

private def box17503_4_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram708_run0.bind (run row17503Orientation.signs 5 0x43819184908490626052))).map Grid.toRows)
private def box17503_4_gram708_run8 : Option (Grid 11) := box17503_4_gram708_run8Rows.map Grid.ofRows
private theorem box17503_4_gram708_run8_eq : (box17503_4_gram708_run0.bind (run row17503Orientation.signs 5 0x43819184908490626052)) = box17503_4_gram708_run8 := by decide +kernel

private theorem box17503_4_gram708_run : box17503_4_gram706_right.bind (run row17503Orientation.signs 13 0x438191849084906260524081904184a050a891a440a1a0818031) = box17503_4_gram708_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x438191849084906260524081904184a050a891a440a1a0818031 box17503_4_gram708_run0_eq (box17503_4_gram708_run8_eq)

private def box17503_4_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram708_run8 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram708_left : Option (Grid 11) := box17503_4_gram708_leftRows.map Grid.ofRows
private theorem box17503_4_gram708_left_eq : splitChild? row17503Orientation.signs box17503_4_gram708_run8 0 0 1 10 (157919275764189) false = box17503_4_gram708_left := by decide +kernel

private def box17503_4_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram708_run8 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram708_right : Option (Grid 11) := box17503_4_gram708_rightRows.map Grid.ofRows
private theorem box17503_4_gram708_right_eq : splitChild? row17503Orientation.signs box17503_4_gram708_run8 0 0 1 10 (157919275764189) true = box17503_4_gram708_right := by decide +kernel

private def box17503_4_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram708_left.bind (run row17503Orientation.signs 8 0x91329381932132a021a0a285918484a082a0a250a310a081))).map Grid.toRows)
private def box17503_4_gram709_run0 : Option (Grid 11) := box17503_4_gram709_run0Rows.map Grid.ofRows
private theorem box17503_4_gram709_run0_eq : (box17503_4_gram708_left.bind (run row17503Orientation.signs 8 0x91329381932132a021a0a285918484a082a0a250a310a081)) = box17503_4_gram709_run0 := by decide +kernel

private def box17503_4_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram709_run0.bind (run row17503Orientation.signs 4 0x91329381932132a0))).map Grid.toRows)
private def box17503_4_gram709_run8 : Option (Grid 11) := box17503_4_gram709_run8Rows.map Grid.ofRows
private theorem box17503_4_gram709_run8_eq : (box17503_4_gram709_run0.bind (run row17503Orientation.signs 4 0x91329381932132a0)) = box17503_4_gram709_run8 := by decide +kernel

private theorem box17503_4_gram709_run : box17503_4_gram708_left.bind (run row17503Orientation.signs 12 0x91329381932132a021a0a285918484a082a0a250a310a081) = box17503_4_gram709_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91329381932132a021a0a285918484a082a0a250a310a081 box17503_4_gram709_run0_eq (box17503_4_gram709_run8_eq)

def box17503_4_gram709 : Tree 11 := .close 12 0x91329381932132a021a0a285918484a082a0a250a310a081
private theorem box17503_4_gram709_checked : box17503_4_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram709_run (by decide +kernel)

private def box17503_4_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram708_right.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184a981938143819081a041403184a04310))).map Grid.toRows)
private def box17503_4_gram710_run0 : Option (Grid 11) := box17503_4_gram710_run0Rows.map Grid.ofRows
private theorem box17503_4_gram710_run0_eq : (box17503_4_gram708_right.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184a981938143819081a041403184a04310)) = box17503_4_gram710_run0 := by decide +kernel

private def box17503_4_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram710_run0.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184))).map Grid.toRows)
private def box17503_4_gram710_run8 : Option (Grid 11) := box17503_4_gram710_run8Rows.map Grid.ofRows
private theorem box17503_4_gram710_run8_eq : (box17503_4_gram710_run0.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184)) = box17503_4_gram710_run8 := by decide +kernel

private def box17503_4_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram710_run8.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a0))).map Grid.toRows)
private def box17503_4_gram710_run16 : Option (Grid 11) := box17503_4_gram710_run16Rows.map Grid.ofRows
private theorem box17503_4_gram710_run16_eq : (box17503_4_gram710_run8.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a0)) = box17503_4_gram710_run16 := by decide +kernel

private def box17503_4_gram710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram710_run16.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a2859285))).map Grid.toRows)
private def box17503_4_gram710_run24 : Option (Grid 11) := box17503_4_gram710_run24Rows.map Grid.ofRows
private theorem box17503_4_gram710_run24_eq : (box17503_4_gram710_run16.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a92021a92198a2859285)) = box17503_4_gram710_run24 := by decide +kernel

private def box17503_4_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram710_run24.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_4_gram710_run32 : Option (Grid 11) := box17503_4_gram710_run32Rows.map Grid.ofRows
private theorem box17503_4_gram710_run32_eq : (box17503_4_gram710_run24.bind (run row17503Orientation.signs 1 0xa921)) = box17503_4_gram710_run32 := by decide +kernel

private theorem box17503_4_gram710_run : box17503_4_gram708_right.bind (run row17503Orientation.signs 33 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184a981938143819081a041403184a04310) = box17503_4_gram710_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184a981938143819081a041403184a04310 box17503_4_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184 box17503_4_gram710_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a0 box17503_4_gram710_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa92191a021a0a940a92021a92198a2859285 box17503_4_gram710_run24_eq (box17503_4_gram710_run32_eq))))

def box17503_4_gram710 : Tree 11 := .close 33 0xa92191a021a0a940a92021a92198a28592859184a9439062605290819231403184a082a032a09580a250a310431050a89184a981938143819081a041403184a04310
private theorem box17503_4_gram710_checked : box17503_4_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram708_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram710_run (by decide +kernel)

def box17503_4_gram708 : Tree 11 := .split 13 0x438191849084906260524081904184a050a891a440a1a0818031 1 10 (157919275764189) box17503_4_gram709 box17503_4_gram710
private theorem box17503_4_gram708_checked : box17503_4_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram706_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram708_run box17503_4_gram708_left_eq box17503_4_gram708_right_eq box17503_4_gram709_checked box17503_4_gram710_checked

def box17503_4_gram706 : Tree 11 := .split 0 0x0 1 8 (72313296189828) box17503_4_gram707 box17503_4_gram708
private theorem box17503_4_gram706_checked : box17503_4_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram705_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram706_run box17503_4_gram706_left_eq box17503_4_gram706_right_eq box17503_4_gram707_checked box17503_4_gram708_checked

private def box17503_4_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram705_right.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a285938491849084438184a082a081a0a250a310431050a890a440a1a081))).map Grid.toRows)
private def box17503_4_gram711_run0 : Option (Grid 11) := box17503_4_gram711_run0Rows.map Grid.ofRows
private theorem box17503_4_gram711_run0_eq : (box17503_4_gram705_right.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a285938491849084438184a082a081a0a250a310431050a890a440a1a081)) = box17503_4_gram711_run0 := by decide +kernel

private def box17503_4_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram711_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a285938491849084438184a082a0))).map Grid.toRows)
private def box17503_4_gram711_run8 : Option (Grid 11) := box17503_4_gram711_run8Rows.map Grid.ofRows
private theorem box17503_4_gram711_run8_eq : (box17503_4_gram711_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a285938491849084438184a082a0)) = box17503_4_gram711_run8 := by decide +kernel

private def box17503_4_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram711_run8.bind (run row17503Orientation.signs 7 0x8094905280419231403132a021a0))).map Grid.toRows)
private def box17503_4_gram711_run16 : Option (Grid 11) := box17503_4_gram711_run16Rows.map Grid.ofRows
private theorem box17503_4_gram711_run16_eq : (box17503_4_gram711_run8.bind (run row17503Orientation.signs 7 0x8094905280419231403132a021a0)) = box17503_4_gram711_run16 := by decide +kernel

private theorem box17503_4_gram711_run : box17503_4_gram705_right.bind (run row17503Orientation.signs 23 0x8094905280419231403132a021a09580a285938491849084438184a082a081a0a250a310431050a890a440a1a081) = box17503_4_gram711_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905280419231403132a021a09580a285938491849084438184a082a081a0a250a310431050a890a440a1a081 box17503_4_gram711_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905280419231403132a021a09580a285938491849084438184a082a0 box17503_4_gram711_run8_eq (box17503_4_gram711_run16_eq))

def box17503_4_gram711 : Tree 11 := .close 23 0x8094905280419231403132a021a09580a285938491849084438184a082a081a0a250a310431050a890a440a1a081
private theorem box17503_4_gram711_checked : box17503_4_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram705_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram711_run (by decide +kernel)

def box17503_4_gram705 : Tree 11 := .split 0 0x0 8 10 (-68207780939867) box17503_4_gram706 box17503_4_gram711
private theorem box17503_4_gram705_checked : box17503_4_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram704_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram705_run box17503_4_gram705_left_eq box17503_4_gram705_right_eq box17503_4_gram706_checked box17503_4_gram711_checked

private def box17503_4_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram704_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_4_gram712_run0 : Option (Grid 11) := box17503_4_gram712_run0Rows.map Grid.ofRows
private theorem box17503_4_gram712_run0_eq : (box17503_4_gram704_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram712_run0 := by decide +kernel

private theorem box17503_4_gram712_run : box17503_4_gram704_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram712_run0 :=
  box17503_4_gram712_run0_eq

private def box17503_4_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram712_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram712_left : Option (Grid 11) := box17503_4_gram712_leftRows.map Grid.ofRows
private theorem box17503_4_gram712_left_eq : splitChild? row17503Orientation.signs box17503_4_gram712_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram712_left := by decide +kernel

private def box17503_4_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram712_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram712_right : Option (Grid 11) := box17503_4_gram712_rightRows.map Grid.ofRows
private theorem box17503_4_gram712_right_eq : splitChild? row17503Orientation.signs box17503_4_gram712_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram712_right := by decide +kernel

private theorem box17503_4_gram713_run : box17503_4_gram712_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram712_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram712_left

private def box17503_4_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram712_left 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram713_left : Option (Grid 11) := box17503_4_gram713_leftRows.map Grid.ofRows
private theorem box17503_4_gram713_left_eq : splitChild? row17503Orientation.signs box17503_4_gram712_left 0 0 1 8 (72313296189828) false = box17503_4_gram713_left := by decide +kernel

private def box17503_4_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram712_left 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram713_right : Option (Grid 11) := box17503_4_gram713_rightRows.map Grid.ofRows
private theorem box17503_4_gram713_right_eq : splitChild? row17503Orientation.signs box17503_4_gram712_left 0 0 1 8 (72313296189828) true = box17503_4_gram713_right := by decide +kernel

private def box17503_4_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram713_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250a310431050a891a440a1a0818031))).map Grid.toRows)
private def box17503_4_gram714_run0 : Option (Grid 11) := box17503_4_gram714_run0Rows.map Grid.ofRows
private theorem box17503_4_gram714_run0_eq : (box17503_4_gram713_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250a310431050a891a440a1a0818031)) = box17503_4_gram714_run0 := by decide +kernel

private def box17503_4_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram714_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0))).map Grid.toRows)
private def box17503_4_gram714_run8 : Option (Grid 11) := box17503_4_gram714_run8Rows.map Grid.ofRows
private theorem box17503_4_gram714_run8_eq : (box17503_4_gram714_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0)) = box17503_4_gram714_run8 := by decide +kernel

private def box17503_4_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram714_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285))).map Grid.toRows)
private def box17503_4_gram714_run16 : Option (Grid 11) := box17503_4_gram714_run16Rows.map Grid.ofRows
private theorem box17503_4_gram714_run16_eq : (box17503_4_gram714_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285)) = box17503_4_gram714_run16 := by decide +kernel

private def box17503_4_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram714_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_4_gram714_run24 : Option (Grid 11) := box17503_4_gram714_run24Rows.map Grid.ofRows
private theorem box17503_4_gram714_run24_eq : (box17503_4_gram714_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_4_gram714_run24 := by decide +kernel

private theorem box17503_4_gram714_run : box17503_4_gram713_left.bind (run row17503Orientation.signs 25 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250a310431050a891a440a1a0818031) = box17503_4_gram714_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250a310431050a891a440a1a0818031 box17503_4_gram714_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0 box17503_4_gram714_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292819081923182a032a021a09580a285 box17503_4_gram714_run16_eq (box17503_4_gram714_run24_eq)))

def box17503_4_gram714 : Tree 11 := .close 25 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0a250a310431050a891a440a1a0818031
private theorem box17503_4_gram714_checked : box17503_4_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram713_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram714_run (by decide +kernel)

private def box17503_4_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram713_right.bind (run row17503Orientation.signs 8 0x53a8a285605254a082a0a250a31050a8a08140818031))).map Grid.toRows)
private def box17503_4_gram715_run0 : Option (Grid 11) := box17503_4_gram715_run0Rows.map Grid.ofRows
private theorem box17503_4_gram715_run0_eq : (box17503_4_gram713_right.bind (run row17503Orientation.signs 8 0x53a8a285605254a082a0a250a31050a8a08140818031)) = box17503_4_gram715_run0 := by decide +kernel

private def box17503_4_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram715_run0.bind (run row17503Orientation.signs 3 0x53a8a2856052))).map Grid.toRows)
private def box17503_4_gram715_run8 : Option (Grid 11) := box17503_4_gram715_run8Rows.map Grid.ofRows
private theorem box17503_4_gram715_run8_eq : (box17503_4_gram715_run0.bind (run row17503Orientation.signs 3 0x53a8a2856052)) = box17503_4_gram715_run8 := by decide +kernel

private theorem box17503_4_gram715_run : box17503_4_gram713_right.bind (run row17503Orientation.signs 11 0x53a8a285605254a082a0a250a31050a8a08140818031) = box17503_4_gram715_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a285605254a082a0a250a31050a8a08140818031 box17503_4_gram715_run0_eq (box17503_4_gram715_run8_eq)

private def box17503_4_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram715_run8 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram715_left : Option (Grid 11) := box17503_4_gram715_leftRows.map Grid.ofRows
private theorem box17503_4_gram715_left_eq : splitChild? row17503Orientation.signs box17503_4_gram715_run8 0 0 1 10 (183551131428281) false = box17503_4_gram715_left := by decide +kernel

private def box17503_4_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram715_run8 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram715_right : Option (Grid 11) := box17503_4_gram715_rightRows.map Grid.ofRows
private theorem box17503_4_gram715_right_eq : splitChild? row17503Orientation.signs box17503_4_gram715_run8 0 0 1 10 (183551131428281) true = box17503_4_gram715_right := by decide +kernel

private def box17503_4_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram715_left.bind (run row17503Orientation.signs 8 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a054a082a042a04310918484a140a1a081))).map Grid.toRows)
private def box17503_4_gram716_run0 : Option (Grid 11) := box17503_4_gram716_run0Rows.map Grid.ofRows
private theorem box17503_4_gram716_run0_eq : (box17503_4_gram715_left.bind (run row17503Orientation.signs 8 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a054a082a042a04310918484a140a1a081)) = box17503_4_gram716_run0 := by decide +kernel

private def box17503_4_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram716_run0.bind (run row17503Orientation.signs 8 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a0))).map Grid.toRows)
private def box17503_4_gram716_run8 : Option (Grid 11) := box17503_4_gram716_run8Rows.map Grid.ofRows
private theorem box17503_4_gram716_run8_eq : (box17503_4_gram716_run0.bind (run row17503Orientation.signs 8 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a0)) = box17503_4_gram716_run8 := by decide +kernel

private def box17503_4_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram716_run8.bind (run row17503Orientation.signs 8 0xa0929052a042904242a192819081923121a0a9809580324042982198a285))).map Grid.toRows)
private def box17503_4_gram716_run16 : Option (Grid 11) := box17503_4_gram716_run16Rows.map Grid.ofRows
private theorem box17503_4_gram716_run16_eq : (box17503_4_gram716_run8.bind (run row17503Orientation.signs 8 0xa0929052a042904242a192819081923121a0a9809580324042982198a285)) = box17503_4_gram716_run16 := by decide +kernel

private def box17503_4_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram716_run16.bind (run row17503Orientation.signs 7 0xa0929052a042904242a192819081))).map Grid.toRows)
private def box17503_4_gram716_run24 : Option (Grid 11) := box17503_4_gram716_run24Rows.map Grid.ofRows
private theorem box17503_4_gram716_run24_eq : (box17503_4_gram716_run16.bind (run row17503Orientation.signs 7 0xa0929052a042904242a192819081)) = box17503_4_gram716_run24 := by decide +kernel

private theorem box17503_4_gram716_run : box17503_4_gram715_left.bind (run row17503Orientation.signs 31 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a054a082a042a04310918484a140a1a081) = box17503_4_gram716_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a054a082a042a04310918484a140a1a081 box17503_4_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a0 box17503_4_gram716_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa0929052a042904242a192819081923121a0a9809580324042982198a285 box17503_4_gram716_run16_eq (box17503_4_gram716_run24_eq)))

def box17503_4_gram716 : Tree 11 := .close 31 0xa0929052a042904242a192819081923121a0a9809580324042982198a285928591849084954393814381904184a054a082a042a04310918484a140a1a081
private theorem box17503_4_gram716_checked : box17503_4_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram715_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram716_run (by decide +kernel)

private def box17503_4_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram715_right.bind (run row17503Orientation.signs 8 0x91a4a98064203210904142a021a0a28591a454a3438184a082a0a310431053a840a1a041a310))).map Grid.toRows)
private def box17503_4_gram717_run0 : Option (Grid 11) := box17503_4_gram717_run0Rows.map Grid.ofRows
private theorem box17503_4_gram717_run0_eq : (box17503_4_gram715_right.bind (run row17503Orientation.signs 8 0x91a4a98064203210904142a021a0a28591a454a3438184a082a0a310431053a840a1a041a310)) = box17503_4_gram717_run0 := by decide +kernel

private def box17503_4_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram717_run0.bind (run row17503Orientation.signs 8 0x91a4a98064203210904142a021a0a28591a454a34381))).map Grid.toRows)
private def box17503_4_gram717_run8 : Option (Grid 11) := box17503_4_gram717_run8Rows.map Grid.ofRows
private theorem box17503_4_gram717_run8_eq : (box17503_4_gram717_run0.bind (run row17503Orientation.signs 8 0x91a4a98064203210904142a021a0a28591a454a34381)) = box17503_4_gram717_run8 := by decide +kernel

private def box17503_4_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram717_run8.bind (run row17503Orientation.signs 3 0x91a4a9806420))).map Grid.toRows)
private def box17503_4_gram717_run16 : Option (Grid 11) := box17503_4_gram717_run16Rows.map Grid.ofRows
private theorem box17503_4_gram717_run16_eq : (box17503_4_gram717_run8.bind (run row17503Orientation.signs 3 0x91a4a9806420)) = box17503_4_gram717_run16 := by decide +kernel

private theorem box17503_4_gram717_run : box17503_4_gram715_right.bind (run row17503Orientation.signs 19 0x91a4a98064203210904142a021a0a28591a454a3438184a082a0a310431053a840a1a041a310) = box17503_4_gram717_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a4a98064203210904142a021a0a28591a454a3438184a082a0a310431053a840a1a041a310 box17503_4_gram717_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4a98064203210904142a021a0a28591a454a34381 box17503_4_gram717_run8_eq (box17503_4_gram717_run16_eq))

private def box17503_4_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram717_run16 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram717_left : Option (Grid 11) := box17503_4_gram717_leftRows.map Grid.ofRows
private theorem box17503_4_gram717_left_eq : splitChild? row17503Orientation.signs box17503_4_gram717_run16 0 0 8 10 (-81023708771913) false = box17503_4_gram717_left := by decide +kernel

private def box17503_4_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram717_run16 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram717_right : Option (Grid 11) := box17503_4_gram717_rightRows.map Grid.ofRows
private theorem box17503_4_gram717_right_eq : splitChild? row17503Orientation.signs box17503_4_gram717_run16 0 0 8 10 (-81023708771913) true = box17503_4_gram717_right := by decide +kernel

private def box17503_4_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram717_left.bind (run row17503Orientation.signs 8 0xa194918393a2a9803240a9204296a28592859543906293819081904153a882a5928591849543938184a0))).map Grid.toRows)
private def box17503_4_gram718_run0 : Option (Grid 11) := box17503_4_gram718_run0Rows.map Grid.ofRows
private theorem box17503_4_gram718_run0_eq : (box17503_4_gram717_left.bind (run row17503Orientation.signs 8 0xa194918393a2a9803240a9204296a28592859543906293819081904153a882a5928591849543938184a0)) = box17503_4_gram718_run0 := by decide +kernel

private def box17503_4_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram718_run0.bind (run row17503Orientation.signs 8 0xa194918393a2a9803240a9204296a28592859543906293819081))).map Grid.toRows)
private def box17503_4_gram718_run8 : Option (Grid 11) := box17503_4_gram718_run8Rows.map Grid.ofRows
private theorem box17503_4_gram718_run8_eq : (box17503_4_gram718_run0.bind (run row17503Orientation.signs 8 0xa194918393a2a9803240a9204296a28592859543906293819081)) = box17503_4_gram718_run8 := by decide +kernel

private def box17503_4_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram718_run8.bind (run row17503Orientation.signs 5 0xa194918393a2a9803240))).map Grid.toRows)
private def box17503_4_gram718_run16 : Option (Grid 11) := box17503_4_gram718_run16Rows.map Grid.ofRows
private theorem box17503_4_gram718_run16_eq : (box17503_4_gram718_run8.bind (run row17503Orientation.signs 5 0xa194918393a2a9803240)) = box17503_4_gram718_run16 := by decide +kernel

private theorem box17503_4_gram718_run : box17503_4_gram717_left.bind (run row17503Orientation.signs 21 0xa194918393a2a9803240a9204296a28592859543906293819081904153a882a5928591849543938184a0) = box17503_4_gram718_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa194918393a2a9803240a9204296a28592859543906293819081904153a882a5928591849543938184a0 box17503_4_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa194918393a2a9803240a9204296a28592859543906293819081 box17503_4_gram718_run8_eq (box17503_4_gram718_run16_eq))

def box17503_4_gram718 : Tree 11 := .close 21 0xa194918393a2a9803240a9204296a28592859543906293819081904153a882a5928591849543938184a0
private theorem box17503_4_gram718_checked : box17503_4_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram717_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram718_run (by decide +kernel)

private def box17503_4_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram717_right.bind (run row17503Orientation.signs 8 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184954384a140a193814381a08184a082a0))).map Grid.toRows)
private def box17503_4_gram719_run0 : Option (Grid 11) := box17503_4_gram719_run0Rows.map Grid.ofRows
private theorem box17503_4_gram719_run0_eq : (box17503_4_gram717_right.bind (run row17503Orientation.signs 8 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184954384a140a193814381a08184a082a0)) = box17503_4_gram719_run0 := by decide +kernel

private def box17503_4_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram719_run0.bind (run row17503Orientation.signs 8 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184))).map Grid.toRows)
private def box17503_4_gram719_run8 : Option (Grid 11) := box17503_4_gram719_run8Rows.map Grid.ofRows
private theorem box17503_4_gram719_run8_eq : (box17503_4_gram719_run0.bind (run row17503Orientation.signs 8 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184)) = box17503_4_gram719_run8 := by decide +kernel

private def box17503_4_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram719_run8.bind (run row17503Orientation.signs 8 0x219891a4829492a3a943a932a9819381438184a0))).map Grid.toRows)
private def box17503_4_gram719_run16 : Option (Grid 11) := box17503_4_gram719_run16Rows.map Grid.ofRows
private theorem box17503_4_gram719_run16_eq : (box17503_4_gram719_run8.bind (run row17503Orientation.signs 8 0x219891a4829492a3a943a932a9819381438184a0)) = box17503_4_gram719_run16 := by decide +kernel

private def box17503_4_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram719_run16.bind (run row17503Orientation.signs 2 0x219891a4))).map Grid.toRows)
private def box17503_4_gram719_run24 : Option (Grid 11) := box17503_4_gram719_run24Rows.map Grid.ofRows
private theorem box17503_4_gram719_run24_eq : (box17503_4_gram719_run16.bind (run row17503Orientation.signs 2 0x219891a4)) = box17503_4_gram719_run24 := by decide +kernel

private theorem box17503_4_gram719_run : box17503_4_gram717_right.bind (run row17503Orientation.signs 26 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184954384a140a193814381a08184a082a0) = box17503_4_gram719_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184954384a140a193814381a08184a082a0 box17503_4_gram719_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184 box17503_4_gram719_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x219891a4829492a3a943a932a9819381438184a0 box17503_4_gram719_run16_eq (box17503_4_gram719_run24_eq)))

def box17503_4_gram719 : Tree 11 := .close 26 0x219891a4829492a3a943a932a9819381438184a042a021a03240a3104296a28592859184954384a140a193814381a08184a082a0
private theorem box17503_4_gram719_checked : box17503_4_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram717_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram719_run (by decide +kernel)

def box17503_4_gram717 : Tree 11 := .split 19 0x91a4a98064203210904142a021a0a28591a454a3438184a082a0a310431053a840a1a041a310 8 10 (-81023708771913) box17503_4_gram718 box17503_4_gram719
private theorem box17503_4_gram717_checked : box17503_4_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram715_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram717_run box17503_4_gram717_left_eq box17503_4_gram717_right_eq box17503_4_gram718_checked box17503_4_gram719_checked

def box17503_4_gram715 : Tree 11 := .split 11 0x53a8a285605254a082a0a250a31050a8a08140818031 1 10 (183551131428281) box17503_4_gram716 box17503_4_gram717
private theorem box17503_4_gram715_checked : box17503_4_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram713_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram715_run box17503_4_gram715_left_eq box17503_4_gram715_right_eq box17503_4_gram716_checked box17503_4_gram717_checked

def box17503_4_gram713 : Tree 11 := .split 0 0x0 1 8 (72313296189828) box17503_4_gram714 box17503_4_gram715
private theorem box17503_4_gram713_checked : box17503_4_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram712_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram713_run box17503_4_gram713_left_eq box17503_4_gram713_right_eq box17503_4_gram714_checked box17503_4_gram715_checked

private def box17503_4_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram712_right.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a28593819081904140319184438184a082a0a250a310431050a840a1a081))).map Grid.toRows)
private def box17503_4_gram720_run0 : Option (Grid 11) := box17503_4_gram720_run0Rows.map Grid.ofRows
private theorem box17503_4_gram720_run0_eq : (box17503_4_gram712_right.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a28593819081904140319184438184a082a0a250a310431050a840a1a081)) = box17503_4_gram720_run0 := by decide +kernel

private def box17503_4_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram720_run0.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a285938190819041403191844381))).map Grid.toRows)
private def box17503_4_gram720_run8 : Option (Grid 11) := box17503_4_gram720_run8Rows.map Grid.ofRows
private theorem box17503_4_gram720_run8_eq : (box17503_4_gram720_run0.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a285938190819041403191844381)) = box17503_4_gram720_run8 := by decide +kernel

private def box17503_4_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram720_run8.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a09580))).map Grid.toRows)
private def box17503_4_gram720_run16 : Option (Grid 11) := box17503_4_gram720_run16Rows.map Grid.ofRows
private theorem box17503_4_gram720_run16_eq : (box17503_4_gram720_run8.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a09580)) = box17503_4_gram720_run16 := by decide +kernel

private def box17503_4_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram720_run16.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a2859285))).map Grid.toRows)
private def box17503_4_gram720_run24 : Option (Grid 11) := box17503_4_gram720_run24Rows.map Grid.ofRows
private theorem box17503_4_gram720_run24_eq : (box17503_4_gram720_run16.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431923142a021a0324043104298a2859285)) = box17503_4_gram720_run24 := by decide +kernel

private def box17503_4_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram720_run24.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431))).map Grid.toRows)
private def box17503_4_gram720_run32 : Option (Grid 11) := box17503_4_gram720_run32Rows.map Grid.ofRows
private theorem box17503_4_gram720_run32_eq : (box17503_4_gram720_run24.bind (run row17503Orientation.signs 8 0xa04240314298a28582949243938143818431)) = box17503_4_gram720_run32 := by decide +kernel

private def box17503_4_gram720_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram720_run32.bind (run row17503Orientation.signs 1 0xa042))).map Grid.toRows)
private def box17503_4_gram720_run40 : Option (Grid 11) := box17503_4_gram720_run40Rows.map Grid.ofRows
private theorem box17503_4_gram720_run40_eq : (box17503_4_gram720_run32.bind (run row17503Orientation.signs 1 0xa042)) = box17503_4_gram720_run40 := by decide +kernel

private theorem box17503_4_gram720_run : box17503_4_gram712_right.bind (run row17503Orientation.signs 41 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a28593819081904140319184438184a082a0a250a310431050a840a1a081) = box17503_4_gram720_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a28593819081904140319184438184a082a0a250a310431050a840a1a081 box17503_4_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a285938190819041403191844381 box17503_4_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a09580 box17503_4_gram720_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa04240314298a28582949243938143818431923142a021a0324043104298a2859285 box17503_4_gram720_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa04240314298a28582949243938143818431 box17503_4_gram720_run32_eq (box17503_4_gram720_run40_eq)))))

def box17503_4_gram720 : Tree 11 := .close 41 0xa04240314298a28582949243938143818431923142a021a0324043104298a285928591848431403184a082a042a032a095804310a28593819081904140319184438184a082a0a250a310431050a840a1a081
private theorem box17503_4_gram720_checked : box17503_4_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram712_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram720_run (by decide +kernel)

def box17503_4_gram712 : Tree 11 := .split 1 0xa041 8 10 (-68207780939867) box17503_4_gram713 box17503_4_gram720
private theorem box17503_4_gram712_checked : box17503_4_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram704_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram712_run box17503_4_gram712_left_eq box17503_4_gram712_right_eq box17503_4_gram713_checked box17503_4_gram720_checked

def box17503_4_gram704 : Tree 11 := .split 1 0x8031 1 10 (170735203596235) box17503_4_gram705 box17503_4_gram712
private theorem box17503_4_gram704_checked : box17503_4_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram702_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram704_run box17503_4_gram704_left_eq box17503_4_gram704_right_eq box17503_4_gram705_checked box17503_4_gram712_checked

def box17503_4_gram702 : Tree 11 := .split 0 0x0 1 8 (47502543575728) box17503_4_gram703 box17503_4_gram704
private theorem box17503_4_gram702_checked : box17503_4_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram701_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram702_run box17503_4_gram702_left_eq box17503_4_gram702_right_eq box17503_4_gram703_checked box17503_4_gram704_checked

private theorem box17503_4_gram721_run : box17503_4_gram701_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram701_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram701_right

private def box17503_4_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram701_right 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram721_left : Option (Grid 11) := box17503_4_gram721_leftRows.map Grid.ofRows
private theorem box17503_4_gram721_left_eq : splitChild? row17503Orientation.signs box17503_4_gram701_right 0 0 1 8 (47502543575728) false = box17503_4_gram721_left := by decide +kernel

private def box17503_4_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram701_right 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram721_right : Option (Grid 11) := box17503_4_gram721_rightRows.map Grid.ofRows
private theorem box17503_4_gram721_right_eq : splitChild? row17503Orientation.signs box17503_4_gram701_right 0 0 1 8 (47502543575728) true = box17503_4_gram721_right := by decide +kernel

private def box17503_4_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram721_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_4_gram722_run0 : Option (Grid 11) := box17503_4_gram722_run0Rows.map Grid.ofRows
private theorem box17503_4_gram722_run0_eq : (box17503_4_gram721_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_4_gram722_run0 := by decide +kernel

private theorem box17503_4_gram722_run : box17503_4_gram721_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_4_gram722_run0 :=
  box17503_4_gram722_run0_eq

def box17503_4_gram722 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_4_gram722_checked : box17503_4_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram721_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram722_run (by decide +kernel)

private def box17503_4_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram721_right.bind (run row17503Orientation.signs 8 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a140431043818041403184a043104381408184a040a1a0818031))).map Grid.toRows)
private def box17503_4_gram723_run0 : Option (Grid 11) := box17503_4_gram723_run0Rows.map Grid.ofRows
private theorem box17503_4_gram723_run0_eq : (box17503_4_gram721_right.bind (run row17503Orientation.signs 8 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a140431043818041403184a043104381408184a040a1a0818031)) = box17503_4_gram723_run0 := by decide +kernel

private def box17503_4_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram723_run0.bind (run row17503Orientation.signs 8 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a1404310438180414031))).map Grid.toRows)
private def box17503_4_gram723_run8 : Option (Grid 11) := box17503_4_gram723_run8Rows.map Grid.ofRows
private theorem box17503_4_gram723_run8_eq : (box17503_4_gram723_run0.bind (run row17503Orientation.signs 8 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a1404310438180414031)) = box17503_4_gram723_run8 := by decide +kernel

private def box17503_4_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram723_run8.bind (run row17503Orientation.signs 8 0x8041403184a04310a081a04180414031a140431081434381a081))).map Grid.toRows)
private def box17503_4_gram723_run16 : Option (Grid 11) := box17503_4_gram723_run16Rows.map Grid.ofRows
private theorem box17503_4_gram723_run16_eq : (box17503_4_gram723_run8.bind (run row17503Orientation.signs 8 0x8041403184a04310a081a04180414031a140431081434381a081)) = box17503_4_gram723_run16 := by decide +kernel

private def box17503_4_gram723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram723_run16.bind (run row17503Orientation.signs 5 0x8041403184a04310a081))).map Grid.toRows)
private def box17503_4_gram723_run24 : Option (Grid 11) := box17503_4_gram723_run24Rows.map Grid.ofRows
private theorem box17503_4_gram723_run24_eq : (box17503_4_gram723_run16.bind (run row17503Orientation.signs 5 0x8041403184a04310a081)) = box17503_4_gram723_run24 := by decide +kernel

private theorem box17503_4_gram723_run : box17503_4_gram721_right.bind (run row17503Orientation.signs 29 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a140431043818041403184a043104381408184a040a1a0818031) = box17503_4_gram723_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a140431043818041403184a043104381408184a040a1a0818031 box17503_4_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a1404310438180414031 box17503_4_gram723_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8041403184a04310a081a04180414031a140431081434381a081 box17503_4_gram723_run16_eq (box17503_4_gram723_run24_eq)))

def box17503_4_gram723 : Tree 11 := .close 29 0x8041403184a04310a081a04180414031a140431081434381a081403184a0a180a140431043818041403184a043104381408184a040a1a0818031
private theorem box17503_4_gram723_checked : box17503_4_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram721_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram723_run (by decide +kernel)

def box17503_4_gram721 : Tree 11 := .split 0 0x0 1 8 (47502543575728) box17503_4_gram722 box17503_4_gram723
private theorem box17503_4_gram721_checked : box17503_4_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram701_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram721_run box17503_4_gram721_left_eq box17503_4_gram721_right_eq box17503_4_gram722_checked box17503_4_gram723_checked

def box17503_4_gram701 : Tree 11 := .split 3 0x431040a1a041 8 10 (-42575925275775) box17503_4_gram702 box17503_4_gram721
private theorem box17503_4_gram701_checked : box17503_4_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram687_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram701_run box17503_4_gram701_left_eq box17503_4_gram701_right_eq box17503_4_gram702_checked box17503_4_gram721_checked

def box17503_4_gram687 : Tree 11 := .split 1 0x8731 1 10 (145103347932143) box17503_4_gram688 box17503_4_gram701
theorem box17503_4_gram687_checked : box17503_4_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram686_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram687_run box17503_4_gram687_left_eq box17503_4_gram687_right_eq box17503_4_gram688_checked box17503_4_gram701_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
