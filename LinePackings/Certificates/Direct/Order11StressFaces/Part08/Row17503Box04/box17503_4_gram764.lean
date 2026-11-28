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
private theorem box17503_4_gram764_run : box17503_4_gram763_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram763_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram763_left

private def box17503_4_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram763_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram764_left : Option (Grid 11) := box17503_4_gram764_leftRows.map Grid.ofRows
private theorem box17503_4_gram764_left_eq : splitChild? row17503Orientation.signs box17503_4_gram763_left 0 0 1 8 (171556306646228) false = box17503_4_gram764_left := by decide +kernel

private def box17503_4_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram763_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram764_right : Option (Grid 11) := box17503_4_gram764_rightRows.map Grid.ofRows
private theorem box17503_4_gram764_right_eq : splitChild? row17503Orientation.signs box17503_4_gram763_left 0 0 1 8 (171556306646228) true = box17503_4_gram764_right := by decide +kernel

private def box17503_4_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram764_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram765_run0 : Option (Grid 11) := box17503_4_gram765_run0Rows.map Grid.ofRows
private theorem box17503_4_gram765_run0_eq : (box17503_4_gram764_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram765_run0 := by decide +kernel

private theorem box17503_4_gram765_run : box17503_4_gram764_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram765_run0 :=
  box17503_4_gram765_run0_eq

private def box17503_4_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram765_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram765_left : Option (Grid 11) := box17503_4_gram765_leftRows.map Grid.ofRows
private theorem box17503_4_gram765_left_eq : splitChild? row17503Orientation.signs box17503_4_gram765_run0 0 0 1 10 (106655564436005) false = box17503_4_gram765_left := by decide +kernel

private def box17503_4_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram765_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram765_right : Option (Grid 11) := box17503_4_gram765_rightRows.map Grid.ofRows
private theorem box17503_4_gram765_right_eq : splitChild? row17503Orientation.signs box17503_4_gram765_run0 0 0 1 10 (106655564436005) true = box17503_4_gram765_right := by decide +kernel

private def box17503_4_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram765_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081a25151a8918487a3a08384a1a381a371))).map Grid.toRows)
private def box17503_4_gram766_run0 : Option (Grid 11) := box17503_4_gram766_run0Rows.map Grid.ofRows
private theorem box17503_4_gram766_run0_eq : (box17503_4_gram765_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081a25151a8918487a3a08384a1a381a371)) = box17503_4_gram766_run0 := by decide +kernel

private def box17503_4_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram766_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081))).map Grid.toRows)
private def box17503_4_gram766_run8 : Option (Grid 11) := box17503_4_gram766_run8Rows.map Grid.ofRows
private theorem box17503_4_gram766_run8_eq : (box17503_4_gram766_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081)) = box17503_4_gram766_run8 := by decide +kernel

private def box17503_4_gram766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram766_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a17451))).map Grid.toRows)
private def box17503_4_gram766_run16 : Option (Grid 11) := box17503_4_gram766_run16Rows.map Grid.ofRows
private theorem box17503_4_gram766_run16_eq : (box17503_4_gram766_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a17451)) = box17503_4_gram766_run16 := by decide +kernel

private def box17503_4_gram766_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram766_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a1))).map Grid.toRows)
private def box17503_4_gram766_run24 : Option (Grid 11) := box17503_4_gram766_run24Rows.map Grid.ofRows
private theorem box17503_4_gram766_run24_eq : (box17503_4_gram766_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09276a285728597a4a97475a1)) = box17503_4_gram766_run24 := by decide +kernel

private def box17503_4_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram766_run24.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941))).map Grid.toRows)
private def box17503_4_gram766_run32 : Option (Grid 11) := box17503_4_gram766_run32Rows.map Grid.ofRows
private theorem box17503_4_gram766_run32_eq : (box17503_4_gram766_run24.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941)) = box17503_4_gram766_run32 := by decide +kernel

private theorem box17503_4_gram766_run : box17503_4_gram765_left.bind (run row17503Orientation.signs 37 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081a25151a8918487a3a08384a1a381a371) = box17503_4_gram766_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081a25151a8918487a3a08384a1a381a371 box17503_4_gram766_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081 box17503_4_gram766_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a17451 box17503_4_gram766_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a94191a221a09276a285728597a4a97475a1 box17503_4_gram766_run24_eq (box17503_4_gram766_run32_eq))))

def box17503_4_gram766 : Tree 11 := .close 37 0x809490a2905292a1a94191a221a09276a285728597a4a97475a174a1904182a0a28597a471a474a1745182a050a8a08787a175a154a1a0814081a25151a8918487a3a08384a1a381a371
private theorem box17503_4_gram766_checked : box17503_4_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram765_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram766_run (by decide +kernel)

private def box17503_4_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram765_right.bind (run row17503Orientation.signs 8 0x54a1438151a851a4a08384a1a381a371))).map Grid.toRows)
private def box17503_4_gram767_run0 : Option (Grid 11) := box17503_4_gram767_run0Rows.map Grid.ofRows
private theorem box17503_4_gram767_run0_eq : (box17503_4_gram765_right.bind (run row17503Orientation.signs 8 0x54a1438151a851a4a08384a1a381a371)) = box17503_4_gram767_run0 := by decide +kernel

private theorem box17503_4_gram767_run : box17503_4_gram765_right.bind (run row17503Orientation.signs 8 0x54a1438151a851a4a08384a1a381a371) = box17503_4_gram767_run0 :=
  box17503_4_gram767_run0_eq

private def box17503_4_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram767_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram767_left : Option (Grid 11) := box17503_4_gram767_leftRows.map Grid.ofRows
private theorem box17503_4_gram767_left_eq : splitChild? row17503Orientation.signs box17503_4_gram767_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram767_left := by decide +kernel

private def box17503_4_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram767_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram767_right : Option (Grid 11) := box17503_4_gram767_rightRows.map Grid.ofRows
private theorem box17503_4_gram767_right_eq : splitChild? row17503Orientation.signs box17503_4_gram767_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram767_right := by decide +kernel

private def box17503_4_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram767_left.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a053a8a28597a474a182a0a28571a4745182a087a575a1a25151a8a081))).map Grid.toRows)
private def box17503_4_gram768_run0 : Option (Grid 11) := box17503_4_gram768_run0Rows.map Grid.ofRows
private theorem box17503_4_gram768_run0_eq : (box17503_4_gram767_left.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a053a8a28597a474a182a0a28571a4745182a087a575a1a25151a8a081)) = box17503_4_gram768_run0 := by decide +kernel

private def box17503_4_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram768_run0.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a053a8a28597a474a182a0a285))).map Grid.toRows)
private def box17503_4_gram768_run8 : Option (Grid 11) := box17503_4_gram768_run8Rows.map Grid.ofRows
private theorem box17503_4_gram768_run8_eq : (box17503_4_gram768_run0.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a053a8a28597a474a182a0a285)) = box17503_4_gram768_run8 := by decide +kernel

private def box17503_4_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram768_run8.bind (run row17503Orientation.signs 3 0x927672a1a285))).map Grid.toRows)
private def box17503_4_gram768_run16 : Option (Grid 11) := box17503_4_gram768_run16Rows.map Grid.ofRows
private theorem box17503_4_gram768_run16_eq : (box17503_4_gram768_run8.bind (run row17503Orientation.signs 3 0x927672a1a285)) = box17503_4_gram768_run16 := by decide +kernel

private theorem box17503_4_gram768_run : box17503_4_gram767_left.bind (run row17503Orientation.signs 19 0x927672a1a28582a021a053a8a28597a474a182a0a28571a4745182a087a575a1a25151a8a081) = box17503_4_gram768_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927672a1a28582a021a053a8a28597a474a182a0a28571a4745182a087a575a1a25151a8a081 box17503_4_gram768_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927672a1a28582a021a053a8a28597a474a182a0a285 box17503_4_gram768_run8_eq (box17503_4_gram768_run16_eq))

private def box17503_4_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram768_run16 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram768_left : Option (Grid 11) := box17503_4_gram768_leftRows.map Grid.ofRows
private theorem box17503_4_gram768_left_eq : splitChild? row17503Orientation.signs box17503_4_gram768_run16 0 0 1 8 (159150930339178) false = box17503_4_gram768_left := by decide +kernel

private def box17503_4_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram768_run16 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram768_right : Option (Grid 11) := box17503_4_gram768_rightRows.map Grid.ofRows
private theorem box17503_4_gram768_right_eq : splitChild? row17503Orientation.signs box17503_4_gram768_run16 0 0 1 8 (159150930339178) true = box17503_4_gram768_right := by decide +kernel

private def box17503_4_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram768_left.bind (run row17503Orientation.signs 8 0x976297a192a1a98197817251a92121a0918487a184a1a0818031))).map Grid.toRows)
private def box17503_4_gram769_run0 : Option (Grid 11) := box17503_4_gram769_run0Rows.map Grid.ofRows
private theorem box17503_4_gram769_run0_eq : (box17503_4_gram768_left.bind (run row17503Orientation.signs 8 0x976297a192a1a98197817251a92121a0918487a184a1a0818031)) = box17503_4_gram769_run0 := by decide +kernel

private def box17503_4_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram769_run0.bind (run row17503Orientation.signs 5 0x976297a192a1a9819781))).map Grid.toRows)
private def box17503_4_gram769_run8 : Option (Grid 11) := box17503_4_gram769_run8Rows.map Grid.ofRows
private theorem box17503_4_gram769_run8_eq : (box17503_4_gram769_run0.bind (run row17503Orientation.signs 5 0x976297a192a1a9819781)) = box17503_4_gram769_run8 := by decide +kernel

private theorem box17503_4_gram769_run : box17503_4_gram768_left.bind (run row17503Orientation.signs 13 0x976297a192a1a98197817251a92121a0918487a184a1a0818031) = box17503_4_gram769_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x976297a192a1a98197817251a92121a0918487a184a1a0818031 box17503_4_gram769_run0_eq (box17503_4_gram769_run8_eq)

def box17503_4_gram769 : Tree 11 := .close 13 0x976297a192a1a98197817251a92121a0918487a184a1a0818031
private theorem box17503_4_gram769_checked : box17503_4_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram768_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram769_run (by decide +kernel)

private def box17503_4_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram768_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram770_run0 : Option (Grid 11) := box17503_4_gram770_run0Rows.map Grid.ofRows
private theorem box17503_4_gram770_run0_eq : (box17503_4_gram768_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a091a850a89184954384a193814381a0818031)) = box17503_4_gram770_run0 := by decide +kernel

private def box17503_4_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram770_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a091a8))).map Grid.toRows)
private def box17503_4_gram770_run8 : Option (Grid 11) := box17503_4_gram770_run8Rows.map Grid.ofRows
private theorem box17503_4_gram770_run8_eq : (box17503_4_gram770_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a091a8)) = box17503_4_gram770_run8 := by decide +kernel

private def box17503_4_gram770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram770_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram770_run16 : Option (Grid 11) := box17503_4_gram770_run16Rows.map Grid.ofRows
private theorem box17503_4_gram770_run16_eq : (box17503_4_gram770_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram770_run16 := by decide +kernel

private theorem box17503_4_gram770_run : box17503_4_gram768_right.bind (run row17503Orientation.signs 17 0x809490a2905292a1a9814081903121a091a850a89184954384a193814381a0818031) = box17503_4_gram770_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a9814081903121a091a850a89184954384a193814381a0818031 box17503_4_gram770_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a9814081903121a091a8 box17503_4_gram770_run8_eq (box17503_4_gram770_run16_eq))

def box17503_4_gram770 : Tree 11 := .close 17 0x809490a2905292a1a9814081903121a091a850a89184954384a193814381a0818031
private theorem box17503_4_gram770_checked : box17503_4_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram768_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram770_run (by decide +kernel)

def box17503_4_gram768 : Tree 11 := .split 19 0x927672a1a28582a021a053a8a28597a474a182a0a28571a4745182a087a575a1a25151a8a081 1 8 (159150930339178) box17503_4_gram769 box17503_4_gram770
private theorem box17503_4_gram768_checked : box17503_4_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram767_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram768_run box17503_4_gram768_left_eq box17503_4_gram768_right_eq box17503_4_gram769_checked box17503_4_gram770_checked

private def box17503_4_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram767_right.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram771_run0 : Option (Grid 11) := box17503_4_gram771_run0Rows.map Grid.ofRows
private theorem box17503_4_gram771_run0_eq : (box17503_4_gram767_right.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451a25175a851a8918487a384a1a381a081)) = box17503_4_gram771_run0 := by decide +kernel

private def box17503_4_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram771_run0.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451))).map Grid.toRows)
private def box17503_4_gram771_run8 : Option (Grid 11) := box17503_4_gram771_run8Rows.map Grid.ofRows
private theorem box17503_4_gram771_run8_eq : (box17503_4_gram771_run0.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451)) = box17503_4_gram771_run8 := by decide +kernel

private def box17503_4_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram771_run8.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a1))).map Grid.toRows)
private def box17503_4_gram771_run16 : Option (Grid 11) := box17503_4_gram771_run16Rows.map Grid.ofRows
private theorem box17503_4_gram771_run16_eq : (box17503_4_gram771_run8.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a1)) = box17503_4_gram771_run16 := by decide +kernel

private def box17503_4_gram771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram771_run16.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a2859183))).map Grid.toRows)
private def box17503_4_gram771_run24 : Option (Grid 11) := box17503_4_gram771_run24Rows.map Grid.ofRows
private theorem box17503_4_gram771_run24_eq : (box17503_4_gram771_run16.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a2859183)) = box17503_4_gram771_run24 := by decide +kernel

private def box17503_4_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram771_run24.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a4829442989276))).map Grid.toRows)
private def box17503_4_gram771_run32 : Option (Grid 11) := box17503_4_gram771_run32Rows.map Grid.ofRows
private theorem box17503_4_gram771_run32_eq : (box17503_4_gram771_run24.bind (run row17503Orientation.signs 8 0x9183934242a13210429821a4829442989276)) = box17503_4_gram771_run32 := by decide +kernel

private def box17503_4_gram771_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram771_run32.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_4_gram771_run40 : Option (Grid 11) := box17503_4_gram771_run40Rows.map Grid.ofRows
private theorem box17503_4_gram771_run40_eq : (box17503_4_gram771_run32.bind (run row17503Orientation.signs 1 0x9183)) = box17503_4_gram771_run40 := by decide +kernel

private theorem box17503_4_gram771_run : box17503_4_gram767_right.bind (run row17503Orientation.signs 41 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451a25175a851a8918487a384a1a381a081) = box17503_4_gram771_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451a25175a851a8918487a384a1a381a081 box17503_4_gram771_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451 box17503_4_gram771_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a1 box17503_4_gram771_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a2859183 box17503_4_gram771_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9183934242a13210429821a4829442989276 box17503_4_gram771_run32_eq (box17503_4_gram771_run40_eq)))))

def box17503_4_gram771 : Tree 11 := .close 41 0x9183934242a13210429821a48294429892769285954372a142a1938121a0a285918382a0a285425182a053a8a28597a474a182a0a08771a487a174a154a193817451a25175a851a8918487a384a1a381a081
private theorem box17503_4_gram771_checked : box17503_4_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram767_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram771_run (by decide +kernel)

def box17503_4_gram767 : Tree 11 := .split 8 0x54a1438151a851a4a08384a1a381a371 8 10 (-81023708771913) box17503_4_gram768 box17503_4_gram771
private theorem box17503_4_gram767_checked : box17503_4_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram765_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram767_run box17503_4_gram767_left_eq box17503_4_gram767_right_eq box17503_4_gram768_checked box17503_4_gram771_checked

def box17503_4_gram765 : Tree 11 := .split 1 0x8031 1 10 (106655564436005) box17503_4_gram766 box17503_4_gram767
private theorem box17503_4_gram765_checked : box17503_4_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram764_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram765_run box17503_4_gram765_left_eq box17503_4_gram765_right_eq box17503_4_gram766_checked box17503_4_gram767_checked

private def box17503_4_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram764_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_4_gram772_run0 : Option (Grid 11) := box17503_4_gram772_run0Rows.map Grid.ofRows
private theorem box17503_4_gram772_run0_eq : (box17503_4_gram764_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram772_run0 := by decide +kernel

private theorem box17503_4_gram772_run : box17503_4_gram764_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram772_run0 :=
  box17503_4_gram772_run0_eq

private def box17503_4_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram772_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram772_left : Option (Grid 11) := box17503_4_gram772_leftRows.map Grid.ofRows
private theorem box17503_4_gram772_left_eq : splitChild? row17503Orientation.signs box17503_4_gram772_run0 0 0 1 10 (106655564436005) false = box17503_4_gram772_left := by decide +kernel

private def box17503_4_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram772_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram772_right : Option (Grid 11) := box17503_4_gram772_rightRows.map Grid.ofRows
private theorem box17503_4_gram772_right_eq : splitChild? row17503Orientation.signs box17503_4_gram772_run0 0 0 1 10 (106655564436005) true = box17503_4_gram772_right := by decide +kernel

private theorem box17503_4_gram773_run : box17503_4_gram772_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram772_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram772_left

private def box17503_4_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram772_left 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram773_left : Option (Grid 11) := box17503_4_gram773_leftRows.map Grid.ofRows
private theorem box17503_4_gram773_left_eq : splitChild? row17503Orientation.signs box17503_4_gram772_left 0 0 8 10 (-81023708771913) false = box17503_4_gram773_left := by decide +kernel

private def box17503_4_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram772_left 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram773_right : Option (Grid 11) := box17503_4_gram773_rightRows.map Grid.ofRows
private theorem box17503_4_gram773_right_eq : splitChild? row17503Orientation.signs box17503_4_gram772_left 0 0 8 10 (-81023708771913) true = box17503_4_gram773_right := by decide +kernel

private def box17503_4_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram773_left.bind (run row17503Orientation.signs 8 0x64a797a474a171a474a1745175a154a1a03175a891a851a8a381))).map Grid.toRows)
private def box17503_4_gram774_run0 : Option (Grid 11) := box17503_4_gram774_run0Rows.map Grid.ofRows
private theorem box17503_4_gram774_run0_eq : (box17503_4_gram773_left.bind (run row17503Orientation.signs 8 0x64a797a474a171a474a1745175a154a1a03175a891a851a8a381)) = box17503_4_gram774_run0 := by decide +kernel

private def box17503_4_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram774_run0.bind (run row17503Orientation.signs 5 0x64a797a474a171a474a1))).map Grid.toRows)
private def box17503_4_gram774_run8 : Option (Grid 11) := box17503_4_gram774_run8Rows.map Grid.ofRows
private theorem box17503_4_gram774_run8_eq : (box17503_4_gram774_run0.bind (run row17503Orientation.signs 5 0x64a797a474a171a474a1)) = box17503_4_gram774_run8 := by decide +kernel

private theorem box17503_4_gram774_run : box17503_4_gram773_left.bind (run row17503Orientation.signs 13 0x64a797a474a171a474a1745175a154a1a03175a891a851a8a381) = box17503_4_gram774_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x64a797a474a171a474a1745175a154a1a03175a891a851a8a381 box17503_4_gram774_run0_eq (box17503_4_gram774_run8_eq)

private def box17503_4_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram774_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram774_left : Option (Grid 11) := box17503_4_gram774_leftRows.map Grid.ofRows
private theorem box17503_4_gram774_left_eq : splitChild? row17503Orientation.signs box17503_4_gram774_run8 0 0 1 8 (183961682953278) false = box17503_4_gram774_left := by decide +kernel

private def box17503_4_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram774_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram774_right : Option (Grid 11) := box17503_4_gram774_rightRows.map Grid.ofRows
private theorem box17503_4_gram774_right_eq : splitChild? row17503Orientation.signs box17503_4_gram774_run8 0 0 1 8 (183961682953278) true = box17503_4_gram774_right := by decide +kernel

private def box17503_4_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram774_left.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a890a4918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram775_run0 : Option (Grid 11) := box17503_4_gram775_run0Rows.map Grid.ofRows
private theorem box17503_4_gram775_run0_eq : (box17503_4_gram774_left.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a890a4918487a384a140a1a381a0818031)) = box17503_4_gram775_run0 := by decide +kernel

private def box17503_4_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram775_run0.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a8))).map Grid.toRows)
private def box17503_4_gram775_run8 : Option (Grid 11) := box17503_4_gram775_run8Rows.map Grid.ofRows
private theorem box17503_4_gram775_run8_eq : (box17503_4_gram775_run0.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a8)) = box17503_4_gram775_run8 := by decide +kernel

private def box17503_4_gram775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram775_run8.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381))).map Grid.toRows)
private def box17503_4_gram775_run16 : Option (Grid 11) := box17503_4_gram775_run16Rows.map Grid.ofRows
private theorem box17503_4_gram775_run16_eq : (box17503_4_gram775_run8.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381)) = box17503_4_gram775_run16 := by decide +kernel

private def box17503_4_gram775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram775_run16.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a985))).map Grid.toRows)
private def box17503_4_gram775_run24 : Option (Grid 11) := box17503_4_gram775_run24Rows.map Grid.ofRows
private theorem box17503_4_gram775_run24_eq : (box17503_4_gram775_run16.bind (run row17503Orientation.signs 8 0x9052504292a14251a94191a842969276a985)) = box17503_4_gram775_run24 := by decide +kernel

private def box17503_4_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram775_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_4_gram775_run32 : Option (Grid 11) := box17503_4_gram775_run32Rows.map Grid.ofRows
private theorem box17503_4_gram775_run32_eq : (box17503_4_gram775_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_4_gram775_run32 := by decide +kernel

private theorem box17503_4_gram775_run : box17503_4_gram774_left.bind (run row17503Orientation.signs 33 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a890a4918487a384a140a1a381a0818031) = box17503_4_gram775_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a890a4918487a384a140a1a381a0818031 box17503_4_gram775_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a8 box17503_4_gram775_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381 box17503_4_gram775_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9052504292a14251a94191a842969276a985 box17503_4_gram775_run24_eq (box17503_4_gram775_run32_eq))))

def box17503_4_gram775 : Tree 11 := .close 33 0x9052504292a14251a94191a842969276a9859084954397a154a192a190a193814381a2517251a941215075a853a851a850a890a4918487a384a140a1a381a0818031
private theorem box17503_4_gram775_checked : box17503_4_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram774_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram775_run (by decide +kernel)

private def box17503_4_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram774_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a891a851a850a8a08384a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram776_run0 : Option (Grid 11) := box17503_4_gram776_run0Rows.map Grid.ofRows
private theorem box17503_4_gram776_run0_eq : (box17503_4_gram774_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a891a851a850a8a08384a1a381a0818031)) = box17503_4_gram776_run0 := by decide +kernel

private def box17503_4_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram776_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a8))).map Grid.toRows)
private def box17503_4_gram776_run8 : Option (Grid 11) := box17503_4_gram776_run8Rows.map Grid.ofRows
private theorem box17503_4_gram776_run8_eq : (box17503_4_gram776_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a8)) = box17503_4_gram776_run8 := by decide +kernel

private def box17503_4_gram776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram776_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a9859543))).map Grid.toRows)
private def box17503_4_gram776_run16 : Option (Grid 11) := box17503_4_gram776_run16Rows.map Grid.ofRows
private theorem box17503_4_gram776_run16_eq : (box17503_4_gram776_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a9859543)) = box17503_4_gram776_run16 := by decide +kernel

private def box17503_4_gram776_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram776_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a251))).map Grid.toRows)
private def box17503_4_gram776_run24 : Option (Grid 11) := box17503_4_gram776_run24Rows.map Grid.ofRows
private theorem box17503_4_gram776_run24_eq : (box17503_4_gram776_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a487a192a1a251)) = box17503_4_gram776_run24 := by decide +kernel

private def box17503_4_gram776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram776_run24.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_4_gram776_run32 : Option (Grid 11) := box17503_4_gram776_run32Rows.map Grid.ofRows
private theorem box17503_4_gram776_run32_eq : (box17503_4_gram776_run24.bind (run row17503Orientation.signs 1 0x4298)) = box17503_4_gram776_run32 := by decide +kernel

private theorem box17503_4_gram776_run : box17503_4_gram774_right.bind (run row17503Orientation.signs 33 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a891a851a850a8a08384a1a381a0818031) = box17503_4_gram776_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a891a851a850a8a08384a1a381a0818031 box17503_4_gram776_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a8 box17503_4_gram776_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a9859543 box17503_4_gram776_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a742a77296927697a487a192a1a251 box17503_4_gram776_run24_eq (box17503_4_gram776_run32_eq))))

def box17503_4_gram776 : Tree 11 := .close 33 0x429882a742a77296927697a487a192a1a25172514251a94121a091a887a5a985954375a154a193814381a081a251215053a891a851a850a8a08384a1a381a0818031
private theorem box17503_4_gram776_checked : box17503_4_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram774_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram776_run (by decide +kernel)

def box17503_4_gram774 : Tree 11 := .split 13 0x64a797a474a171a474a1745175a154a1a03175a891a851a8a381 1 8 (183961682953278) box17503_4_gram775 box17503_4_gram776
private theorem box17503_4_gram774_checked : box17503_4_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram773_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram774_run box17503_4_gram774_left_eq box17503_4_gram774_right_eq box17503_4_gram775_checked box17503_4_gram776_checked

private def box17503_4_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram773_right.bind (run row17503Orientation.signs 8 0x71a487a1745187a575a154a1a25191a851a8a083a381))).map Grid.toRows)
private def box17503_4_gram777_run0 : Option (Grid 11) := box17503_4_gram777_run0Rows.map Grid.ofRows
private theorem box17503_4_gram777_run0_eq : (box17503_4_gram773_right.bind (run row17503Orientation.signs 8 0x71a487a1745187a575a154a1a25191a851a8a083a381)) = box17503_4_gram777_run0 := by decide +kernel

private def box17503_4_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram777_run0.bind (run row17503Orientation.signs 3 0x71a487a17451))).map Grid.toRows)
private def box17503_4_gram777_run8 : Option (Grid 11) := box17503_4_gram777_run8Rows.map Grid.ofRows
private theorem box17503_4_gram777_run8_eq : (box17503_4_gram777_run0.bind (run row17503Orientation.signs 3 0x71a487a17451)) = box17503_4_gram777_run8 := by decide +kernel

private theorem box17503_4_gram777_run : box17503_4_gram773_right.bind (run row17503Orientation.signs 11 0x71a487a1745187a575a154a1a25191a851a8a083a381) = box17503_4_gram777_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x71a487a1745187a575a154a1a25191a851a8a083a381 box17503_4_gram777_run0_eq (box17503_4_gram777_run8_eq)

private def box17503_4_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram777_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram777_left : Option (Grid 11) := box17503_4_gram777_leftRows.map Grid.ofRows
private theorem box17503_4_gram777_left_eq : splitChild? row17503Orientation.signs box17503_4_gram777_run8 0 0 1 8 (183961682953278) false = box17503_4_gram777_left := by decide +kernel

private def box17503_4_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram777_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram777_right : Option (Grid 11) := box17503_4_gram777_rightRows.map Grid.ofRows
private theorem box17503_4_gram777_right_eq : splitChild? row17503Orientation.signs box17503_4_gram777_run8 0 0 1 8 (183961682953278) true = box17503_4_gram777_right := by decide +kernel

private def box17503_4_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram777_left.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram778_run0 : Option (Grid 11) := box17503_4_gram778_run0Rows.map Grid.ofRows
private theorem box17503_4_gram778_run0_eq : (box17503_4_gram777_left.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031)) = box17503_4_gram778_run0 := by decide +kernel

private def box17503_4_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram778_run0.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a8))).map Grid.toRows)
private def box17503_4_gram778_run8 : Option (Grid 11) := box17503_4_gram778_run8Rows.map Grid.ofRows
private theorem box17503_4_gram778_run8_eq : (box17503_4_gram778_run0.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a8)) = box17503_4_gram778_run8 := by decide +kernel

private def box17503_4_gram778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram778_run8.bind (run row17503Orientation.signs 7 0x21a7a2877296a2859285954397a1))).map Grid.toRows)
private def box17503_4_gram778_run16 : Option (Grid 11) := box17503_4_gram778_run16Rows.map Grid.ofRows
private theorem box17503_4_gram778_run16_eq : (box17503_4_gram778_run8.bind (run row17503Orientation.signs 7 0x21a7a2877296a2859285954397a1)) = box17503_4_gram778_run16 := by decide +kernel

private theorem box17503_4_gram778_run : box17503_4_gram777_left.bind (run row17503Orientation.signs 23 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031) = box17503_4_gram778_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031 box17503_4_gram778_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a8 box17503_4_gram778_run8_eq (box17503_4_gram778_run16_eq))

def box17503_4_gram778 : Tree 11 := .close 23 0x21a7a2877296a2859285954397a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_4_gram778_checked : box17503_4_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram777_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram778_run (by decide +kernel)

private def box17503_4_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram777_right.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a891a851a8918484a1a381a08187318031))).map Grid.toRows)
private def box17503_4_gram779_run0 : Option (Grid 11) := box17503_4_gram779_run0Rows.map Grid.ofRows
private theorem box17503_4_gram779_run0_eq : (box17503_4_gram777_right.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a891a851a8918484a1a381a08187318031)) = box17503_4_gram779_run0 := by decide +kernel

private def box17503_4_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram779_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a8))).map Grid.toRows)
private def box17503_4_gram779_run8 : Option (Grid 11) := box17503_4_gram779_run8Rows.map Grid.ofRows
private theorem box17503_4_gram779_run8_eq : (box17503_4_gram779_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a8)) = box17503_4_gram779_run8 := by decide +kernel

private def box17503_4_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram779_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785a2859285954375a1))).map Grid.toRows)
private def box17503_4_gram779_run16 : Option (Grid 11) := box17503_4_gram779_run16Rows.map Grid.ofRows
private theorem box17503_4_gram779_run16_eq : (box17503_4_gram779_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785a2859285954375a1)) = box17503_4_gram779_run16 := by decide +kernel

private def box17503_4_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram779_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_4_gram779_run24 : Option (Grid 11) := box17503_4_gram779_run24Rows.map Grid.ofRows
private theorem box17503_4_gram779_run24_eq : (box17503_4_gram779_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_4_gram779_run24 := by decide +kernel

private theorem box17503_4_gram779_run : box17503_4_gram777_right.bind (run row17503Orientation.signs 25 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a891a851a8918484a1a381a08187318031) = box17503_4_gram779_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a891a851a8918484a1a381a08187318031 box17503_4_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a8 box17503_4_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a9859785a2859285954375a1 box17503_4_gram779_run16_eq (box17503_4_gram779_run24_eq)))

def box17503_4_gram779 : Tree 11 := .close 25 0xa21021a99276a9859785a2859285954375a154a1938143817251a94182a021a053a891a851a8918484a1a381a08187318031
private theorem box17503_4_gram779_checked : box17503_4_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram777_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram779_run (by decide +kernel)

def box17503_4_gram777 : Tree 11 := .split 11 0x71a487a1745187a575a154a1a25191a851a8a083a381 1 8 (183961682953278) box17503_4_gram778 box17503_4_gram779
private theorem box17503_4_gram777_checked : box17503_4_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram773_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram777_run box17503_4_gram777_left_eq box17503_4_gram777_right_eq box17503_4_gram778_checked box17503_4_gram779_checked

def box17503_4_gram773 : Tree 11 := .split 0 0x0 8 10 (-81023708771913) box17503_4_gram774 box17503_4_gram777
private theorem box17503_4_gram773_checked : box17503_4_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram772_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram773_run box17503_4_gram773_left_eq box17503_4_gram773_right_eq box17503_4_gram774_checked box17503_4_gram777_checked

private def box17503_4_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram772_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_4_gram780_run0 : Option (Grid 11) := box17503_4_gram780_run0Rows.map Grid.ofRows
private theorem box17503_4_gram780_run0_eq : (box17503_4_gram772_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_4_gram780_run0 := by decide +kernel

private theorem box17503_4_gram780_run : box17503_4_gram772_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_4_gram780_run0 :=
  box17503_4_gram780_run0_eq

private def box17503_4_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram780_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram780_left : Option (Grid 11) := box17503_4_gram780_leftRows.map Grid.ofRows
private theorem box17503_4_gram780_left_eq : splitChild? row17503Orientation.signs box17503_4_gram780_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram780_left := by decide +kernel

private def box17503_4_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram780_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram780_right : Option (Grid 11) := box17503_4_gram780_rightRows.map Grid.ofRows
private theorem box17503_4_gram780_right_eq : splitChild? row17503Orientation.signs box17503_4_gram780_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram780_right := by decide +kernel

private def box17503_4_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram780_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1a94175a891a851a8))).map Grid.toRows)
private def box17503_4_gram781_run0 : Option (Grid 11) := box17503_4_gram781_run0Rows.map Grid.ofRows
private theorem box17503_4_gram781_run0_eq : (box17503_4_gram780_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1a94175a891a851a8)) = box17503_4_gram781_run0 := by decide +kernel

private def box17503_4_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram781_run0.bind (run row17503Orientation.signs 3 0x53a8a37171a4))).map Grid.toRows)
private def box17503_4_gram781_run8 : Option (Grid 11) := box17503_4_gram781_run8Rows.map Grid.ofRows
private theorem box17503_4_gram781_run8_eq : (box17503_4_gram781_run0.bind (run row17503Orientation.signs 3 0x53a8a37171a4)) = box17503_4_gram781_run8 := by decide +kernel

private theorem box17503_4_gram781_run : box17503_4_gram780_left.bind (run row17503Orientation.signs 11 0x53a8a37171a474a1745175a154a1a94175a891a851a8) = box17503_4_gram781_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a37171a474a1745175a154a1a94175a891a851a8 box17503_4_gram781_run0_eq (box17503_4_gram781_run8_eq)

private def box17503_4_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram781_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram781_left : Option (Grid 11) := box17503_4_gram781_leftRows.map Grid.ofRows
private theorem box17503_4_gram781_left_eq : splitChild? row17503Orientation.signs box17503_4_gram781_run8 0 0 1 8 (183961682953278) false = box17503_4_gram781_left := by decide +kernel

private def box17503_4_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram781_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram781_right : Option (Grid 11) := box17503_4_gram781_rightRows.map Grid.ofRows
private theorem box17503_4_gram781_right_eq : splitChild? row17503Orientation.signs box17503_4_gram781_run8 0 0 1 8 (183961682953278) true = box17503_4_gram781_right := by decide +kernel

private def box17503_4_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram781_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_4_gram782_run0 : Option (Grid 11) := box17503_4_gram782_run0Rows.map Grid.ofRows
private theorem box17503_4_gram782_run0_eq : (box17503_4_gram781_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031)) = box17503_4_gram782_run0 := by decide +kernel

private def box17503_4_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram782_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081))).map Grid.toRows)
private def box17503_4_gram782_run8 : Option (Grid 11) := box17503_4_gram782_run8Rows.map Grid.ofRows
private theorem box17503_4_gram782_run8_eq : (box17503_4_gram782_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081)) = box17503_4_gram782_run8 := by decide +kernel

private def box17503_4_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram782_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a0))).map Grid.toRows)
private def box17503_4_gram782_run16 : Option (Grid 11) := box17503_4_gram782_run16Rows.map Grid.ofRows
private theorem box17503_4_gram782_run16_eq : (box17503_4_gram782_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a0)) = box17503_4_gram782_run16 := by decide +kernel

private def box17503_4_gram782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram782_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a285928597a4))).map Grid.toRows)
private def box17503_4_gram782_run24 : Option (Grid 11) := box17503_4_gram782_run24Rows.map Grid.ofRows
private theorem box17503_4_gram782_run24_eq : (box17503_4_gram782_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a285928597a4)) = box17503_4_gram782_run24 := by decide +kernel

private theorem box17503_4_gram782_run : box17503_4_gram781_left.bind (run row17503Orientation.signs 31 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031) = box17503_4_gram782_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031 box17503_4_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081 box17503_4_gram782_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a0 box17503_4_gram782_run16_eq (box17503_4_gram782_run24_eq)))

def box17503_4_gram782 : Tree 11 := .close 31 0x21a7219772969276a285928597a491a49543976292a1a251725182a021a093a8a985a943954375a154a14381a081a25153a851a8a08384a1a38193818031
private theorem box17503_4_gram782_checked : box17503_4_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram781_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram782_run (by decide +kernel)

private def box17503_4_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram781_right.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_4_gram783_run0 : Option (Grid 11) := box17503_4_gram783_run0Rows.map Grid.ofRows
private theorem box17503_4_gram783_run0_eq : (box17503_4_gram781_right.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504387a184a140a1a3814381a08184318031)) = box17503_4_gram783_run0 := by decide +kernel

private def box17503_4_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram783_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a85043))).map Grid.toRows)
private def box17503_4_gram783_run8 : Option (Grid 11) := box17503_4_gram783_run8Rows.map Grid.ofRows
private theorem box17503_4_gram783_run8_eq : (box17503_4_gram783_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a85043)) = box17503_4_gram783_run8 := by decide +kernel

private def box17503_4_gram783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram783_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985))).map Grid.toRows)
private def box17503_4_gram783_run16 : Option (Grid 11) := box17503_4_gram783_run16Rows.map Grid.ofRows
private theorem box17503_4_gram783_run16_eq : (box17503_4_gram783_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985)) = box17503_4_gram783_run16 := by decide +kernel

private def box17503_4_gram783_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram783_run16.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a9412150))).map Grid.toRows)
private def box17503_4_gram783_run24 : Option (Grid 11) := box17503_4_gram783_run24Rows.map Grid.ofRows
private theorem box17503_4_gram783_run24_eq : (box17503_4_gram783_run16.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a9412150)) = box17503_4_gram783_run24 := by decide +kernel

private def box17503_4_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram783_run24.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a3))).map Grid.toRows)
private def box17503_4_gram783_run32 : Option (Grid 11) := box17503_4_gram783_run32Rows.map Grid.ofRows
private theorem box17503_4_gram783_run32_eq : (box17503_4_gram783_run24.bind (run row17503Orientation.signs 8 0x752121305120321021a9a28772969276829587a3)) = box17503_4_gram783_run32 := by decide +kernel

private def box17503_4_gram783_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram783_run32.bind (run row17503Orientation.signs 2 0x75212130))).map Grid.toRows)
private def box17503_4_gram783_run40 : Option (Grid 11) := box17503_4_gram783_run40Rows.map Grid.ofRows
private theorem box17503_4_gram783_run40_eq : (box17503_4_gram783_run32.bind (run row17503Orientation.signs 2 0x75212130)) = box17503_4_gram783_run40 := by decide +kernel

private theorem box17503_4_gram783_run : box17503_4_gram781_right.bind (run row17503Orientation.signs 42 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504387a184a140a1a3814381a08184318031) = box17503_4_gram783_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504387a184a140a1a3814381a08184318031 box17503_4_gram783_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a85043 box17503_4_gram783_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985 box17503_4_gram783_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a9412150 box17503_4_gram783_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x752121305120321021a9a28772969276829587a3 box17503_4_gram783_run32_eq (box17503_4_gram783_run40_eq)))))

def box17503_4_gram783 : Tree 11 := .close 42 0x752121305120321021a9a28772969276829587a397a175a192a1a391a2517251a941215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504387a184a140a1a3814381a08184318031
private theorem box17503_4_gram783_checked : box17503_4_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram781_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram783_run (by decide +kernel)

def box17503_4_gram781 : Tree 11 := .split 11 0x53a8a37171a474a1745175a154a1a94175a891a851a8 1 8 (183961682953278) box17503_4_gram782 box17503_4_gram783
private theorem box17503_4_gram781_checked : box17503_4_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram780_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram781_run box17503_4_gram781_left_eq box17503_4_gram781_right_eq box17503_4_gram782_checked box17503_4_gram783_checked

private def box17503_4_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram780_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745187a575a154a1a25191a851a884a1))).map Grid.toRows)
private def box17503_4_gram784_run0 : Option (Grid 11) := box17503_4_gram784_run0Rows.map Grid.ofRows
private theorem box17503_4_gram784_run0_eq : (box17503_4_gram780_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745187a575a154a1a25191a851a884a1)) = box17503_4_gram784_run0 := by decide +kernel

private def box17503_4_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram784_run0.bind (run row17503Orientation.signs 4 0x53a874a1a37171a4))).map Grid.toRows)
private def box17503_4_gram784_run8 : Option (Grid 11) := box17503_4_gram784_run8Rows.map Grid.ofRows
private theorem box17503_4_gram784_run8_eq : (box17503_4_gram784_run0.bind (run row17503Orientation.signs 4 0x53a874a1a37171a4)) = box17503_4_gram784_run8 := by decide +kernel

private theorem box17503_4_gram784_run : box17503_4_gram780_right.bind (run row17503Orientation.signs 12 0x53a874a1a37171a4745187a575a154a1a25191a851a884a1) = box17503_4_gram784_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x53a874a1a37171a4745187a575a154a1a25191a851a884a1 box17503_4_gram784_run0_eq (box17503_4_gram784_run8_eq)

private def box17503_4_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram784_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram784_left : Option (Grid 11) := box17503_4_gram784_leftRows.map Grid.ofRows
private theorem box17503_4_gram784_left_eq : splitChild? row17503Orientation.signs box17503_4_gram784_run8 0 0 1 8 (183961682953278) false = box17503_4_gram784_left := by decide +kernel

private def box17503_4_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram784_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram784_right : Option (Grid 11) := box17503_4_gram784_rightRows.map Grid.ofRows
private theorem box17503_4_gram784_right_eq : splitChild? row17503Orientation.signs box17503_4_gram784_run8 0 0 1 8 (183961682953278) true = box17503_4_gram784_right := by decide +kernel

private def box17503_4_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram784_left.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram785_run0 : Option (Grid 11) := box17503_4_gram785_run0Rows.map Grid.ofRows
private theorem box17503_4_gram785_run0_eq : (box17503_4_gram784_left.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184954387a184a1a38193814381a0818031)) = box17503_4_gram785_run0 := by decide +kernel

private def box17503_4_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram785_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184))).map Grid.toRows)
private def box17503_4_gram785_run8 : Option (Grid 11) := box17503_4_gram785_run8Rows.map Grid.ofRows
private theorem box17503_4_gram785_run8_eq : (box17503_4_gram785_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184)) = box17503_4_gram785_run8 := by decide +kernel

private def box17503_4_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram785_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0))).map Grid.toRows)
private def box17503_4_gram785_run16 : Option (Grid 11) := box17503_4_gram785_run16Rows.map Grid.ofRows
private theorem box17503_4_gram785_run16_eq : (box17503_4_gram785_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0)) = box17503_4_gram785_run16 := by decide +kernel

private def box17503_4_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram785_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a4))).map Grid.toRows)
private def box17503_4_gram785_run24 : Option (Grid 11) := box17503_4_gram785_run24Rows.map Grid.ofRows
private theorem box17503_4_gram785_run24_eq : (box17503_4_gram785_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a4)) = box17503_4_gram785_run24 := by decide +kernel

private def box17503_4_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram785_run24.bind (run row17503Orientation.signs 7 0x7192976297a192a1a2517251a941))).map Grid.toRows)
private def box17503_4_gram785_run32 : Option (Grid 11) := box17503_4_gram785_run32Rows.map Grid.ofRows
private theorem box17503_4_gram785_run32_eq : (box17503_4_gram785_run24.bind (run row17503Orientation.signs 7 0x7192976297a192a1a2517251a941)) = box17503_4_gram785_run32 := by decide +kernel

private theorem box17503_4_gram785_run : box17503_4_gram784_left.bind (run row17503Orientation.signs 39 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184954387a184a1a38193814381a0818031) = box17503_4_gram785_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184954387a184a1a38193814381a0818031 box17503_4_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184 box17503_4_gram785_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0 box17503_4_gram785_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a4 box17503_4_gram785_run24_eq (box17503_4_gram785_run32_eq))))

def box17503_4_gram785 : Tree 11 := .close 39 0x7192976297a192a1a2517251a94121a091a872969276a985a285928597a491a4954375a154a193814381725182a0215075a853a891a851a850a8a9859184954387a184a1a38193814381a0818031
private theorem box17503_4_gram785_checked : box17503_4_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram784_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram785_run (by decide +kernel)

private def box17503_4_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram784_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381a081a25151a89183a083a38193818031))).map Grid.toRows)
private def box17503_4_gram786_run0 : Option (Grid 11) := box17503_4_gram786_run0Rows.map Grid.ofRows
private theorem box17503_4_gram786_run0_eq : (box17503_4_gram784_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381a081a25151a89183a083a38193818031)) = box17503_4_gram786_run0 := by decide +kernel

private def box17503_4_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram786_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381))).map Grid.toRows)
private def box17503_4_gram786_run8 : Option (Grid 11) := box17503_4_gram786_run8Rows.map Grid.ofRows
private theorem box17503_4_gram786_run8_eq : (box17503_4_gram786_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381)) = box17503_4_gram786_run8 := by decide +kernel

private def box17503_4_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram786_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a2517251))).map Grid.toRows)
private def box17503_4_gram786_run16 : Option (Grid 11) := box17503_4_gram786_run16Rows.map Grid.ofRows
private theorem box17503_4_gram786_run16_eq : (box17503_4_gram786_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a2517251)) = box17503_4_gram786_run16 := by decide +kernel

private theorem box17503_4_gram786_run : box17503_4_gram784_right.bind (run row17503Orientation.signs 24 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381a081a25151a89183a083a38193818031) = box17503_4_gram786_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381a081a25151a89183a083a38193818031 box17503_4_gram786_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381 box17503_4_gram786_run8_eq (box17503_4_gram786_run16_eq))

def box17503_4_gram786 : Tree 11 := .close 24 0xa21021a9927697a491a492a1a2517251a94121a091a8a985954354a193814381a081a25151a89183a083a38193818031
private theorem box17503_4_gram786_checked : box17503_4_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram784_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram786_run (by decide +kernel)

def box17503_4_gram784 : Tree 11 := .split 12 0x53a874a1a37171a4745187a575a154a1a25191a851a884a1 1 8 (183961682953278) box17503_4_gram785 box17503_4_gram786
private theorem box17503_4_gram784_checked : box17503_4_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram780_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram784_run box17503_4_gram784_left_eq box17503_4_gram784_right_eq box17503_4_gram785_checked box17503_4_gram786_checked

def box17503_4_gram780 : Tree 11 := .split 2 0x91a451a4 8 10 (-81023708771913) box17503_4_gram781 box17503_4_gram784
private theorem box17503_4_gram780_checked : box17503_4_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram772_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram780_run box17503_4_gram780_left_eq box17503_4_gram780_right_eq box17503_4_gram781_checked box17503_4_gram784_checked

def box17503_4_gram772 : Tree 11 := .split 1 0x8431 1 10 (106655564436005) box17503_4_gram773 box17503_4_gram780
private theorem box17503_4_gram772_checked : box17503_4_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram764_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram772_run box17503_4_gram772_left_eq box17503_4_gram772_right_eq box17503_4_gram773_checked box17503_4_gram780_checked

def box17503_4_gram764 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram765 box17503_4_gram772
theorem box17503_4_gram764_checked : box17503_4_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram763_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram764_run box17503_4_gram764_left_eq box17503_4_gram764_right_eq box17503_4_gram765_checked box17503_4_gram772_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
