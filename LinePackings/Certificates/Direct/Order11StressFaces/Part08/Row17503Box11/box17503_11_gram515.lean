module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram515_run : box17503_11_gram514_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram514_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram514_left

private def box17503_11_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram514_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram515_left : Option (Grid 11) := box17503_11_gram515_leftRows.map Grid.ofRows
private theorem box17503_11_gram515_left_eq : splitChild? row17503Orientation.signs box17503_11_gram514_left 0 0 1 8 (175158244879040) false = box17503_11_gram515_left := by decide +kernel

private def box17503_11_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram514_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram515_right : Option (Grid 11) := box17503_11_gram515_rightRows.map Grid.ofRows
private theorem box17503_11_gram515_right_eq : splitChild? row17503Orientation.signs box17503_11_gram514_left 0 0 1 8 (175158244879040) true = box17503_11_gram515_right := by decide +kernel

private def box17503_11_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram515_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_11_gram516_run0 : Option (Grid 11) := box17503_11_gram516_run0Rows.map Grid.ofRows
private theorem box17503_11_gram516_run0_eq : (box17503_11_gram515_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_11_gram516_run0 := by decide +kernel

private theorem box17503_11_gram516_run : box17503_11_gram515_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_11_gram516_run0 :=
  box17503_11_gram516_run0_eq

private def box17503_11_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram516_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram516_left : Option (Grid 11) := box17503_11_gram516_leftRows.map Grid.ofRows
private theorem box17503_11_gram516_left_eq : splitChild? row17503Orientation.signs box17503_11_gram516_run0 0 0 1 10 (87089276379343) false = box17503_11_gram516_left := by decide +kernel

private def box17503_11_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram516_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram516_right : Option (Grid 11) := box17503_11_gram516_rightRows.map Grid.ofRows
private theorem box17503_11_gram516_right_eq : splitChild? row17503Orientation.signs box17503_11_gram516_run0 0 0 1 10 (87089276379343) true = box17503_11_gram516_right := by decide +kernel

private def box17503_11_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram516_left.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a1904175a8918487a384a140a1a381a081a371))).map Grid.toRows)
private def box17503_11_gram517_run0 : Option (Grid 11) := box17503_11_gram517_run0Rows.map Grid.ofRows
private theorem box17503_11_gram517_run0_eq : (box17503_11_gram516_left.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a1904175a8918487a384a140a1a381a081a371)) = box17503_11_gram517_run0 := by decide +kernel

private def box17503_11_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram517_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a19041))).map Grid.toRows)
private def box17503_11_gram517_run8 : Option (Grid 11) := box17503_11_gram517_run8Rows.map Grid.ofRows
private theorem box17503_11_gram517_run8_eq : (box17503_11_gram517_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a19041)) = box17503_11_gram517_run8 := by decide +kernel

private def box17503_11_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram517_run8.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a1))).map Grid.toRows)
private def box17503_11_gram517_run16 : Option (Grid 11) := box17503_11_gram517_run16Rows.map Grid.ofRows
private theorem box17503_11_gram517_run16_eq : (box17503_11_gram517_run8.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a1)) = box17503_11_gram517_run16 := by decide +kernel

private def box17503_11_gram517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram517_run16.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0))).map Grid.toRows)
private def box17503_11_gram517_run24 : Option (Grid 11) := box17503_11_gram517_run24Rows.map Grid.ofRows
private theorem box17503_11_gram517_run24_eq : (box17503_11_gram517_run16.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0)) = box17503_11_gram517_run24 := by decide +kernel

private def box17503_11_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram517_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_11_gram517_run32 : Option (Grid 11) := box17503_11_gram517_run32Rows.map Grid.ofRows
private theorem box17503_11_gram517_run32_eq : (box17503_11_gram517_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_11_gram517_run32 := by decide +kernel

private theorem box17503_11_gram517_run : box17503_11_gram516_left.bind (run row17503Orientation.signs 33 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a1904175a8918487a384a140a1a381a081a371) = box17503_11_gram517_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a1904175a8918487a384a140a1a381a081a371 box17503_11_gram517_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a19041 box17503_11_gram517_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a1 box17503_11_gram517_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276a28572a182a0a28582a021a0a28582a0 box17503_11_gram517_run24_eq (box17503_11_gram517_run32_eq))))

private def box17503_11_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram517_run32 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram517_left : Option (Grid 11) := box17503_11_gram517_leftRows.map Grid.ofRows
private theorem box17503_11_gram517_left_eq : splitChild? row17503Orientation.signs box17503_11_gram517_run32 0 0 8 10 (-87089276379344) false = box17503_11_gram517_left := by decide +kernel

private def box17503_11_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram517_run32 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram517_right : Option (Grid 11) := box17503_11_gram517_rightRows.map Grid.ofRows
private theorem box17503_11_gram517_right_eq : splitChild? row17503Orientation.signs box17503_11_gram517_run32 0 0 8 10 (-87089276379344) true = box17503_11_gram517_right := by decide +kernel

private def box17503_11_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram517_left.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a1978182a021a0a98082a5a2859184904391a284a1438184a021a0a980))).map Grid.toRows)
private def box17503_11_gram518_run0 : Option (Grid 11) := box17503_11_gram518_run0Rows.map Grid.ofRows
private theorem box17503_11_gram518_run0_eq : (box17503_11_gram517_left.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a1978182a021a0a98082a5a2859184904391a284a1438184a021a0a980)) = box17503_11_gram518_run0 := by decide +kernel

private def box17503_11_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram518_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a1978182a021a0a98082a5a285))).map Grid.toRows)
private def box17503_11_gram518_run8 : Option (Grid 11) := box17503_11_gram518_run8Rows.map Grid.ofRows
private theorem box17503_11_gram518_run8_eq : (box17503_11_gram518_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a1978182a021a0a98082a5a285)) = box17503_11_gram518_run8 := by decide +kernel

private def box17503_11_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram518_run8.bind (run row17503Orientation.signs 4 0x42989276976292a1))).map Grid.toRows)
private def box17503_11_gram518_run16 : Option (Grid 11) := box17503_11_gram518_run16Rows.map Grid.ofRows
private theorem box17503_11_gram518_run16_eq : (box17503_11_gram518_run8.bind (run row17503Orientation.signs 4 0x42989276976292a1)) = box17503_11_gram518_run16 := by decide +kernel

private theorem box17503_11_gram518_run : box17503_11_gram517_left.bind (run row17503Orientation.signs 20 0x42989276976292a172a142a1978182a021a0a98082a5a2859184904391a284a1438184a021a0a980) = box17503_11_gram518_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x42989276976292a172a142a1978182a021a0a98082a5a2859184904391a284a1438184a021a0a980 box17503_11_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x42989276976292a172a142a1978182a021a0a98082a5a285 box17503_11_gram518_run8_eq (box17503_11_gram518_run16_eq))

def box17503_11_gram518 : Tree 11 := .close 20 0x42989276976292a172a142a1978182a021a0a98082a5a2859184904391a284a1438184a021a0a980
private theorem box17503_11_gram518_checked : box17503_11_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram517_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram518_run (by decide +kernel)

private def box17503_11_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram517_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a92121a0a980a087918487a184a1a081))).map Grid.toRows)
private def box17503_11_gram519_run0 : Option (Grid 11) := box17503_11_gram519_run0Rows.map Grid.ofRows
private theorem box17503_11_gram519_run0_eq : (box17503_11_gram517_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a92121a0a980a087918487a184a1a081)) = box17503_11_gram519_run0 := by decide +kernel

private def box17503_11_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram519_run0.bind (run row17503Orientation.signs 4 0x927697a474a192a1))).map Grid.toRows)
private def box17503_11_gram519_run8 : Option (Grid 11) := box17503_11_gram519_run8Rows.map Grid.ofRows
private theorem box17503_11_gram519_run8_eq : (box17503_11_gram519_run0.bind (run row17503Orientation.signs 4 0x927697a474a192a1)) = box17503_11_gram519_run8 := by decide +kernel

private theorem box17503_11_gram519_run : box17503_11_gram517_right.bind (run row17503Orientation.signs 12 0x927697a474a192a1a92121a0a980a087918487a184a1a081) = box17503_11_gram519_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a474a192a1a92121a0a980a087918487a184a1a081 box17503_11_gram519_run0_eq (box17503_11_gram519_run8_eq)

def box17503_11_gram519 : Tree 11 := .close 12 0x927697a474a192a1a92121a0a980a087918487a184a1a081
private theorem box17503_11_gram519_checked : box17503_11_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram517_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram519_run (by decide +kernel)

def box17503_11_gram517 : Tree 11 := .split 33 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a28582a042a0a28582a040a17481a25151a85187a087708387a1904175a8918487a384a140a1a381a081a371 8 10 (-87089276379344) box17503_11_gram518 box17503_11_gram519
private theorem box17503_11_gram517_checked : box17503_11_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram516_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram517_run box17503_11_gram517_left_eq box17503_11_gram517_right_eq box17503_11_gram518_checked box17503_11_gram519_checked

private def box17503_11_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram516_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_11_gram520_run0 : Option (Grid 11) := box17503_11_gram520_run0Rows.map Grid.ofRows
private theorem box17503_11_gram520_run0_eq : (box17503_11_gram516_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_11_gram520_run0 := by decide +kernel

private theorem box17503_11_gram520_run : box17503_11_gram516_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_11_gram520_run0 :=
  box17503_11_gram520_run0_eq

private def box17503_11_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram520_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram520_left : Option (Grid 11) := box17503_11_gram520_leftRows.map Grid.ofRows
private theorem box17503_11_gram520_left_eq : splitChild? row17503Orientation.signs box17503_11_gram520_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram520_left := by decide +kernel

private def box17503_11_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram520_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram520_right : Option (Grid 11) := box17503_11_gram520_rightRows.map Grid.ofRows
private theorem box17503_11_gram520_right_eq : splitChild? row17503Orientation.signs box17503_11_gram520_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram520_right := by decide +kernel

private def box17503_11_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram520_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a087a187a575a1a25151a8a081))).map Grid.toRows)
private def box17503_11_gram521_run0 : Option (Grid 11) := box17503_11_gram521_run0Rows.map Grid.ofRows
private theorem box17503_11_gram521_run0_eq : (box17503_11_gram520_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a087a187a575a1a25151a8a081)) = box17503_11_gram521_run0 := by decide +kernel

private def box17503_11_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram521_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_11_gram521_run8 : Option (Grid 11) := box17503_11_gram521_run8Rows.map Grid.ofRows
private theorem box17503_11_gram521_run8_eq : (box17503_11_gram521_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_11_gram521_run8 := by decide +kernel

private theorem box17503_11_gram521_run : box17503_11_gram520_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a087a187a575a1a25151a8a081) = box17503_11_gram521_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a087a187a575a1a25151a8a081 box17503_11_gram521_run0_eq (box17503_11_gram521_run8_eq)

private def box17503_11_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram521_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram521_left : Option (Grid 11) := box17503_11_gram521_leftRows.map Grid.ofRows
private theorem box17503_11_gram521_left_eq : splitChild? row17503Orientation.signs box17503_11_gram521_run8 0 0 1 8 (163049309957412) false = box17503_11_gram521_left := by decide +kernel

private def box17503_11_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram521_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram521_right : Option (Grid 11) := box17503_11_gram521_rightRows.map Grid.ofRows
private theorem box17503_11_gram521_right_eq : splitChild? row17503Orientation.signs box17503_11_gram521_run8 0 0 1 8 (163049309957412) true = box17503_11_gram521_right := by decide +kernel

private def box17503_11_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram521_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781725121a051a8a285918487a184a1a081803182a0))).map Grid.toRows)
private def box17503_11_gram522_run0 : Option (Grid 11) := box17503_11_gram522_run0Rows.map Grid.ofRows
private theorem box17503_11_gram522_run0_eq : (box17503_11_gram521_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781725121a051a8a285918487a184a1a081803182a0)) = box17503_11_gram522_run0 := by decide +kernel

private def box17503_11_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram522_run0.bind (run row17503Orientation.signs 6 0x927692a1a9819781725121a0))).map Grid.toRows)
private def box17503_11_gram522_run8 : Option (Grid 11) := box17503_11_gram522_run8Rows.map Grid.ofRows
private theorem box17503_11_gram522_run8_eq : (box17503_11_gram522_run0.bind (run row17503Orientation.signs 6 0x927692a1a9819781725121a0)) = box17503_11_gram522_run8 := by decide +kernel

private theorem box17503_11_gram522_run : box17503_11_gram521_left.bind (run row17503Orientation.signs 14 0x927692a1a9819781725121a051a8a285918487a184a1a081803182a0) = box17503_11_gram522_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927692a1a9819781725121a051a8a285918487a184a1a081803182a0 box17503_11_gram522_run0_eq (box17503_11_gram522_run8_eq)

def box17503_11_gram522 : Tree 11 := .close 14 0x927692a1a9819781725121a051a8a285918487a184a1a081803182a0
private theorem box17503_11_gram522_checked : box17503_11_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram521_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram522_run (by decide +kernel)

private def box17503_11_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram521_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a053a891a851a8a285918484a1a081803182a0))).map Grid.toRows)
private def box17503_11_gram523_run0 : Option (Grid 11) := box17503_11_gram523_run0Rows.map Grid.ofRows
private theorem box17503_11_gram523_run0_eq : (box17503_11_gram521_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a053a891a851a8a285918484a1a081803182a0)) = box17503_11_gram523_run0 := by decide +kernel

private def box17503_11_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram523_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a053a8))).map Grid.toRows)
private def box17503_11_gram523_run8 : Option (Grid 11) := box17503_11_gram523_run8Rows.map Grid.ofRows
private theorem box17503_11_gram523_run8_eq : (box17503_11_gram523_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a053a8)) = box17503_11_gram523_run8 := by decide +kernel

private def box17503_11_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram523_run8.bind (run row17503Orientation.signs 5 0x92769285954397a154a1))).map Grid.toRows)
private def box17503_11_gram523_run16 : Option (Grid 11) := box17503_11_gram523_run16Rows.map Grid.ofRows
private theorem box17503_11_gram523_run16_eq : (box17503_11_gram523_run8.bind (run row17503Orientation.signs 5 0x92769285954397a154a1)) = box17503_11_gram523_run16 := by decide +kernel

private theorem box17503_11_gram523_run : box17503_11_gram521_right.bind (run row17503Orientation.signs 21 0x92769285954397a154a1a981978193814381725182a021a053a891a851a8a285918484a1a081803182a0) = box17503_11_gram523_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x92769285954397a154a1a981978193814381725182a021a053a891a851a8a285918484a1a081803182a0 box17503_11_gram523_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x92769285954397a154a1a981978193814381725182a021a053a8 box17503_11_gram523_run8_eq (box17503_11_gram523_run16_eq))

def box17503_11_gram523 : Tree 11 := .close 21 0x92769285954397a154a1a981978193814381725182a021a053a891a851a8a285918484a1a081803182a0
private theorem box17503_11_gram523_checked : box17503_11_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram521_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram523_run (by decide +kernel)

def box17503_11_gram521 : Tree 11 := .split 10 0xa28582a0a28582a087a187a575a1a25151a8a081 1 8 (163049309957412) box17503_11_gram522 box17503_11_gram523
private theorem box17503_11_gram521_checked : box17503_11_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram520_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram521_run box17503_11_gram521_left_eq box17503_11_gram521_right_eq box17503_11_gram522_checked box17503_11_gram523_checked

private def box17503_11_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram520_right.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram524_run0 : Option (Grid 11) := box17503_11_gram524_run0Rows.map Grid.ofRows
private theorem box17503_11_gram524_run0_eq : (box17503_11_gram520_right.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a154a1a25151a8918487a384a1a381a081)) = box17503_11_gram524_run0 := by decide +kernel

private def box17503_11_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram524_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a1))).map Grid.toRows)
private def box17503_11_gram524_run8 : Option (Grid 11) := box17503_11_gram524_run8Rows.map Grid.ofRows
private theorem box17503_11_gram524_run8_eq : (box17503_11_gram524_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a1)) = box17503_11_gram524_run8 := by decide +kernel

private def box17503_11_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram524_run8.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram524_run16 : Option (Grid 11) := box17503_11_gram524_run16Rows.map Grid.ofRows
private theorem box17503_11_gram524_run16_eq : (box17503_11_gram524_run8.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021a0a28582a0a285)) = box17503_11_gram524_run16 := by decide +kernel

private def box17503_11_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram524_run16.bind (run row17503Orientation.signs 2 0x9276a285))).map Grid.toRows)
private def box17503_11_gram524_run24 : Option (Grid 11) := box17503_11_gram524_run24Rows.map Grid.ofRows
private theorem box17503_11_gram524_run24_eq : (box17503_11_gram524_run16.bind (run row17503Orientation.signs 2 0x9276a285)) = box17503_11_gram524_run24 := by decide +kernel

private theorem box17503_11_gram524_run : box17503_11_gram520_right.bind (run row17503Orientation.signs 26 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a154a1a25151a8918487a384a1a381a081) = box17503_11_gram524_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a154a1a25151a8918487a384a1a381a081 box17503_11_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a1 box17503_11_gram524_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9276a28572a182a0a28582a021a0a28582a0a285 box17503_11_gram524_run16_eq (box17503_11_gram524_run24_eq)))

private def box17503_11_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram524_run24 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram524_left : Option (Grid 11) := box17503_11_gram524_leftRows.map Grid.ofRows
private theorem box17503_11_gram524_left_eq : splitChild? row17503Orientation.signs box17503_11_gram524_run24 0 0 1 8 (163049309957412) false = box17503_11_gram524_left := by decide +kernel

private def box17503_11_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram524_run24 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram524_right : Option (Grid 11) := box17503_11_gram524_rightRows.map Grid.ofRows
private theorem box17503_11_gram524_right_eq : splitChild? row17503Orientation.signs box17503_11_gram524_run24 0 0 1 8 (163049309957412) true = box17503_11_gram524_right := by decide +kernel

private def box17503_11_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram524_left.bind (run row17503Orientation.signs 8 0xa21021a9a08792769184a9747083976287a184a192a172a1a9819781803121a0))).map Grid.toRows)
private def box17503_11_gram525_run0 : Option (Grid 11) := box17503_11_gram525_run0Rows.map Grid.ofRows
private theorem box17503_11_gram525_run0_eq : (box17503_11_gram524_left.bind (run row17503Orientation.signs 8 0xa21021a9a08792769184a9747083976287a184a192a172a1a9819781803121a0)) = box17503_11_gram525_run0 := by decide +kernel

private def box17503_11_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram525_run0.bind (run row17503Orientation.signs 8 0xa21021a9a08792769184a97470839762))).map Grid.toRows)
private def box17503_11_gram525_run8 : Option (Grid 11) := box17503_11_gram525_run8Rows.map Grid.ofRows
private theorem box17503_11_gram525_run8_eq : (box17503_11_gram525_run0.bind (run row17503Orientation.signs 8 0xa21021a9a08792769184a97470839762)) = box17503_11_gram525_run8 := by decide +kernel

private theorem box17503_11_gram525_run : box17503_11_gram524_left.bind (run row17503Orientation.signs 16 0xa21021a9a08792769184a9747083976287a184a192a172a1a9819781803121a0) = box17503_11_gram525_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a9a08792769184a9747083976287a184a192a172a1a9819781803121a0 box17503_11_gram525_run0_eq (box17503_11_gram525_run8_eq)

def box17503_11_gram525 : Tree 11 := .close 16 0xa21021a9a08792769184a9747083976287a184a192a172a1a9819781803121a0
private theorem box17503_11_gram525_checked : box17503_11_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram524_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram525_run (by decide +kernel)

private def box17503_11_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram524_right.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781918491a284a1a98121a0))).map Grid.toRows)
private def box17503_11_gram526_run0 : Option (Grid 11) := box17503_11_gram526_run0Rows.map Grid.ofRows
private theorem box17503_11_gram526_run0_eq : (box17503_11_gram524_right.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781918491a284a1a98121a0)) = box17503_11_gram526_run0 := by decide +kernel

private def box17503_11_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram526_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_11_gram526_run8 : Option (Grid 11) := box17503_11_gram526_run8Rows.map Grid.ofRows
private theorem box17503_11_gram526_run8_eq : (box17503_11_gram526_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_11_gram526_run8 := by decide +kernel

private theorem box17503_11_gram526_run : box17503_11_gram524_right.bind (run row17503Orientation.signs 10 0x927697a192a1a9819781918491a284a1a98121a0) = box17503_11_gram526_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a1a9819781918491a284a1a98121a0 box17503_11_gram526_run0_eq (box17503_11_gram526_run8_eq)

def box17503_11_gram526 : Tree 11 := .close 10 0x927697a192a1a9819781918491a284a1a98121a0
private theorem box17503_11_gram526_checked : box17503_11_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram524_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram526_run (by decide +kernel)

def box17503_11_gram524 : Tree 11 := .split 26 0x9276a28572a182a0a28582a021a0a28582a0a28582a0a087918374a19381745187a175a154a1a25151a8918487a384a1a381a081 1 8 (163049309957412) box17503_11_gram525 box17503_11_gram526
private theorem box17503_11_gram524_checked : box17503_11_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram520_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram524_run box17503_11_gram524_left_eq box17503_11_gram524_right_eq box17503_11_gram525_checked box17503_11_gram526_checked

def box17503_11_gram520 : Tree 11 := .split 2 0x51a4a371 8 10 (-87089276379344) box17503_11_gram521 box17503_11_gram524
private theorem box17503_11_gram520_checked : box17503_11_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram516_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram520_run box17503_11_gram520_left_eq box17503_11_gram520_right_eq box17503_11_gram521_checked box17503_11_gram524_checked

def box17503_11_gram516 : Tree 11 := .split 3 0xa083a3818031 1 10 (87089276379343) box17503_11_gram517 box17503_11_gram520
private theorem box17503_11_gram516_checked : box17503_11_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram515_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram516_run box17503_11_gram516_left_eq box17503_11_gram516_right_eq box17503_11_gram517_checked box17503_11_gram520_checked

private def box17503_11_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram515_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_11_gram527_run0 : Option (Grid 11) := box17503_11_gram527_run0Rows.map Grid.ofRows
private theorem box17503_11_gram527_run0_eq : (box17503_11_gram515_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram527_run0 := by decide +kernel

private theorem box17503_11_gram527_run : box17503_11_gram515_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram527_run0 :=
  box17503_11_gram527_run0_eq

private def box17503_11_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram527_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram527_left : Option (Grid 11) := box17503_11_gram527_leftRows.map Grid.ofRows
private theorem box17503_11_gram527_left_eq : splitChild? row17503Orientation.signs box17503_11_gram527_run0 0 0 1 10 (87089276379343) false = box17503_11_gram527_left := by decide +kernel

private def box17503_11_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram527_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram527_right : Option (Grid 11) := box17503_11_gram527_rightRows.map Grid.ofRows
private theorem box17503_11_gram527_right_eq : splitChild? row17503Orientation.signs box17503_11_gram527_run0 0 0 1 10 (87089276379343) true = box17503_11_gram527_right := by decide +kernel

private theorem box17503_11_gram528_run : box17503_11_gram527_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram527_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram527_left

private def box17503_11_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram527_left 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram528_left : Option (Grid 11) := box17503_11_gram528_leftRows.map Grid.ofRows
private theorem box17503_11_gram528_left_eq : splitChild? row17503Orientation.signs box17503_11_gram527_left 0 0 8 10 (-87089276379344) false = box17503_11_gram528_left := by decide +kernel

private def box17503_11_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram527_left 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram528_right : Option (Grid 11) := box17503_11_gram528_rightRows.map Grid.ofRows
private theorem box17503_11_gram528_right_eq : splitChild? row17503Orientation.signs box17503_11_gram527_left 0 0 8 10 (-87089276379344) true = box17503_11_gram528_right := by decide +kernel

private def box17503_11_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram528_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_11_gram529_run0 : Option (Grid 11) := box17503_11_gram529_run0Rows.map Grid.ofRows
private theorem box17503_11_gram529_run0_eq : (box17503_11_gram528_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_11_gram529_run0 := by decide +kernel

private theorem box17503_11_gram529_run : box17503_11_gram528_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_11_gram529_run0 :=
  box17503_11_gram529_run0_eq

private def box17503_11_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram529_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram529_left : Option (Grid 11) := box17503_11_gram529_leftRows.map Grid.ofRows
private theorem box17503_11_gram529_left_eq : splitChild? row17503Orientation.signs box17503_11_gram529_run0 0 0 1 8 (187267179800668) false = box17503_11_gram529_left := by decide +kernel

private def box17503_11_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram529_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram529_right : Option (Grid 11) := box17503_11_gram529_rightRows.map Grid.ofRows
private theorem box17503_11_gram529_right_eq : splitChild? row17503Orientation.signs box17503_11_gram529_run0 0 0 1 8 (187267179800668) true = box17503_11_gram529_right := by decide +kernel

private def box17503_11_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram529_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram530_run0 : Option (Grid 11) := box17503_11_gram530_run0Rows.map Grid.ofRows
private theorem box17503_11_gram530_run0_eq : (box17503_11_gram529_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a851a850a8918487a384a1a381a0818031)) = box17503_11_gram530_run0 := by decide +kernel

private def box17503_11_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram530_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a8))).map Grid.toRows)
private def box17503_11_gram530_run8 : Option (Grid 11) := box17503_11_gram530_run8Rows.map Grid.ofRows
private theorem box17503_11_gram530_run8_eq : (box17503_11_gram530_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a8)) = box17503_11_gram530_run8 := by decide +kernel

private def box17503_11_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram530_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a09384))).map Grid.toRows)
private def box17503_11_gram530_run16 : Option (Grid 11) := box17503_11_gram530_run16Rows.map Grid.ofRows
private theorem box17503_11_gram530_run16_eq : (box17503_11_gram530_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a09384)) = box17503_11_gram530_run16 := by decide +kernel

private def box17503_11_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram530_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a072969276))).map Grid.toRows)
private def box17503_11_gram530_run24 : Option (Grid 11) := box17503_11_gram530_run24Rows.map Grid.ofRows
private theorem box17503_11_gram530_run24_eq : (box17503_11_gram530_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a072969276)) = box17503_11_gram530_run24 := by decide +kernel

private def box17503_11_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram530_run24.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_11_gram530_run32 : Option (Grid 11) := box17503_11_gram530_run32Rows.map Grid.ofRows
private theorem box17503_11_gram530_run32_eq : (box17503_11_gram530_run24.bind (run row17503Orientation.signs 1 0x9762)) = box17503_11_gram530_run32 := by decide +kernel

private theorem box17503_11_gram530_run : box17503_11_gram529_left.bind (run row17503Orientation.signs 33 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a851a850a8918487a384a1a381a0818031) = box17503_11_gram530_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a851a850a8918487a384a1a381a0818031 box17503_11_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a8 box17503_11_gram530_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a09384 box17503_11_gram530_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a1a2517251a92121a072969276 box17503_11_gram530_run24_eq (box17503_11_gram530_run32_eq))))

def box17503_11_gram530 : Tree 11 := .close 33 0x976297a192a1a2517251a92121a0729692769785a28592859543725182a021a0938487a175a154a1a9814381a251215053a851a850a8918487a384a1a381a0818031
private theorem box17503_11_gram530_checked : box17503_11_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram529_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram530_run (by decide +kernel)

private def box17503_11_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram529_right.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram531_run0 : Option (Grid 11) := box17503_11_gram531_run0Rows.map Grid.ofRows
private theorem box17503_11_gram531_run0_eq : (box17503_11_gram529_right.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031)) = box17503_11_gram531_run0 := by decide +kernel

private def box17503_11_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram531_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a8))).map Grid.toRows)
private def box17503_11_gram531_run8 : Option (Grid 11) := box17503_11_gram531_run8Rows.map Grid.ofRows
private theorem box17503_11_gram531_run8_eq : (box17503_11_gram531_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a8)) = box17503_11_gram531_run8 := by decide +kernel

private def box17503_11_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram531_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a8938490845183))).map Grid.toRows)
private def box17503_11_gram531_run16 : Option (Grid 11) := box17503_11_gram531_run16Rows.map Grid.ofRows
private theorem box17503_11_gram531_run16_eq : (box17503_11_gram531_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a8938490845183)) = box17503_11_gram531_run16 := by decide +kernel

private def box17503_11_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram531_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0))).map Grid.toRows)
private def box17503_11_gram531_run24 : Option (Grid 11) := box17503_11_gram531_run24Rows.map Grid.ofRows
private theorem box17503_11_gram531_run24_eq : (box17503_11_gram531_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0)) = box17503_11_gram531_run24 := by decide +kernel

private def box17503_11_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram531_run24.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1))).map Grid.toRows)
private def box17503_11_gram531_run32 : Option (Grid 11) := box17503_11_gram531_run32Rows.map Grid.ofRows
private theorem box17503_11_gram531_run32_eq : (box17503_11_gram531_run24.bind (run row17503Orientation.signs 8 0xa092905292a1a941a041a290a940a9204098927691a2905292a1)) = box17503_11_gram531_run32 := by decide +kernel

private def box17503_11_gram531_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram531_run32.bind (run row17503Orientation.signs 5 0xa092905292a1a941a041))).map Grid.toRows)
private def box17503_11_gram531_run40 : Option (Grid 11) := box17503_11_gram531_run40Rows.map Grid.ofRows
private theorem box17503_11_gram531_run40_eq : (box17503_11_gram531_run32.bind (run row17503Orientation.signs 5 0xa092905292a1a941a041)) = box17503_11_gram531_run40 := by decide +kernel

private theorem box17503_11_gram531_run : box17503_11_gram529_right.bind (run row17503Orientation.signs 45 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031) = box17503_11_gram531_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031 box17503_11_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a8 box17503_11_gram531_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a8938490845183 box17503_11_gram531_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0 box17503_11_gram531_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a1a941a041a290a940a9204098927691a2905292a1 box17503_11_gram531_run32_eq (box17503_11_gram531_run40_eq)))))

def box17503_11_gram531 : Tree 11 := .close 45 0xa092905292a1a941a041a290a940a9204098927691a2905292a1a2517251502121a09276a251725121a0954375a154a1a25151a893849084518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031
private theorem box17503_11_gram531_checked : box17503_11_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram529_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram531_run (by decide +kernel)

def box17503_11_gram529 : Tree 11 := .split 3 0xa04140314381 1 8 (187267179800668) box17503_11_gram530 box17503_11_gram531
private theorem box17503_11_gram529_checked : box17503_11_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram528_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram529_run box17503_11_gram529_left_eq box17503_11_gram529_right_eq box17503_11_gram530_checked box17503_11_gram531_checked

private def box17503_11_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram528_right.bind (run row17503Orientation.signs 3 0xa08384a1a381))).map Grid.toRows)
private def box17503_11_gram532_run0 : Option (Grid 11) := box17503_11_gram532_run0Rows.map Grid.ofRows
private theorem box17503_11_gram532_run0_eq : (box17503_11_gram528_right.bind (run row17503Orientation.signs 3 0xa08384a1a381)) = box17503_11_gram532_run0 := by decide +kernel

private theorem box17503_11_gram532_run : box17503_11_gram528_right.bind (run row17503Orientation.signs 3 0xa08384a1a381) = box17503_11_gram532_run0 :=
  box17503_11_gram532_run0_eq

private def box17503_11_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram532_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram532_left : Option (Grid 11) := box17503_11_gram532_leftRows.map Grid.ofRows
private theorem box17503_11_gram532_left_eq : splitChild? row17503Orientation.signs box17503_11_gram532_run0 0 0 1 8 (187267179800668) false = box17503_11_gram532_left := by decide +kernel

private def box17503_11_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram532_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram532_right : Option (Grid 11) := box17503_11_gram532_rightRows.map Grid.ofRows
private theorem box17503_11_gram532_right_eq : splitChild? row17503Orientation.signs box17503_11_gram532_run0 0 0 1 8 (187267179800668) true = box17503_11_gram532_right := by decide +kernel

private def box17503_11_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram532_left.bind (run row17503Orientation.signs 8 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram533_run0 : Option (Grid 11) := box17503_11_gram533_run0Rows.map Grid.ofRows
private theorem box17503_11_gram533_run0_eq : (box17503_11_gram532_left.bind (run row17503Orientation.signs 8 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031)) = box17503_11_gram533_run0 := by decide +kernel

private def box17503_11_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram533_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a8))).map Grid.toRows)
private def box17503_11_gram533_run8 : Option (Grid 11) := box17503_11_gram533_run8Rows.map Grid.ofRows
private theorem box17503_11_gram533_run8_eq : (box17503_11_gram533_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a8)) = box17503_11_gram533_run8 := by decide +kernel

private def box17503_11_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram533_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928597a182a09785954387a175a1))).map Grid.toRows)
private def box17503_11_gram533_run16 : Option (Grid 11) := box17503_11_gram533_run16Rows.map Grid.ofRows
private theorem box17503_11_gram533_run16_eq : (box17503_11_gram533_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928597a182a09785954387a175a1)) = box17503_11_gram533_run16 := by decide +kernel

private def box17503_11_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram533_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_11_gram533_run24 : Option (Grid 11) := box17503_11_gram533_run24Rows.map Grid.ofRows
private theorem box17503_11_gram533_run24_eq : (box17503_11_gram533_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_11_gram533_run24 := by decide +kernel

private theorem box17503_11_gram533_run : box17503_11_gram532_left.bind (run row17503Orientation.signs 26 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031) = box17503_11_gram533_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031 box17503_11_gram533_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a8 box17503_11_gram533_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285928597a182a09785954387a175a1 box17503_11_gram533_run16_eq (box17503_11_gram533_run24_eq)))

def box17503_11_gram533 : Tree 11 := .close 26 0x21a77296a285928597a182a09785954387a175a154a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_11_gram533_checked : box17503_11_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram532_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram533_run (by decide +kernel)

private def box17503_11_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram532_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941215091a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram534_run0 : Option (Grid 11) := box17503_11_gram534_run0Rows.map Grid.ofRows
private theorem box17503_11_gram534_run0_eq : (box17503_11_gram532_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941215091a851a850a8918484a1a0818031)) = box17503_11_gram534_run0 := by decide +kernel

private def box17503_11_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram534_run0.bind (run row17503Orientation.signs 8 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941))).map Grid.toRows)
private def box17503_11_gram534_run8 : Option (Grid 11) := box17503_11_gram534_run8Rows.map Grid.ofRows
private theorem box17503_11_gram534_run8_eq : (box17503_11_gram534_run0.bind (run row17503Orientation.signs 8 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941)) = box17503_11_gram534_run8 := by decide +kernel

private def box17503_11_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram534_run8.bind (run row17503Orientation.signs 8 0x927697a192a17251a941a28591a282a021a09276a285725182a0))).map Grid.toRows)
private def box17503_11_gram534_run16 : Option (Grid 11) := box17503_11_gram534_run16Rows.map Grid.ofRows
private theorem box17503_11_gram534_run16_eq : (box17503_11_gram534_run8.bind (run row17503Orientation.signs 8 0x927697a192a17251a941a28591a282a021a09276a285725182a0)) = box17503_11_gram534_run16 := by decide +kernel

private def box17503_11_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram534_run16.bind (run row17503Orientation.signs 5 0x927697a192a17251a941))).map Grid.toRows)
private def box17503_11_gram534_run24 : Option (Grid 11) := box17503_11_gram534_run24Rows.map Grid.ofRows
private theorem box17503_11_gram534_run24_eq : (box17503_11_gram534_run16.bind (run row17503Orientation.signs 5 0x927697a192a17251a941)) = box17503_11_gram534_run24 := by decide +kernel

private theorem box17503_11_gram534_run : box17503_11_gram532_right.bind (run row17503Orientation.signs 29 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941215091a851a850a8918484a1a0818031) = box17503_11_gram534_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941215091a851a850a8918484a1a0818031 box17503_11_gram534_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941 box17503_11_gram534_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a192a17251a941a28591a282a021a09276a285725182a0 box17503_11_gram534_run16_eq (box17503_11_gram534_run24_eq)))

def box17503_11_gram534 : Tree 11 := .close 29 0x927697a192a17251a941a28591a282a021a09276a285725182a021a0a28582a0a28582a075a1a251a941215091a851a850a8918484a1a0818031
private theorem box17503_11_gram534_checked : box17503_11_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram532_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram534_run (by decide +kernel)

def box17503_11_gram532 : Tree 11 := .split 3 0xa08384a1a381 1 8 (187267179800668) box17503_11_gram533 box17503_11_gram534
private theorem box17503_11_gram532_checked : box17503_11_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram528_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram532_run box17503_11_gram532_left_eq box17503_11_gram532_right_eq box17503_11_gram533_checked box17503_11_gram534_checked

def box17503_11_gram528 : Tree 11 := .split 0 0x0 8 10 (-87089276379344) box17503_11_gram529 box17503_11_gram532
private theorem box17503_11_gram528_checked : box17503_11_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram527_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram528_run box17503_11_gram528_left_eq box17503_11_gram528_right_eq box17503_11_gram529_checked box17503_11_gram532_checked

private def box17503_11_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram527_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_11_gram535_run0 : Option (Grid 11) := box17503_11_gram535_run0Rows.map Grid.ofRows
private theorem box17503_11_gram535_run0_eq : (box17503_11_gram527_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_11_gram535_run0 := by decide +kernel

private theorem box17503_11_gram535_run : box17503_11_gram527_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_11_gram535_run0 :=
  box17503_11_gram535_run0_eq

private def box17503_11_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram535_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram535_left : Option (Grid 11) := box17503_11_gram535_leftRows.map Grid.ofRows
private theorem box17503_11_gram535_left_eq : splitChild? row17503Orientation.signs box17503_11_gram535_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram535_left := by decide +kernel

private def box17503_11_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram535_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram535_right : Option (Grid 11) := box17503_11_gram535_rightRows.map Grid.ofRows
private theorem box17503_11_gram535_right_eq : splitChild? row17503Orientation.signs box17503_11_gram535_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram535_right := by decide +kernel

private def box17503_11_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram535_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1))).map Grid.toRows)
private def box17503_11_gram536_run0 : Option (Grid 11) := box17503_11_gram536_run0Rows.map Grid.ofRows
private theorem box17503_11_gram536_run0_eq : (box17503_11_gram535_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1)) = box17503_11_gram536_run0 := by decide +kernel

private theorem box17503_11_gram536_run : box17503_11_gram535_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1) = box17503_11_gram536_run0 :=
  box17503_11_gram536_run0_eq

private def box17503_11_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram536_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram536_left : Option (Grid 11) := box17503_11_gram536_leftRows.map Grid.ofRows
private theorem box17503_11_gram536_left_eq : splitChild? row17503Orientation.signs box17503_11_gram536_run0 0 0 1 8 (187267179800668) false = box17503_11_gram536_left := by decide +kernel

private def box17503_11_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram536_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram536_right : Option (Grid 11) := box17503_11_gram536_rightRows.map Grid.ofRows
private theorem box17503_11_gram536_right_eq : splitChild? row17503Orientation.signs box17503_11_gram536_run0 0 0 1 8 (187267179800668) true = box17503_11_gram536_right := by decide +kernel

private def box17503_11_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram536_left.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a25121a0a25121a075a1a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram537_run0 : Option (Grid 11) := box17503_11_gram537_run0Rows.map Grid.ofRows
private theorem box17503_11_gram537_run0_eq : (box17503_11_gram536_left.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a25121a0a25121a075a1a25151a8918484a1a0818031)) = box17503_11_gram537_run0 := by decide +kernel

private def box17503_11_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram537_run0.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a25121a0a251))).map Grid.toRows)
private def box17503_11_gram537_run8 : Option (Grid 11) := box17503_11_gram537_run8Rows.map Grid.ofRows
private theorem box17503_11_gram537_run8_eq : (box17503_11_gram537_run0.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a25121a0a251)) = box17503_11_gram537_run8 := by decide +kernel

private theorem box17503_11_gram537_run : box17503_11_gram536_left.bind (run row17503Orientation.signs 16 0x9276a285725182a021a0a25121a0a25121a075a1a25151a8918484a1a0818031) = box17503_11_gram537_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9276a285725182a021a0a25121a0a25121a075a1a25151a8918484a1a0818031 box17503_11_gram537_run0_eq (box17503_11_gram537_run8_eq)

private def box17503_11_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram537_run8 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram537_left : Option (Grid 11) := box17503_11_gram537_leftRows.map Grid.ofRows
private theorem box17503_11_gram537_left_eq : splitChild? row17503Orientation.signs box17503_11_gram537_run8 0 0 1 10 (93327434065063) false = box17503_11_gram537_left := by decide +kernel

private def box17503_11_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram537_run8 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram537_right : Option (Grid 11) := box17503_11_gram537_rightRows.map Grid.ofRows
private theorem box17503_11_gram537_right_eq : splitChild? row17503Orientation.signs box17503_11_gram537_run8 0 0 1 10 (93327434065063) true = box17503_11_gram537_right := by decide +kernel

private def box17503_11_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram537_left.bind (run row17503Orientation.signs 8 0x21a72197729692769184976297a184a192a17251a94121a0))).map Grid.toRows)
private def box17503_11_gram538_run0 : Option (Grid 11) := box17503_11_gram538_run0Rows.map Grid.ofRows
private theorem box17503_11_gram538_run0_eq : (box17503_11_gram537_left.bind (run row17503Orientation.signs 8 0x21a72197729692769184976297a184a192a17251a94121a0)) = box17503_11_gram538_run0 := by decide +kernel

private def box17503_11_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram538_run0.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_11_gram538_run8 : Option (Grid 11) := box17503_11_gram538_run8Rows.map Grid.ofRows
private theorem box17503_11_gram538_run8_eq : (box17503_11_gram538_run0.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_11_gram538_run8 := by decide +kernel

private theorem box17503_11_gram538_run : box17503_11_gram537_left.bind (run row17503Orientation.signs 12 0x21a72197729692769184976297a184a192a17251a94121a0) = box17503_11_gram538_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a72197729692769184976297a184a192a17251a94121a0 box17503_11_gram538_run0_eq (box17503_11_gram538_run8_eq)

def box17503_11_gram538 : Tree 11 := .close 12 0x21a72197729692769184976297a184a192a17251a94121a0
private theorem box17503_11_gram538_checked : box17503_11_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram537_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram538_run (by decide +kernel)

private def box17503_11_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram537_right.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a081a941))).map Grid.toRows)
private def box17503_11_gram539_run0 : Option (Grid 11) := box17503_11_gram539_run0Rows.map Grid.ofRows
private theorem box17503_11_gram539_run0_eq : (box17503_11_gram537_right.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a081a941)) = box17503_11_gram539_run0 := by decide +kernel

private theorem box17503_11_gram539_run : box17503_11_gram537_right.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a081a941) = box17503_11_gram539_run0 :=
  box17503_11_gram539_run0_eq

def box17503_11_gram539 : Tree 11 := .close 8 0xa21021a99276918497a184a1a081a941
private theorem box17503_11_gram539_checked : box17503_11_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram537_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram539_run (by decide +kernel)

def box17503_11_gram537 : Tree 11 := .split 16 0x9276a285725182a021a0a25121a0a25121a075a1a25151a8918484a1a0818031 1 10 (93327434065063) box17503_11_gram538 box17503_11_gram539
private theorem box17503_11_gram537_checked : box17503_11_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram536_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram537_run box17503_11_gram537_left_eq box17503_11_gram537_right_eq box17503_11_gram538_checked box17503_11_gram539_checked

private def box17503_11_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram536_right.bind (run row17503Orientation.signs 8 0x90a1a9419041403191a84381a0818031))).map Grid.toRows)
private def box17503_11_gram540_run0 : Option (Grid 11) := box17503_11_gram540_run0Rows.map Grid.ofRows
private theorem box17503_11_gram540_run0_eq : (box17503_11_gram536_right.bind (run row17503Orientation.signs 8 0x90a1a9419041403191a84381a0818031)) = box17503_11_gram540_run0 := by decide +kernel

private theorem box17503_11_gram540_run : box17503_11_gram536_right.bind (run row17503Orientation.signs 8 0x90a1a9419041403191a84381a0818031) = box17503_11_gram540_run0 :=
  box17503_11_gram540_run0_eq

private def box17503_11_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram540_run0 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram540_left : Option (Grid 11) := box17503_11_gram540_leftRows.map Grid.ofRows
private theorem box17503_11_gram540_left_eq : splitChild? row17503Orientation.signs box17503_11_gram540_run0 0 0 1 10 (93327434065063) false = box17503_11_gram540_left := by decide +kernel

private def box17503_11_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram540_run0 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram540_right : Option (Grid 11) := box17503_11_gram540_rightRows.map Grid.ofRows
private theorem box17503_11_gram540_right_eq : splitChild? row17503Orientation.signs box17503_11_gram540_run0 0 0 1 10 (93327434065063) true = box17503_11_gram540_right := by decide +kernel

private def box17503_11_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram540_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_11_gram541_run0 : Option (Grid 11) := box17503_11_gram541_run0Rows.map Grid.ofRows
private theorem box17503_11_gram541_run0_eq : (box17503_11_gram540_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081)) = box17503_11_gram541_run0 := by decide +kernel

private def box17503_11_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram541_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1))).map Grid.toRows)
private def box17503_11_gram541_run8 : Option (Grid 11) := box17503_11_gram541_run8Rows.map Grid.ofRows
private theorem box17503_11_gram541_run8_eq : (box17503_11_gram541_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1)) = box17503_11_gram541_run8 := by decide +kernel

private theorem box17503_11_gram541_run : box17503_11_gram540_left.bind (run row17503Orientation.signs 16 0xa21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081) = box17503_11_gram541_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081 box17503_11_gram541_run0_eq (box17503_11_gram541_run8_eq)

def box17503_11_gram541 : Tree 11 := .close 16 0xa21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081
private theorem box17503_11_gram541_checked : box17503_11_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram540_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram541_run (by decide +kernel)

private def box17503_11_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram540_right.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a851a850a891a451a484a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram542_run0 : Option (Grid 11) := box17503_11_gram542_run0Rows.map Grid.ofRows
private theorem box17503_11_gram542_run0_eq : (box17503_11_gram540_right.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a851a850a891a451a484a140a1a381a081)) = box17503_11_gram542_run0 := by decide +kernel

private def box17503_11_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram542_run0.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a8))).map Grid.toRows)
private def box17503_11_gram542_run8 : Option (Grid 11) := box17503_11_gram542_run8Rows.map Grid.ofRows
private theorem box17503_11_gram542_run8_eq : (box17503_11_gram542_run0.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a8)) = box17503_11_gram542_run8 := by decide +kernel

private def box17503_11_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram542_run8.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a1))).map Grid.toRows)
private def box17503_11_gram542_run16 : Option (Grid 11) := box17503_11_gram542_run16Rows.map Grid.ofRows
private theorem box17503_11_gram542_run16_eq : (box17503_11_gram542_run8.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a1)) = box17503_11_gram542_run16 := by decide +kernel

private def box17503_11_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram542_run16.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0))).map Grid.toRows)
private def box17503_11_gram542_run24 : Option (Grid 11) := box17503_11_gram542_run24Rows.map Grid.ofRows
private theorem box17503_11_gram542_run24_eq : (box17503_11_gram542_run16.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0)) = box17503_11_gram542_run24 := by decide +kernel

private def box17503_11_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram542_run24.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a09380))).map Grid.toRows)
private def box17503_11_gram542_run32 : Option (Grid 11) := box17503_11_gram542_run32Rows.map Grid.ofRows
private theorem box17503_11_gram542_run32_eq : (box17503_11_gram542_run24.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a09380)) = box17503_11_gram542_run32 := by decide +kernel

private def box17503_11_gram542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram542_run32.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294))).map Grid.toRows)
private def box17503_11_gram542_run40 : Option (Grid 11) := box17503_11_gram542_run40Rows.map Grid.ofRows
private theorem box17503_11_gram542_run40_eq : (box17503_11_gram542_run32.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294)) = box17503_11_gram542_run40 := by decide +kernel

private def box17503_11_gram542_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram542_run40.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a041))).map Grid.toRows)
private def box17503_11_gram542_run48 : Option (Grid 11) := box17503_11_gram542_run48Rows.map Grid.ofRows
private theorem box17503_11_gram542_run48_eq : (box17503_11_gram542_run40.bind (run row17503Orientation.signs 8 0x80949072976292a170a1a2517251a041)) = box17503_11_gram542_run48 := by decide +kernel

private theorem box17503_11_gram542_run : box17503_11_gram540_right.bind (run row17503Orientation.signs 56 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a851a850a891a451a484a140a1a381a081) = box17503_11_gram542_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a851a850a891a451a484a140a1a381a081 box17503_11_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a8 box17503_11_gram542_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a1 box17503_11_gram542_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0 box17503_11_gram542_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a09380 box17503_11_gram542_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x80949072976292a170a1a2517251a04140312130431032104098729692763294 box17503_11_gram542_run40_eq (box17503_11_gram542_run48_eq))))))

def box17503_11_gram542 : Tree 11 := .close 56 0x80949072976292a170a1a2517251a04140312130431032104098729692763294905292a142a1a2517251502121a093809276905292a1a25172514251502121a0927690849543a251725121a0938497a175a154a14381a251a941215053a891a851a850a891a451a484a140a1a381a081
private theorem box17503_11_gram542_checked : box17503_11_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram540_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram542_run (by decide +kernel)

def box17503_11_gram540 : Tree 11 := .split 8 0x90a1a9419041403191a84381a0818031 1 10 (93327434065063) box17503_11_gram541 box17503_11_gram542
private theorem box17503_11_gram540_checked : box17503_11_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram536_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram540_run box17503_11_gram540_left_eq box17503_11_gram540_right_eq box17503_11_gram541_checked box17503_11_gram542_checked

def box17503_11_gram536 : Tree 11 := .split 5 0xa0414031438191a884a1 1 8 (187267179800668) box17503_11_gram537 box17503_11_gram540
private theorem box17503_11_gram536_checked : box17503_11_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram535_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram536_run box17503_11_gram536_left_eq box17503_11_gram536_right_eq box17503_11_gram537_checked box17503_11_gram540_checked

private def box17503_11_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram535_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram543_run0 : Option (Grid 11) := box17503_11_gram543_run0Rows.map Grid.ofRows
private theorem box17503_11_gram543_run0_eq : (box17503_11_gram535_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram543_run0 := by decide +kernel

private theorem box17503_11_gram543_run : box17503_11_gram535_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram543_run0 :=
  box17503_11_gram543_run0_eq

private def box17503_11_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram543_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram543_left : Option (Grid 11) := box17503_11_gram543_leftRows.map Grid.ofRows
private theorem box17503_11_gram543_left_eq : splitChild? row17503Orientation.signs box17503_11_gram543_run0 0 0 1 8 (187267179800668) false = box17503_11_gram543_left := by decide +kernel

private def box17503_11_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram543_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram543_right : Option (Grid 11) := box17503_11_gram543_rightRows.map Grid.ofRows
private theorem box17503_11_gram543_right_eq : splitChild? row17503Orientation.signs box17503_11_gram543_run0 0 0 1 8 (187267179800668) true = box17503_11_gram543_right := by decide +kernel

private def box17503_11_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram543_left.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram544_run0 : Option (Grid 11) := box17503_11_gram544_run0Rows.map Grid.ofRows
private theorem box17503_11_gram544_run0_eq : (box17503_11_gram543_left.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a850a89384918484a1a3814381a0818031)) = box17503_11_gram544_run0 := by decide +kernel

private def box17503_11_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram544_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a8))).map Grid.toRows)
private def box17503_11_gram544_run8 : Option (Grid 11) := box17503_11_gram544_run8Rows.map Grid.ofRows
private theorem box17503_11_gram544_run8_eq : (box17503_11_gram544_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a8)) = box17503_11_gram544_run8 := by decide +kernel

private def box17503_11_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram544_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a1))).map Grid.toRows)
private def box17503_11_gram544_run16 : Option (Grid 11) := box17503_11_gram544_run16Rows.map Grid.ofRows
private theorem box17503_11_gram544_run16_eq : (box17503_11_gram544_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a1)) = box17503_11_gram544_run16 := by decide +kernel

private def box17503_11_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram544_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a28592857251))).map Grid.toRows)
private def box17503_11_gram544_run24 : Option (Grid 11) := box17503_11_gram544_run24Rows.map Grid.ofRows
private theorem box17503_11_gram544_run24_eq : (box17503_11_gram544_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a28592857251)) = box17503_11_gram544_run24 := by decide +kernel

private def box17503_11_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram544_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762))).map Grid.toRows)
private def box17503_11_gram544_run32 : Option (Grid 11) := box17503_11_gram544_run32Rows.map Grid.ofRows
private theorem box17503_11_gram544_run32_eq : (box17503_11_gram544_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762)) = box17503_11_gram544_run32 := by decide +kernel

private def box17503_11_gram544_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram544_run32.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a985928591729762))).map Grid.toRows)
private def box17503_11_gram544_run40 : Option (Grid 11) := box17503_11_gram544_run40Rows.map Grid.ofRows
private theorem box17503_11_gram544_run40_eq : (box17503_11_gram544_run32.bind (run row17503Orientation.signs 8 0x976297a192a1a971a980a9407296a985928591729762)) = box17503_11_gram544_run40 := by decide +kernel

private def box17503_11_gram544_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram544_run40.bind (run row17503Orientation.signs 3 0x976297a192a1))).map Grid.toRows)
private def box17503_11_gram544_run48 : Option (Grid 11) := box17503_11_gram544_run48Rows.map Grid.ofRows
private theorem box17503_11_gram544_run48_eq : (box17503_11_gram544_run40.bind (run row17503Orientation.signs 3 0x976297a192a1)) = box17503_11_gram544_run48 := by decide +kernel

private theorem box17503_11_gram544_run : box17503_11_gram543_left.bind (run row17503Orientation.signs 51 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a850a89384918484a1a3814381a0818031) = box17503_11_gram544_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a850a89384918484a1a3814381a0818031 box17503_11_gram544_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a8 box17503_11_gram544_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a1 box17503_11_gram544_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a28592857251 box17503_11_gram544_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762 box17503_11_gram544_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x976297a192a1a971a980a9407296a985928591729762 box17503_11_gram544_run40_eq (box17503_11_gram544_run48_eq))))))

def box17503_11_gram544 : Tree 11 := .close 51 0x976297a192a1a971a980a9407296a9859285917297629052957121a072969276a28592859762725182a021a072969276a2859285725182a021a0a2859543904382a0938475a154a143814081a2519031215053a851a850a89384918484a1a3814381a0818031
private theorem box17503_11_gram544_checked : box17503_11_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram543_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram544_run (by decide +kernel)

private def box17503_11_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram543_right.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a851a850a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram545_run0 : Option (Grid 11) := box17503_11_gram545_run0Rows.map Grid.ofRows
private theorem box17503_11_gram545_run0_eq : (box17503_11_gram543_right.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a851a850a890a4918484a140a1a0818031)) = box17503_11_gram545_run0 := by decide +kernel

private def box17503_11_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram545_run0.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a8))).map Grid.toRows)
private def box17503_11_gram545_run8 : Option (Grid 11) := box17503_11_gram545_run8Rows.map Grid.ofRows
private theorem box17503_11_gram545_run8_eq : (box17503_11_gram545_run0.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a8)) = box17503_11_gram545_run8 := by decide +kernel

private def box17503_11_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram545_run8.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a0))).map Grid.toRows)
private def box17503_11_gram545_run16 : Option (Grid 11) := box17503_11_gram545_run16Rows.map Grid.ofRows
private theorem box17503_11_gram545_run16_eq : (box17503_11_gram545_run8.bind (run row17503Orientation.signs 8 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a0)) = box17503_11_gram545_run16 := by decide +kernel

private def box17503_11_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram545_run16.bind (run row17503Orientation.signs 6 0x9276a285725182a021a0a285))).map Grid.toRows)
private def box17503_11_gram545_run24 : Option (Grid 11) := box17503_11_gram545_run24Rows.map Grid.ofRows
private theorem box17503_11_gram545_run24_eq : (box17503_11_gram545_run16.bind (run row17503Orientation.signs 6 0x9276a285725182a021a0a285)) = box17503_11_gram545_run24 := by decide +kernel

private theorem box17503_11_gram545_run : box17503_11_gram543_right.bind (run row17503Orientation.signs 30 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a851a850a890a4918484a140a1a0818031) = box17503_11_gram545_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a851a850a890a4918484a140a1a0818031 box17503_11_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a8 box17503_11_gram545_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a0 box17503_11_gram545_run16_eq (box17503_11_gram545_run24_eq)))

private def box17503_11_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram545_run24 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram545_left : Option (Grid 11) := box17503_11_gram545_leftRows.map Grid.ofRows
private theorem box17503_11_gram545_left_eq : splitChild? row17503Orientation.signs box17503_11_gram545_run24 0 0 1 10 (93327434065063) false = box17503_11_gram545_left := by decide +kernel

private def box17503_11_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram545_run24 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram545_right : Option (Grid 11) := box17503_11_gram545_rightRows.map Grid.ofRows
private theorem box17503_11_gram545_right_eq : splitChild? row17503Orientation.signs box17503_11_gram545_run24 0 0 1 10 (93327434065063) true = box17503_11_gram545_right := by decide +kernel

private def box17503_11_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram545_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927632949384918497a184a192a142a1a2517251a94121a0))).map Grid.toRows)
private def box17503_11_gram546_run0 : Option (Grid 11) := box17503_11_gram546_run0Rows.map Grid.ofRows
private theorem box17503_11_gram546_run0_eq : (box17503_11_gram545_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927632949384918497a184a192a142a1a2517251a94121a0)) = box17503_11_gram546_run0 := by decide +kernel

private def box17503_11_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram546_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276329493849184))).map Grid.toRows)
private def box17503_11_gram546_run8 : Option (Grid 11) := box17503_11_gram546_run8Rows.map Grid.ofRows
private theorem box17503_11_gram546_run8_eq : (box17503_11_gram546_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276329493849184)) = box17503_11_gram546_run8 := by decide +kernel

private def box17503_11_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram546_run8.bind (run row17503Orientation.signs 2 0xa5212130))).map Grid.toRows)
private def box17503_11_gram546_run16 : Option (Grid 11) := box17503_11_gram546_run16Rows.map Grid.ofRows
private theorem box17503_11_gram546_run16_eq : (box17503_11_gram546_run8.bind (run row17503Orientation.signs 2 0xa5212130)) = box17503_11_gram546_run16 := by decide +kernel

private theorem box17503_11_gram546_run : box17503_11_gram545_left.bind (run row17503Orientation.signs 18 0xa52121305120a210321021a9927632949384918497a184a192a142a1a2517251a94121a0) = box17503_11_gram546_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa52121305120a210321021a9927632949384918497a184a192a142a1a2517251a94121a0 box17503_11_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121305120a210321021a99276329493849184 box17503_11_gram546_run8_eq (box17503_11_gram546_run16_eq))

def box17503_11_gram546 : Tree 11 := .close 18 0xa52121305120a210321021a9927632949384918497a184a192a142a1a2517251a94121a0
private theorem box17503_11_gram546_checked : box17503_11_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram545_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram546_run (by decide +kernel)

private def box17503_11_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram545_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a851a89276918497a184a140a1a081a941))).map Grid.toRows)
private def box17503_11_gram547_run0 : Option (Grid 11) := box17503_11_gram547_run0Rows.map Grid.ofRows
private theorem box17503_11_gram547_run0_eq : (box17503_11_gram545_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a851a89276918497a184a140a1a081a941)) = box17503_11_gram547_run0 := by decide +kernel

private def box17503_11_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram547_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a8))).map Grid.toRows)
private def box17503_11_gram547_run8 : Option (Grid 11) := box17503_11_gram547_run8Rows.map Grid.ofRows
private theorem box17503_11_gram547_run8_eq : (box17503_11_gram547_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a8)) = box17503_11_gram547_run8 := by decide +kernel

private theorem box17503_11_gram547_run : box17503_11_gram545_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a251a94121a091a851a89276918497a184a140a1a081a941) = box17503_11_gram547_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a251a94121a091a851a89276918497a184a140a1a081a941 box17503_11_gram547_run0_eq (box17503_11_gram547_run8_eq)

def box17503_11_gram547 : Tree 11 := .close 16 0x809490a2905292a1a251a94121a091a851a89276918497a184a140a1a081a941
private theorem box17503_11_gram547_checked : box17503_11_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram545_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram547_run (by decide +kernel)

def box17503_11_gram545 : Tree 11 := .split 30 0x9276a285725182a021a0a28582a0a28582a0a25121a0a25142a021a097a175a190a14381a251a941215091a851a850a890a4918484a140a1a0818031 1 10 (93327434065063) box17503_11_gram546 box17503_11_gram547
private theorem box17503_11_gram545_checked : box17503_11_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram543_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram545_run box17503_11_gram545_left_eq box17503_11_gram545_right_eq box17503_11_gram546_checked box17503_11_gram547_checked

def box17503_11_gram543 : Tree 11 := .split 2 0xa083a381 1 8 (187267179800668) box17503_11_gram544 box17503_11_gram545
private theorem box17503_11_gram543_checked : box17503_11_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram535_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram543_run box17503_11_gram543_left_eq box17503_11_gram543_right_eq box17503_11_gram544_checked box17503_11_gram545_checked

def box17503_11_gram535 : Tree 11 := .split 1 0x51a4 8 10 (-87089276379344) box17503_11_gram536 box17503_11_gram543
private theorem box17503_11_gram535_checked : box17503_11_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram527_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram535_run box17503_11_gram535_left_eq box17503_11_gram535_right_eq box17503_11_gram536_checked box17503_11_gram543_checked

def box17503_11_gram527 : Tree 11 := .split 1 0x8431 1 10 (87089276379343) box17503_11_gram528 box17503_11_gram535
private theorem box17503_11_gram527_checked : box17503_11_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram515_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram527_run box17503_11_gram527_left_eq box17503_11_gram527_right_eq box17503_11_gram528_checked box17503_11_gram535_checked

def box17503_11_gram515 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram516 box17503_11_gram527
theorem box17503_11_gram515_checked : box17503_11_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram514_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram515_run box17503_11_gram515_left_eq box17503_11_gram515_right_eq box17503_11_gram516_checked box17503_11_gram527_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
