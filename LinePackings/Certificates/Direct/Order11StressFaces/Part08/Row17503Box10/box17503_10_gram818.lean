module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram817_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_10_gram818_run0 : Option (Grid 11) := box17503_10_gram818_run0Rows.map Grid.ofRows
private theorem box17503_10_gram818_run0_eq : (box17503_10_gram817_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_10_gram818_run0 := by decide +kernel

private theorem box17503_10_gram818_run : box17503_10_gram817_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_10_gram818_run0 :=
  box17503_10_gram818_run0_eq

private def box17503_10_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram818_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram818_left : Option (Grid 11) := box17503_10_gram818_leftRows.map Grid.ofRows
private theorem box17503_10_gram818_left_eq : splitChild? row17503Orientation.signs box17503_10_gram818_run0 0 0 1 8 (126034387028458) false = box17503_10_gram818_left := by decide +kernel

private def box17503_10_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram818_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram818_right : Option (Grid 11) := box17503_10_gram818_rightRows.map Grid.ofRows
private theorem box17503_10_gram818_right_eq : splitChild? row17503Orientation.signs box17503_10_gram818_run0 0 0 1 8 (126034387028458) true = box17503_10_gram818_right := by decide +kernel

private def box17503_10_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram818_left.bind (run row17503Orientation.signs 7 0xa0814081a08384a1a38187318031))).map Grid.toRows)
private def box17503_10_gram819_run0 : Option (Grid 11) := box17503_10_gram819_run0Rows.map Grid.ofRows
private theorem box17503_10_gram819_run0_eq : (box17503_10_gram818_left.bind (run row17503Orientation.signs 7 0xa0814081a08384a1a38187318031)) = box17503_10_gram819_run0 := by decide +kernel

private theorem box17503_10_gram819_run : box17503_10_gram818_left.bind (run row17503Orientation.signs 7 0xa0814081a08384a1a38187318031) = box17503_10_gram819_run0 :=
  box17503_10_gram819_run0_eq

private def box17503_10_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram819_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram819_left : Option (Grid 11) := box17503_10_gram819_leftRows.map Grid.ofRows
private theorem box17503_10_gram819_left_eq : splitChild? row17503Orientation.signs box17503_10_gram819_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram819_left := by decide +kernel

private def box17503_10_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram819_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram819_right : Option (Grid 11) := box17503_10_gram819_rightRows.map Grid.ofRows
private theorem box17503_10_gram819_right_eq : splitChild? row17503Orientation.signs box17503_10_gram819_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram819_right := by decide +kernel

private def box17503_10_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram819_left.bind (run row17503Orientation.signs 8 0x4081904184a051a891845183408184a075a853a8))).map Grid.toRows)
private def box17503_10_gram820_run0 : Option (Grid 11) := box17503_10_gram820_run0Rows.map Grid.ofRows
private theorem box17503_10_gram820_run0_eq : (box17503_10_gram819_left.bind (run row17503Orientation.signs 8 0x4081904184a051a891845183408184a075a853a8)) = box17503_10_gram820_run0 := by decide +kernel

private def box17503_10_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram820_run0.bind (run row17503Orientation.signs 2 0x40819041))).map Grid.toRows)
private def box17503_10_gram820_run8 : Option (Grid 11) := box17503_10_gram820_run8Rows.map Grid.ofRows
private theorem box17503_10_gram820_run8_eq : (box17503_10_gram820_run0.bind (run row17503Orientation.signs 2 0x40819041)) = box17503_10_gram820_run8 := by decide +kernel

private theorem box17503_10_gram820_run : box17503_10_gram819_left.bind (run row17503Orientation.signs 10 0x4081904184a051a891845183408184a075a853a8) = box17503_10_gram820_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4081904184a051a891845183408184a075a853a8 box17503_10_gram820_run0_eq (box17503_10_gram820_run8_eq)

private def box17503_10_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram820_run8 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram820_left : Option (Grid 11) := box17503_10_gram820_leftRows.map Grid.ofRows
private theorem box17503_10_gram820_left_eq : splitChild? row17503Orientation.signs box17503_10_gram820_run8 0 0 1 10 (111268983051703) false = box17503_10_gram820_left := by decide +kernel

private def box17503_10_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram820_run8 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram820_right : Option (Grid 11) := box17503_10_gram820_rightRows.map Grid.ofRows
private theorem box17503_10_gram820_right_eq : splitChild? row17503Orientation.signs box17503_10_gram820_run8 0 0 1 10 (111268983051703) true = box17503_10_gram820_right := by decide +kernel

private def box17503_10_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram820_left.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a285918487a184a082a087a382a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram821_run0 : Option (Grid 11) := box17503_10_gram821_run0Rows.map Grid.ofRows
private theorem box17503_10_gram821_run0_eq : (box17503_10_gram820_left.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a285918487a184a082a087a382a1a381a081a251)) = box17503_10_gram821_run0 := by decide +kernel

private def box17503_10_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram821_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a2859184))).map Grid.toRows)
private def box17503_10_gram821_run8 : Option (Grid 11) := box17503_10_gram821_run8Rows.map Grid.ofRows
private theorem box17503_10_gram821_run8_eq : (box17503_10_gram821_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a2859184)) = box17503_10_gram821_run8 := by decide +kernel

private theorem box17503_10_gram821_run : box17503_10_gram820_left.bind (run row17503Orientation.signs 16 0x927692a172a1a981978121a0a285918487a184a082a087a382a1a381a081a251) = box17503_10_gram821_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a172a1a981978121a0a285918487a184a082a087a382a1a381a081a251 box17503_10_gram821_run0_eq (box17503_10_gram821_run8_eq)

def box17503_10_gram821 : Tree 11 := .close 16 0x927692a172a1a981978121a0a285918487a184a082a087a382a1a381a081a251
private theorem box17503_10_gram821_checked : box17503_10_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram820_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram821_run (by decide +kernel)

private def box17503_10_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram820_right.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a25184a053a851a850a887a575a1a081a371))).map Grid.toRows)
private def box17503_10_gram822_run0 : Option (Grid 11) := box17503_10_gram822_run0Rows.map Grid.ofRows
private theorem box17503_10_gram822_run0_eq : (box17503_10_gram820_right.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a25184a053a851a850a887a575a1a081a371)) = box17503_10_gram822_run0 := by decide +kernel

private def box17503_10_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram822_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a251))).map Grid.toRows)
private def box17503_10_gram822_run8 : Option (Grid 11) := box17503_10_gram822_run8Rows.map Grid.ofRows
private theorem box17503_10_gram822_run8_eq : (box17503_10_gram822_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a251)) = box17503_10_gram822_run8 := by decide +kernel

private def box17503_10_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram822_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a0))).map Grid.toRows)
private def box17503_10_gram822_run16 : Option (Grid 11) := box17503_10_gram822_run16Rows.map Grid.ofRows
private theorem box17503_10_gram822_run16_eq : (box17503_10_gram822_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a0)) = box17503_10_gram822_run16 := by decide +kernel

private def box17503_10_gram822_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram822_run16.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a2857285))).map Grid.toRows)
private def box17503_10_gram822_run24 : Option (Grid 11) := box17503_10_gram822_run24Rows.map Grid.ofRows
private theorem box17503_10_gram822_run24_eq : (box17503_10_gram822_run16.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09276a2857285)) = box17503_10_gram822_run24 := by decide +kernel

private def box17503_10_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram822_run24.bind (run row17503Orientation.signs 4 0x50a2a09250929582))).map Grid.toRows)
private def box17503_10_gram822_run32 : Option (Grid 11) := box17503_10_gram822_run32Rows.map Grid.ofRows
private theorem box17503_10_gram822_run32_eq : (box17503_10_gram822_run24.bind (run row17503Orientation.signs 4 0x50a2a09250929582)) = box17503_10_gram822_run32 := by decide +kernel

private theorem box17503_10_gram822_run : box17503_10_gram820_right.bind (run row17503Orientation.signs 36 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a25184a053a851a850a887a575a1a081a371) = box17503_10_gram822_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a25184a053a851a850a887a575a1a081a371 box17503_10_gram822_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a251 box17503_10_gram822_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a0 box17503_10_gram822_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x50a2a09250929582905292a1a98182a021a09276a2857285 box17503_10_gram822_run24_eq (box17503_10_gram822_run32_eq))))

def box17503_10_gram822 : Tree 11 := .close 36 0x50a2a09250929582905292a1a98182a021a09276a285728591849084954375a197819381438184a082a082a59184718387a154a14081a25184a053a851a850a887a575a1a081a371
private theorem box17503_10_gram822_checked : box17503_10_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram820_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram822_run (by decide +kernel)

def box17503_10_gram820 : Tree 11 := .split 10 0x4081904184a051a891845183408184a075a853a8 1 10 (111268983051703) box17503_10_gram821 box17503_10_gram822
private theorem box17503_10_gram820_checked : box17503_10_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram819_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram820_run box17503_10_gram820_left_eq box17503_10_gram820_right_eq box17503_10_gram821_checked box17503_10_gram822_checked

private def box17503_10_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram819_right.bind (run row17503Orientation.signs 8 0x51a8904151a075a850a89184a081408184a0))).map Grid.toRows)
private def box17503_10_gram823_run0 : Option (Grid 11) := box17503_10_gram823_run0Rows.map Grid.ofRows
private theorem box17503_10_gram823_run0_eq : (box17503_10_gram819_right.bind (run row17503Orientation.signs 8 0x51a8904151a075a850a89184a081408184a0)) = box17503_10_gram823_run0 := by decide +kernel

private def box17503_10_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram823_run0.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_10_gram823_run8 : Option (Grid 11) := box17503_10_gram823_run8Rows.map Grid.ofRows
private theorem box17503_10_gram823_run8_eq : (box17503_10_gram823_run0.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_10_gram823_run8 := by decide +kernel

private theorem box17503_10_gram823_run : box17503_10_gram819_right.bind (run row17503Orientation.signs 9 0x51a8904151a075a850a89184a081408184a0) = box17503_10_gram823_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a8904151a075a850a89184a081408184a0 box17503_10_gram823_run0_eq (box17503_10_gram823_run8_eq)

private def box17503_10_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram823_run8 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram823_left : Option (Grid 11) := box17503_10_gram823_leftRows.map Grid.ofRows
private theorem box17503_10_gram823_left_eq : splitChild? row17503Orientation.signs box17503_10_gram823_run8 0 0 1 10 (111268983051703) false = box17503_10_gram823_left := by decide +kernel

private def box17503_10_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram823_run8 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram823_right : Option (Grid 11) := box17503_10_gram823_rightRows.map Grid.ofRows
private theorem box17503_10_gram823_right_eq : splitChild? row17503Orientation.signs box17503_10_gram823_run8 0 0 1 10 (111268983051703) true = box17503_10_gram823_right := by decide +kernel

private def box17503_10_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram823_left.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a051a8a28587a384a182a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram824_run0 : Option (Grid 11) := box17503_10_gram824_run0Rows.map Grid.ofRows
private theorem box17503_10_gram824_run0_eq : (box17503_10_gram823_left.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a051a8a28587a384a182a1a381a081a251)) = box17503_10_gram824_run0 := by decide +kernel

private def box17503_10_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram824_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a0))).map Grid.toRows)
private def box17503_10_gram824_run8 : Option (Grid 11) := box17503_10_gram824_run8Rows.map Grid.ofRows
private theorem box17503_10_gram824_run8_eq : (box17503_10_gram824_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a0)) = box17503_10_gram824_run8 := by decide +kernel

private def box17503_10_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram824_run8.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0958050a8a0879276a285))).map Grid.toRows)
private def box17503_10_gram824_run16 : Option (Grid 11) := box17503_10_gram824_run16Rows.map Grid.ofRows
private theorem box17503_10_gram824_run16_eq : (box17503_10_gram824_run8.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0958050a8a0879276a285)) = box17503_10_gram824_run16 := by decide +kernel

private def box17503_10_gram824_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram824_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_10_gram824_run24 : Option (Grid 11) := box17503_10_gram824_run24Rows.map Grid.ofRows
private theorem box17503_10_gram824_run24_eq : (box17503_10_gram824_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_10_gram824_run24 := by decide +kernel

private theorem box17503_10_gram824_run : box17503_10_gram823_left.bind (run row17503Orientation.signs 26 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a051a8a28587a384a182a1a381a081a251) = box17503_10_gram824_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a051a8a28587a384a182a1a381a081a251 box17503_10_gram824_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a0 box17503_10_gram824_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a981a92121a0958050a8a0879276a285 box17503_10_gram824_run16_eq (box17503_10_gram824_run24_eq)))

def box17503_10_gram824 : Tree 11 := .close 26 0x905292a1a981a92121a0958050a8a0879276a28572859184908487a175a1408184a082a051a8a28587a384a182a1a381a081a251
private theorem box17503_10_gram824_checked : box17503_10_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram823_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram824_run (by decide +kernel)

private def box17503_10_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram823_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781873182a021a0a2859184718387a184a082a075a851a887a3a381a251a041))).map Grid.toRows)
private def box17503_10_gram825_run0 : Option (Grid 11) := box17503_10_gram825_run0Rows.map Grid.ofRows
private theorem box17503_10_gram825_run0_eq : (box17503_10_gram823_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781873182a021a0a2859184718387a184a082a075a851a887a3a381a251a041)) = box17503_10_gram825_run0 := by decide +kernel

private def box17503_10_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram825_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781873182a021a0a2859184718387a1))).map Grid.toRows)
private def box17503_10_gram825_run8 : Option (Grid 11) := box17503_10_gram825_run8Rows.map Grid.ofRows
private theorem box17503_10_gram825_run8_eq : (box17503_10_gram825_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781873182a021a0a2859184718387a1)) = box17503_10_gram825_run8 := by decide +kernel

private def box17503_10_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram825_run8.bind (run row17503Orientation.signs 5 0x9276728575a192a1a981))).map Grid.toRows)
private def box17503_10_gram825_run16 : Option (Grid 11) := box17503_10_gram825_run16Rows.map Grid.ofRows
private theorem box17503_10_gram825_run16_eq : (box17503_10_gram825_run8.bind (run row17503Orientation.signs 5 0x9276728575a192a1a981)) = box17503_10_gram825_run16 := by decide +kernel

private theorem box17503_10_gram825_run : box17503_10_gram823_right.bind (run row17503Orientation.signs 21 0x9276728575a192a1a9819781873182a021a0a2859184718387a184a082a075a851a887a3a381a251a041) = box17503_10_gram825_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9276728575a192a1a9819781873182a021a0a2859184718387a184a082a075a851a887a3a381a251a041 box17503_10_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9276728575a192a1a9819781873182a021a0a2859184718387a1 box17503_10_gram825_run8_eq (box17503_10_gram825_run16_eq))

def box17503_10_gram825 : Tree 11 := .close 21 0x9276728575a192a1a9819781873182a021a0a2859184718387a184a082a075a851a887a3a381a251a041
private theorem box17503_10_gram825_checked : box17503_10_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram823_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram825_run (by decide +kernel)

def box17503_10_gram823 : Tree 11 := .split 9 0x51a8904151a075a850a89184a081408184a0 1 10 (111268983051703) box17503_10_gram824 box17503_10_gram825
private theorem box17503_10_gram823_checked : box17503_10_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram819_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram823_run box17503_10_gram823_left_eq box17503_10_gram823_right_eq box17503_10_gram824_checked box17503_10_gram825_checked

def box17503_10_gram819 : Tree 11 := .split 7 0xa0814081a08384a1a38187318031 8 10 (-111268983051704) box17503_10_gram820 box17503_10_gram823
private theorem box17503_10_gram819_checked : box17503_10_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram818_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram819_run box17503_10_gram819_left_eq box17503_10_gram819_right_eq box17503_10_gram820_checked box17503_10_gram823_checked

private def box17503_10_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram818_right.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_10_gram826_run0 : Option (Grid 11) := box17503_10_gram826_run0Rows.map Grid.ofRows
private theorem box17503_10_gram826_run0_eq : (box17503_10_gram818_right.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_10_gram826_run0 := by decide +kernel

private theorem box17503_10_gram826_run : box17503_10_gram818_right.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_10_gram826_run0 :=
  box17503_10_gram826_run0_eq

private def box17503_10_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram826_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram826_left : Option (Grid 11) := box17503_10_gram826_leftRows.map Grid.ofRows
private theorem box17503_10_gram826_left_eq : splitChild? row17503Orientation.signs box17503_10_gram826_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram826_left := by decide +kernel

private def box17503_10_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram826_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram826_right : Option (Grid 11) := box17503_10_gram826_rightRows.map Grid.ofRows
private theorem box17503_10_gram826_right_eq : splitChild? row17503Orientation.signs box17503_10_gram826_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram826_right := by decide +kernel

private theorem box17503_10_gram827_run : box17503_10_gram826_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram826_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram826_left

private def box17503_10_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram826_left 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram827_left : Option (Grid 11) := box17503_10_gram827_leftRows.map Grid.ofRows
private theorem box17503_10_gram827_left_eq : splitChild? row17503Orientation.signs box17503_10_gram826_left 0 0 1 10 (111268983051703) false = box17503_10_gram827_left := by decide +kernel

private def box17503_10_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram826_left 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram827_right : Option (Grid 11) := box17503_10_gram827_rightRows.map Grid.ofRows
private theorem box17503_10_gram827_right_eq : splitChild? row17503Orientation.signs box17503_10_gram826_left 0 0 1 10 (111268983051703) true = box17503_10_gram827_right := by decide +kernel

private def box17503_10_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram827_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285904182a04081a25151a850a884a1a081))).map Grid.toRows)
private def box17503_10_gram828_run0 : Option (Grid 11) := box17503_10_gram828_run0Rows.map Grid.ofRows
private theorem box17503_10_gram828_run0_eq : (box17503_10_gram827_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285904182a04081a25151a850a884a1a081)) = box17503_10_gram828_run0 := by decide +kernel

private def box17503_10_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram828_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285))).map Grid.toRows)
private def box17503_10_gram828_run8 : Option (Grid 11) := box17503_10_gram828_run8Rows.map Grid.ofRows
private theorem box17503_10_gram828_run8_eq : (box17503_10_gram828_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285)) = box17503_10_gram828_run8 := by decide +kernel

private def box17503_10_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram828_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a190a1a941))).map Grid.toRows)
private def box17503_10_gram828_run16 : Option (Grid 11) := box17503_10_gram828_run16Rows.map Grid.ofRows
private theorem box17503_10_gram828_run16_eq : (box17503_10_gram828_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a190a1a941)) = box17503_10_gram828_run16 := by decide +kernel

private theorem box17503_10_gram828_run : box17503_10_gram827_left.bind (run row17503Orientation.signs 22 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285904182a04081a25151a850a884a1a081) = box17503_10_gram828_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285904182a04081a25151a850a884a1a081 box17503_10_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285 box17503_10_gram828_run8_eq (box17503_10_gram828_run16_eq))

def box17503_10_gram828 : Tree 11 := .close 22 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a980a285904182a04081a25151a850a884a1a081
private theorem box17503_10_gram828_checked : box17503_10_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram827_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram828_run (by decide +kernel)

private def box17503_10_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram827_right.bind (run row17503Orientation.signs 7 0x90319381a25191a851a891a451a4))).map Grid.toRows)
private def box17503_10_gram829_run0 : Option (Grid 11) := box17503_10_gram829_run0Rows.map Grid.ofRows
private theorem box17503_10_gram829_run0_eq : (box17503_10_gram827_right.bind (run row17503Orientation.signs 7 0x90319381a25191a851a891a451a4)) = box17503_10_gram829_run0 := by decide +kernel

private theorem box17503_10_gram829_run : box17503_10_gram827_right.bind (run row17503Orientation.signs 7 0x90319381a25191a851a891a451a4) = box17503_10_gram829_run0 :=
  box17503_10_gram829_run0_eq

private def box17503_10_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram829_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram829_left : Option (Grid 11) := box17503_10_gram829_leftRows.map Grid.ofRows
private theorem box17503_10_gram829_left_eq : splitChild? row17503Orientation.signs box17503_10_gram829_run0 0 0 1 8 (138186364133098) false = box17503_10_gram829_left := by decide +kernel

private def box17503_10_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram829_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram829_right : Option (Grid 11) := box17503_10_gram829_rightRows.map Grid.ofRows
private theorem box17503_10_gram829_right_eq : splitChild? row17503Orientation.signs box17503_10_gram829_run0 0 0 1 8 (138186364133098) true = box17503_10_gram829_right := by decide +kernel

private def box17503_10_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram829_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a2859084954354a1408182a053a850a884a190a1a9814381a0818031))).map Grid.toRows)
private def box17503_10_gram830_run0 : Option (Grid 11) := box17503_10_gram830_run0Rows.map Grid.ofRows
private theorem box17503_10_gram830_run0_eq : (box17503_10_gram829_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a2859084954354a1408182a053a850a884a190a1a9814381a0818031)) = box17503_10_gram830_run0 := by decide +kernel

private def box17503_10_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram830_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a2859084954354a1408182a0))).map Grid.toRows)
private def box17503_10_gram830_run8 : Option (Grid 11) := box17503_10_gram830_run8Rows.map Grid.ofRows
private theorem box17503_10_gram830_run8_eq : (box17503_10_gram830_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a2859084954354a1408182a0)) = box17503_10_gram830_run8 := by decide +kernel

private def box17503_10_gram830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram830_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_10_gram830_run16 : Option (Grid 11) := box17503_10_gram830_run16Rows.map Grid.ofRows
private theorem box17503_10_gram830_run16_eq : (box17503_10_gram830_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_10_gram830_run16 := by decide +kernel

private theorem box17503_10_gram830_run : box17503_10_gram829_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a980a2859084954354a1408182a053a850a884a190a1a9814381a0818031) = box17503_10_gram830_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a980a2859084954354a1408182a053a850a884a190a1a9814381a0818031 box17503_10_gram830_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a980a2859084954354a1408182a0 box17503_10_gram830_run8_eq (box17503_10_gram830_run16_eq))

def box17503_10_gram830 : Tree 11 := .close 20 0x809490a2905292a121a0a980a2859084954354a1408182a053a850a884a190a1a9814381a0818031
private theorem box17503_10_gram830_checked : box17503_10_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram829_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram830_run (by decide +kernel)

private def box17503_10_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram829_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a053a891a850a884a190a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram831_run0 : Option (Grid 11) := box17503_10_gram831_run0Rows.map Grid.ofRows
private theorem box17503_10_gram831_run0_eq : (box17503_10_gram829_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a053a891a850a884a190a1a981a0818031)) = box17503_10_gram831_run0 := by decide +kernel

private def box17503_10_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram831_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a0))).map Grid.toRows)
private def box17503_10_gram831_run8 : Option (Grid 11) := box17503_10_gram831_run8Rows.map Grid.ofRows
private theorem box17503_10_gram831_run8_eq : (box17503_10_gram831_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a0)) = box17503_10_gram831_run8 := by decide +kernel

private def box17503_10_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram831_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a0))).map Grid.toRows)
private def box17503_10_gram831_run16 : Option (Grid 11) := box17503_10_gram831_run16Rows.map Grid.ofRows
private theorem box17503_10_gram831_run16_eq : (box17503_10_gram831_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a0)) = box17503_10_gram831_run16 := by decide +kernel

private def box17503_10_gram831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram831_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram831_run24 : Option (Grid 11) := box17503_10_gram831_run24Rows.map Grid.ofRows
private theorem box17503_10_gram831_run24_eq : (box17503_10_gram831_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram831_run24 := by decide +kernel

private theorem box17503_10_gram831_run : box17503_10_gram829_right.bind (run row17503Orientation.signs 25 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a053a891a850a884a190a1a981a0818031) = box17503_10_gram831_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a053a891a850a884a190a1a981a0818031 box17503_10_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a0 box17503_10_gram831_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a9419180a285905292a182a021a0 box17503_10_gram831_run16_eq (box17503_10_gram831_run24_eq)))

def box17503_10_gram831 : Tree 11 := .close 25 0x809490a2a9419180a285905292a182a021a0a980a285954354a143819081408182a053a891a850a884a190a1a981a0818031
private theorem box17503_10_gram831_checked : box17503_10_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram829_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram831_run (by decide +kernel)

def box17503_10_gram829 : Tree 11 := .split 7 0x90319381a25191a851a891a451a4 1 8 (138186364133098) box17503_10_gram830 box17503_10_gram831
private theorem box17503_10_gram829_checked : box17503_10_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram827_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram829_run box17503_10_gram829_left_eq box17503_10_gram829_right_eq box17503_10_gram830_checked box17503_10_gram831_checked

def box17503_10_gram827 : Tree 11 := .split 0 0x0 1 10 (111268983051703) box17503_10_gram828 box17503_10_gram829
private theorem box17503_10_gram827_checked : box17503_10_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram826_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram827_run box17503_10_gram827_left_eq box17503_10_gram827_right_eq box17503_10_gram828_checked box17503_10_gram829_checked

private def box17503_10_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram826_right.bind (run row17503Orientation.signs 4 0x51a8518353a8a381))).map Grid.toRows)
private def box17503_10_gram832_run0 : Option (Grid 11) := box17503_10_gram832_run0Rows.map Grid.ofRows
private theorem box17503_10_gram832_run0_eq : (box17503_10_gram826_right.bind (run row17503Orientation.signs 4 0x51a8518353a8a381)) = box17503_10_gram832_run0 := by decide +kernel

private theorem box17503_10_gram832_run : box17503_10_gram826_right.bind (run row17503Orientation.signs 4 0x51a8518353a8a381) = box17503_10_gram832_run0 :=
  box17503_10_gram832_run0_eq

private def box17503_10_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram832_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram832_left : Option (Grid 11) := box17503_10_gram832_leftRows.map Grid.ofRows
private theorem box17503_10_gram832_left_eq : splitChild? row17503Orientation.signs box17503_10_gram832_run0 0 0 1 10 (111268983051703) false = box17503_10_gram832_left := by decide +kernel

private def box17503_10_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram832_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram832_right : Option (Grid 11) := box17503_10_gram832_rightRows.map Grid.ofRows
private theorem box17503_10_gram832_right_eq : splitChild? row17503Orientation.signs box17503_10_gram832_run0 0 0 1 10 (111268983051703) true = box17503_10_gram832_right := by decide +kernel

private def box17503_10_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram832_left.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1408182a087a384a1a381a081a371a251))).map Grid.toRows)
private def box17503_10_gram833_run0 : Option (Grid 11) := box17503_10_gram833_run0Rows.map Grid.ofRows
private theorem box17503_10_gram833_run0_eq : (box17503_10_gram832_left.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1408182a087a384a1a381a081a371a251)) = box17503_10_gram833_run0 := by decide +kernel

private def box17503_10_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram833_run0.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1))).map Grid.toRows)
private def box17503_10_gram833_run8 : Option (Grid 11) := box17503_10_gram833_run8Rows.map Grid.ofRows
private theorem box17503_10_gram833_run8_eq : (box17503_10_gram833_run0.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1)) = box17503_10_gram833_run8 := by decide +kernel

private def box17503_10_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram833_run8.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a0))).map Grid.toRows)
private def box17503_10_gram833_run16 : Option (Grid 11) := box17503_10_gram833_run16Rows.map Grid.ofRows
private theorem box17503_10_gram833_run16_eq : (box17503_10_gram833_run8.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a0)) = box17503_10_gram833_run16 := by decide +kernel

private def box17503_10_gram833_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram833_run16.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276))).map Grid.toRows)
private def box17503_10_gram833_run24 : Option (Grid 11) := box17503_10_gram833_run24Rows.map Grid.ofRows
private theorem box17503_10_gram833_run24_eq : (box17503_10_gram833_run16.bind (run row17503Orientation.signs 8 0x918393a2a94292a142a121a0324042989276)) = box17503_10_gram833_run24 := by decide +kernel

private def box17503_10_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram833_run24.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_10_gram833_run32 : Option (Grid 11) := box17503_10_gram833_run32Rows.map Grid.ofRows
private theorem box17503_10_gram833_run32_eq : (box17503_10_gram833_run24.bind (run row17503Orientation.signs 1 0x9183)) = box17503_10_gram833_run32 := by decide +kernel

private theorem box17503_10_gram833_run : box17503_10_gram832_left.bind (run row17503Orientation.signs 33 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1408182a087a384a1a381a081a371a251) = box17503_10_gram833_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1408182a087a384a1a381a081a371a251 box17503_10_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1 box17503_10_gram833_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a0 box17503_10_gram833_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a2a94292a142a121a0324042989276 box17503_10_gram833_run24_eq (box17503_10_gram833_run32_eq))))

def box17503_10_gram833 : Tree 11 := .close 33 0x918393a2a94292a142a121a0324042989276a28591a292a172a1a9819781438182a042a021a0a285918484a082a0a28587a1408182a087a384a1a381a081a371a251
private theorem box17503_10_gram833_checked : box17503_10_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram832_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram833_run (by decide +kernel)

private def box17503_10_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram832_right.bind (run row17503Orientation.signs 8 0xa28582a021a0a28582a0a28582a091a484a154a1a081a251))).map Grid.toRows)
private def box17503_10_gram834_run0 : Option (Grid 11) := box17503_10_gram834_run0Rows.map Grid.ofRows
private theorem box17503_10_gram834_run0_eq : (box17503_10_gram832_right.bind (run row17503Orientation.signs 8 0xa28582a021a0a28582a0a28582a091a484a154a1a081a251)) = box17503_10_gram834_run0 := by decide +kernel

private def box17503_10_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram834_run0.bind (run row17503Orientation.signs 4 0xa28582a021a0a285))).map Grid.toRows)
private def box17503_10_gram834_run8 : Option (Grid 11) := box17503_10_gram834_run8Rows.map Grid.ofRows
private theorem box17503_10_gram834_run8_eq : (box17503_10_gram834_run0.bind (run row17503Orientation.signs 4 0xa28582a021a0a285)) = box17503_10_gram834_run8 := by decide +kernel

private theorem box17503_10_gram834_run : box17503_10_gram832_right.bind (run row17503Orientation.signs 12 0xa28582a021a0a28582a0a28582a091a484a154a1a081a251) = box17503_10_gram834_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a021a0a28582a0a28582a091a484a154a1a081a251 box17503_10_gram834_run0_eq (box17503_10_gram834_run8_eq)

private def box17503_10_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram834_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram834_left : Option (Grid 11) := box17503_10_gram834_leftRows.map Grid.ofRows
private theorem box17503_10_gram834_left_eq : splitChild? row17503Orientation.signs box17503_10_gram834_run8 0 0 1 8 (138186364133098) false = box17503_10_gram834_left := by decide +kernel

private def box17503_10_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram834_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram834_right : Option (Grid 11) := box17503_10_gram834_rightRows.map Grid.ofRows
private theorem box17503_10_gram834_right_eq : splitChild? row17503Orientation.signs box17503_10_gram834_run8 0 0 1 8 (138186364133098) true = box17503_10_gram834_right := by decide +kernel

private def box17503_10_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram834_left.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084908391a284a1a9819381a08140818031))).map Grid.toRows)
private def box17503_10_gram835_run0 : Option (Grid 11) := box17503_10_gram835_run0Rows.map Grid.ofRows
private theorem box17503_10_gram835_run0_eq : (box17503_10_gram834_left.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084908391a284a1a9819381a08140818031)) = box17503_10_gram835_run0 := by decide +kernel

private def box17503_10_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram835_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084))).map Grid.toRows)
private def box17503_10_gram835_run8 : Option (Grid 11) := box17503_10_gram835_run8Rows.map Grid.ofRows
private theorem box17503_10_gram835_run8_eq : (box17503_10_gram835_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084)) = box17503_10_gram835_run8 := by decide +kernel

private def box17503_10_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram835_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a98193814381))).map Grid.toRows)
private def box17503_10_gram835_run16 : Option (Grid 11) := box17503_10_gram835_run16Rows.map Grid.ofRows
private theorem box17503_10_gram835_run16_eq : (box17503_10_gram835_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a98193814381)) = box17503_10_gram835_run16 := by decide +kernel

private def box17503_10_gram835_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram835_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_10_gram835_run24 : Option (Grid 11) := box17503_10_gram835_run24Rows.map Grid.ofRows
private theorem box17503_10_gram835_run24_eq : (box17503_10_gram835_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_10_gram835_run24 := by decide +kernel

private theorem box17503_10_gram835_run : box17503_10_gram834_left.bind (run row17503Orientation.signs 25 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084908391a284a1a9819381a08140818031) = box17503_10_gram835_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084908391a284a1a9819381a08140818031 box17503_10_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084 box17503_10_gram835_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9084409390a2a092905292a1a98193814381 box17503_10_gram835_run16_eq (box17503_10_gram835_run24_eq)))

def box17503_10_gram835 : Tree 11 := .close 25 0x9084409390a2a092905292a1a981938143819081408184a021a0958050a891849084908391a284a1a9819381a08140818031
private theorem box17503_10_gram835_checked : box17503_10_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram834_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram835_run (by decide +kernel)

private def box17503_10_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram834_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981903121a050a89184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram836_run0 : Option (Grid 11) := box17503_10_gram836_run0Rows.map Grid.ofRows
private theorem box17503_10_gram836_run0_eq : (box17503_10_gram834_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981903121a050a89184954384a193814381a08140818031)) = box17503_10_gram836_run0 := by decide +kernel

private def box17503_10_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram836_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981903121a050a8))).map Grid.toRows)
private def box17503_10_gram836_run8 : Option (Grid 11) := box17503_10_gram836_run8Rows.map Grid.ofRows
private theorem box17503_10_gram836_run8_eq : (box17503_10_gram836_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981903121a050a8)) = box17503_10_gram836_run8 := by decide +kernel

private theorem box17503_10_gram836_run : box17503_10_gram834_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a981903121a050a89184954384a193814381a08140818031) = box17503_10_gram836_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a981903121a050a89184954384a193814381a08140818031 box17503_10_gram836_run0_eq (box17503_10_gram836_run8_eq)

def box17503_10_gram836 : Tree 11 := .close 16 0x809490a2905292a1a981903121a050a89184954384a193814381a08140818031
private theorem box17503_10_gram836_checked : box17503_10_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram834_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram836_run (by decide +kernel)

def box17503_10_gram834 : Tree 11 := .split 12 0xa28582a021a0a28582a0a28582a091a484a154a1a081a251 1 8 (138186364133098) box17503_10_gram835 box17503_10_gram836
private theorem box17503_10_gram834_checked : box17503_10_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram832_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram834_run box17503_10_gram834_left_eq box17503_10_gram834_right_eq box17503_10_gram835_checked box17503_10_gram836_checked

def box17503_10_gram832 : Tree 11 := .split 4 0x51a8518353a8a381 1 10 (111268983051703) box17503_10_gram833 box17503_10_gram834
private theorem box17503_10_gram832_checked : box17503_10_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram826_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram832_run box17503_10_gram832_left_eq box17503_10_gram832_right_eq box17503_10_gram833_checked box17503_10_gram834_checked

def box17503_10_gram826 : Tree 11 := .split 4 0xa041408184a18031 8 10 (-111268983051704) box17503_10_gram827 box17503_10_gram832
private theorem box17503_10_gram826_checked : box17503_10_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram818_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram826_run box17503_10_gram826_left_eq box17503_10_gram826_right_eq box17503_10_gram827_checked box17503_10_gram832_checked

def box17503_10_gram818 : Tree 11 := .split 1 0xa371 1 8 (126034387028458) box17503_10_gram819 box17503_10_gram826
theorem box17503_10_gram818_checked : box17503_10_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram817_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram818_run box17503_10_gram818_left_eq box17503_10_gram818_right_eq box17503_10_gram819_checked box17503_10_gram826_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
