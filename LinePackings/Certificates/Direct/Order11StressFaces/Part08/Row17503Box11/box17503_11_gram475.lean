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
private def box17503_11_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram474_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram475_run0 : Option (Grid 11) := box17503_11_gram475_run0Rows.map Grid.ofRows
private theorem box17503_11_gram475_run0_eq : (box17503_11_gram474_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram475_run0 := by decide +kernel

private theorem box17503_11_gram475_run : box17503_11_gram474_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram475_run0 :=
  box17503_11_gram475_run0_eq

private def box17503_11_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram475_run0 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram475_left : Option (Grid 11) := box17503_11_gram475_leftRows.map Grid.ofRows
private theorem box17503_11_gram475_left_eq : splitChild? row17503Orientation.signs box17503_11_gram475_run0 0 0 1 10 (74612961007904) false = box17503_11_gram475_left := by decide +kernel

private def box17503_11_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram475_run0 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram475_right : Option (Grid 11) := box17503_11_gram475_rightRows.map Grid.ofRows
private theorem box17503_11_gram475_right_eq : splitChild? row17503Orientation.signs box17503_11_gram475_run0 0 0 1 10 (74612961007904) true = box17503_11_gram475_right := by decide +kernel

private theorem box17503_11_gram476_run : box17503_11_gram475_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram475_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram475_left

private def box17503_11_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram475_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram476_left : Option (Grid 11) := box17503_11_gram476_leftRows.map Grid.ofRows
private theorem box17503_11_gram476_left_eq : splitChild? row17503Orientation.signs box17503_11_gram475_left 0 0 8 10 (-74612961007905) false = box17503_11_gram476_left := by decide +kernel

private def box17503_11_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram475_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram476_right : Option (Grid 11) := box17503_11_gram476_rightRows.map Grid.ofRows
private theorem box17503_11_gram476_right_eq : splitChild? row17503Orientation.signs box17503_11_gram475_left 0 0 8 10 (-74612961007905) true = box17503_11_gram476_right := by decide +kernel

private def box17503_11_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram476_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_11_gram477_run0 : Option (Grid 11) := box17503_11_gram477_run0Rows.map Grid.ofRows
private theorem box17503_11_gram477_run0_eq : (box17503_11_gram476_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381)) = box17503_11_gram477_run0 := by decide +kernel

private def box17503_11_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram477_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram477_run8 : Option (Grid 11) := box17503_11_gram477_run8Rows.map Grid.ofRows
private theorem box17503_11_gram477_run8_eq : (box17503_11_gram477_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram477_run8 := by decide +kernel

private theorem box17503_11_gram477_run : box17503_11_gram476_left.bind (run row17503Orientation.signs 9 0xa28582a1a28582a1a25151a8518353a8a381) = box17503_11_gram477_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a1a28582a1a25151a8518353a8a381 box17503_11_gram477_run0_eq (box17503_11_gram477_run8_eq)

private def box17503_11_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram477_run8 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram477_left : Option (Grid 11) := box17503_11_gram477_leftRows.map Grid.ofRows
private theorem box17503_11_gram477_left_eq : splitChild? row17503Orientation.signs box17503_11_gram477_run8 0 0 1 8 (126722505192529) false = box17503_11_gram477_left := by decide +kernel

private def box17503_11_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram477_run8 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram477_right : Option (Grid 11) := box17503_11_gram477_rightRows.map Grid.ofRows
private theorem box17503_11_gram477_right_eq : splitChild? row17503Orientation.signs box17503_11_gram477_run8 0 0 1 8 (126722505192529) true = box17503_11_gram477_right := by decide +kernel

private def box17503_11_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram477_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_11_gram478_run0 : Option (Grid 11) := box17503_11_gram478_run0Rows.map Grid.ofRows
private theorem box17503_11_gram478_run0_eq : (box17503_11_gram477_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_11_gram478_run0 := by decide +kernel

private theorem box17503_11_gram478_run : box17503_11_gram477_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_11_gram478_run0 :=
  box17503_11_gram478_run0_eq

def box17503_11_gram478 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_11_gram478_checked : box17503_11_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram477_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram478_run (by decide +kernel)

private def box17503_11_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram477_right.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a851a8a285918487a384a182a1a3818031))).map Grid.toRows)
private def box17503_11_gram479_run0 : Option (Grid 11) := box17503_11_gram479_run0Rows.map Grid.ofRows
private theorem box17503_11_gram479_run0_eq : (box17503_11_gram477_right.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a851a8a285918487a384a182a1a3818031)) = box17503_11_gram479_run0 := by decide +kernel

private def box17503_11_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram479_run0.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a8))).map Grid.toRows)
private def box17503_11_gram479_run8 : Option (Grid 11) := box17503_11_gram479_run8Rows.map Grid.ofRows
private theorem box17503_11_gram479_run8_eq : (box17503_11_gram479_run0.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a8)) = box17503_11_gram479_run8 := by decide +kernel

private def box17503_11_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram479_run8.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083))).map Grid.toRows)
private def box17503_11_gram479_run16 : Option (Grid 11) := box17503_11_gram479_run16Rows.map Grid.ofRows
private theorem box17503_11_gram479_run16_eq : (box17503_11_gram479_run8.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083)) = box17503_11_gram479_run16 := by decide +kernel

private def box17503_11_gram479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram479_run16.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a187))).map Grid.toRows)
private def box17503_11_gram479_run24 : Option (Grid 11) := box17503_11_gram479_run24Rows.map Grid.ofRows
private theorem box17503_11_gram479_run24_eq : (box17503_11_gram479_run16.bind (run row17503Orientation.signs 8 0x9784976284a192a1a9817481a871a2517251873184a021a0a187)) = box17503_11_gram479_run24 := by decide +kernel

private def box17503_11_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram479_run24.bind (run row17503Orientation.signs 5 0x9784976284a192a1a981))).map Grid.toRows)
private def box17503_11_gram479_run32 : Option (Grid 11) := box17503_11_gram479_run32Rows.map Grid.ofRows
private theorem box17503_11_gram479_run32_eq : (box17503_11_gram479_run24.bind (run row17503Orientation.signs 5 0x9784976284a192a1a981)) = box17503_11_gram479_run32 := by decide +kernel

private theorem box17503_11_gram479_run : box17503_11_gram477_right.bind (run row17503Orientation.signs 37 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a851a8a285918487a384a182a1a3818031) = box17503_11_gram479_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a851a8a285918487a384a182a1a3818031 box17503_11_gram479_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a8 box17503_11_gram479_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083 box17503_11_gram479_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9784976284a192a1a9817481a871a2517251873184a021a0a187 box17503_11_gram479_run24_eq (box17503_11_gram479_run32_eq))))

def box17503_11_gram479 : Tree 11 := .close 37 0x9784976284a192a1a9817481a871a2517251873184a021a0a1875187a0879276a2857285918371837083817387a175a182a197814081873171a851a8a285918487a384a182a1a3818031
private theorem box17503_11_gram479_checked : box17503_11_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram477_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram479_run (by decide +kernel)

def box17503_11_gram477 : Tree 11 := .split 9 0xa28582a1a28582a1a25151a8518353a8a381 1 8 (126722505192529) box17503_11_gram478 box17503_11_gram479
private theorem box17503_11_gram477_checked : box17503_11_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram476_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram477_run box17503_11_gram477_left_eq box17503_11_gram477_right_eq box17503_11_gram478_checked box17503_11_gram479_checked

private def box17503_11_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram476_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram480_run0 : Option (Grid 11) := box17503_11_gram480_run0Rows.map Grid.ofRows
private theorem box17503_11_gram480_run0_eq : (box17503_11_gram476_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram480_run0 := by decide +kernel

private theorem box17503_11_gram480_run : box17503_11_gram476_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram480_run0 :=
  box17503_11_gram480_run0_eq

def box17503_11_gram480 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram480_checked : box17503_11_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram476_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram480_run (by decide +kernel)

def box17503_11_gram476 : Tree 11 := .split 0 0x0 8 10 (-74612961007905) box17503_11_gram477 box17503_11_gram480
private theorem box17503_11_gram476_checked : box17503_11_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram475_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram476_run box17503_11_gram476_left_eq box17503_11_gram476_right_eq box17503_11_gram477_checked box17503_11_gram480_checked

private def box17503_11_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram475_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_11_gram481_run0 : Option (Grid 11) := box17503_11_gram481_run0Rows.map Grid.ofRows
private theorem box17503_11_gram481_run0_eq : (box17503_11_gram475_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_11_gram481_run0 := by decide +kernel

private theorem box17503_11_gram481_run : box17503_11_gram475_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_11_gram481_run0 :=
  box17503_11_gram481_run0_eq

private def box17503_11_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram481_run0 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram481_left : Option (Grid 11) := box17503_11_gram481_leftRows.map Grid.ofRows
private theorem box17503_11_gram481_left_eq : splitChild? row17503Orientation.signs box17503_11_gram481_run0 0 0 8 10 (-74612961007905) false = box17503_11_gram481_left := by decide +kernel

private def box17503_11_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram481_run0 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram481_right : Option (Grid 11) := box17503_11_gram481_rightRows.map Grid.ofRows
private theorem box17503_11_gram481_right_eq : splitChild? row17503Orientation.signs box17503_11_gram481_run0 0 0 8 10 (-74612961007905) true = box17503_11_gram481_right := by decide +kernel

private def box17503_11_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram481_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_11_gram482_run0 : Option (Grid 11) := box17503_11_gram482_run0Rows.map Grid.ofRows
private theorem box17503_11_gram482_run0_eq : (box17503_11_gram481_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_11_gram482_run0 := by decide +kernel

private theorem box17503_11_gram482_run : box17503_11_gram481_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_11_gram482_run0 :=
  box17503_11_gram482_run0_eq

private def box17503_11_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram482_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram482_left : Option (Grid 11) := box17503_11_gram482_leftRows.map Grid.ofRows
private theorem box17503_11_gram482_left_eq : splitChild? row17503Orientation.signs box17503_11_gram482_run0 0 0 1 8 (126722505192529) false = box17503_11_gram482_left := by decide +kernel

private def box17503_11_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram482_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram482_right : Option (Grid 11) := box17503_11_gram482_rightRows.map Grid.ofRows
private theorem box17503_11_gram482_right_eq : splitChild? row17503Orientation.signs box17503_11_gram482_run0 0 0 1 8 (126722505192529) true = box17503_11_gram482_right := by decide +kernel

private def box17503_11_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram482_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_11_gram483_run0 : Option (Grid 11) := box17503_11_gram483_run0Rows.map Grid.ofRows
private theorem box17503_11_gram483_run0_eq : (box17503_11_gram482_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_11_gram483_run0 := by decide +kernel

private theorem box17503_11_gram483_run : box17503_11_gram482_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_11_gram483_run0 :=
  box17503_11_gram483_run0_eq

def box17503_11_gram483 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_11_gram483_checked : box17503_11_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram482_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram483_run (by decide +kernel)

private def box17503_11_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram482_right.bind (run row17503Orientation.signs 7 0x408151a870a8518384a1a0818031))).map Grid.toRows)
private def box17503_11_gram484_run0 : Option (Grid 11) := box17503_11_gram484_run0Rows.map Grid.ofRows
private theorem box17503_11_gram484_run0_eq : (box17503_11_gram482_right.bind (run row17503Orientation.signs 7 0x408151a870a8518384a1a0818031)) = box17503_11_gram484_run0 := by decide +kernel

private theorem box17503_11_gram484_run : box17503_11_gram482_right.bind (run row17503Orientation.signs 7 0x408151a870a8518384a1a0818031) = box17503_11_gram484_run0 :=
  box17503_11_gram484_run0_eq

private def box17503_11_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram484_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram484_left : Option (Grid 11) := box17503_11_gram484_leftRows.map Grid.ofRows
private theorem box17503_11_gram484_left_eq : splitChild? row17503Orientation.signs box17503_11_gram484_run0 0 0 1 10 (87089276379343) false = box17503_11_gram484_left := by decide +kernel

private def box17503_11_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram484_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram484_right : Option (Grid 11) := box17503_11_gram484_rightRows.map Grid.ofRows
private theorem box17503_11_gram484_right_eq : splitChild? row17503Orientation.signs box17503_11_gram484_run0 0 0 1 10 (87089276379343) true = box17503_11_gram484_right := by decide +kernel

private def box17503_11_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram484_left.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a08787a5a285918475a184a182a1a081a251))).map Grid.toRows)
private def box17503_11_gram485_run0 : Option (Grid 11) := box17503_11_gram485_run0Rows.map Grid.ofRows
private theorem box17503_11_gram485_run0_eq : (box17503_11_gram484_left.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a08787a5a285918475a184a182a1a081a251)) = box17503_11_gram485_run0 := by decide +kernel

private def box17503_11_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram485_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a087))).map Grid.toRows)
private def box17503_11_gram485_run8 : Option (Grid 11) := box17503_11_gram485_run8Rows.map Grid.ofRows
private theorem box17503_11_gram485_run8_eq : (box17503_11_gram485_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a087)) = box17503_11_gram485_run8 := by decide +kernel

private def box17503_11_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram485_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a28572859184))).map Grid.toRows)
private def box17503_11_gram485_run16 : Option (Grid 11) := box17503_11_gram485_run16Rows.map Grid.ofRows
private theorem box17503_11_gram485_run16_eq : (box17503_11_gram485_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a28572859184)) = box17503_11_gram485_run16 := by decide +kernel

private def box17503_11_gram485_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram485_run16.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0))).map Grid.toRows)
private def box17503_11_gram485_run24 : Option (Grid 11) := box17503_11_gram485_run24Rows.map Grid.ofRows
private theorem box17503_11_gram485_run24_eq : (box17503_11_gram485_run16.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a2519041a92121a0)) = box17503_11_gram485_run24 := by decide +kernel

private def box17503_11_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram485_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram485_run32 : Option (Grid 11) := box17503_11_gram485_run32Rows.map Grid.ofRows
private theorem box17503_11_gram485_run32_eq : (box17503_11_gram485_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram485_run32 := by decide +kernel

private theorem box17503_11_gram485_run : box17503_11_gram484_left.bind (run row17503Orientation.signs 33 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a08787a5a285918475a184a182a1a081a251) = box17503_11_gram485_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a08787a5a285918475a184a182a1a081a251 box17503_11_gram485_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a087 box17503_11_gram485_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a28572859184 box17503_11_gram485_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905295a192a140a1a2519041a92121a0 box17503_11_gram485_run24_eq (box17503_11_gram485_run32_eq))))

def box17503_11_gram485 : Tree 11 := .close 33 0x8094905295a192a140a1a2519041a92121a0a98050a85187a0879276a2857285918487a175a1978184a082a071a851a8a08787a5a285918475a184a182a1a081a251
private theorem box17503_11_gram485_checked : box17503_11_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram484_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram485_run (by decide +kernel)

private def box17503_11_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram484_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a087718387a1a25151a8918487a384a1a381a371))).map Grid.toRows)
private def box17503_11_gram486_run0 : Option (Grid 11) := box17503_11_gram486_run0Rows.map Grid.ofRows
private theorem box17503_11_gram486_run0_eq : (box17503_11_gram484_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a087718387a1a25151a8918487a384a1a381a371)) = box17503_11_gram486_run0 := by decide +kernel

private def box17503_11_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram486_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a0877183))).map Grid.toRows)
private def box17503_11_gram486_run8 : Option (Grid 11) := box17503_11_gram486_run8Rows.map Grid.ofRows
private theorem box17503_11_gram486_run8_eq : (box17503_11_gram486_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a0877183)) = box17503_11_gram486_run8 := by decide +kernel

private def box17503_11_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram486_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_11_gram486_run16 : Option (Grid 11) := box17503_11_gram486_run16Rows.map Grid.ofRows
private theorem box17503_11_gram486_run16_eq : (box17503_11_gram486_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1)) = box17503_11_gram486_run16 := by decide +kernel

private def box17503_11_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram486_run16.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_11_gram486_run24 : Option (Grid 11) := box17503_11_gram486_run24Rows.map Grid.ofRows
private theorem box17503_11_gram486_run24_eq : (box17503_11_gram486_run16.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_11_gram486_run24 := by decide +kernel

private theorem box17503_11_gram486_run : box17503_11_gram484_right.bind (run row17503Orientation.signs 27 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a087718387a1a25151a8918487a384a1a381a371) = box17503_11_gram486_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a087718387a1a25151a8918487a384a1a381a371 box17503_11_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a0877183 box17503_11_gram486_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a99276a28572859184a97475a1 box17503_11_gram486_run16_eq (box17503_11_gram486_run24_eq)))

def box17503_11_gram486 : Tree 11 := .close 27 0xa52121a05120a21021a99276a28572859184a97475a174a19781748184a082a050a8a087718387a1a25151a8918487a384a1a381a371
private theorem box17503_11_gram486_checked : box17503_11_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram484_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram486_run (by decide +kernel)

def box17503_11_gram484 : Tree 11 := .split 7 0x408151a870a8518384a1a0818031 1 10 (87089276379343) box17503_11_gram485 box17503_11_gram486
private theorem box17503_11_gram484_checked : box17503_11_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram482_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram484_run box17503_11_gram484_left_eq box17503_11_gram484_right_eq box17503_11_gram485_checked box17503_11_gram486_checked

def box17503_11_gram482 : Tree 11 := .split 3 0x53a8a083a381 1 8 (126722505192529) box17503_11_gram483 box17503_11_gram484
private theorem box17503_11_gram482_checked : box17503_11_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram481_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram482_run box17503_11_gram482_left_eq box17503_11_gram482_right_eq box17503_11_gram483_checked box17503_11_gram484_checked

private def box17503_11_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram481_right.bind (run row17503Orientation.signs 5 0x40a1a08153a8a083a381))).map Grid.toRows)
private def box17503_11_gram487_run0 : Option (Grid 11) := box17503_11_gram487_run0Rows.map Grid.ofRows
private theorem box17503_11_gram487_run0_eq : (box17503_11_gram481_right.bind (run row17503Orientation.signs 5 0x40a1a08153a8a083a381)) = box17503_11_gram487_run0 := by decide +kernel

private theorem box17503_11_gram487_run : box17503_11_gram481_right.bind (run row17503Orientation.signs 5 0x40a1a08153a8a083a381) = box17503_11_gram487_run0 :=
  box17503_11_gram487_run0_eq

private def box17503_11_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram487_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram487_left : Option (Grid 11) := box17503_11_gram487_leftRows.map Grid.ofRows
private theorem box17503_11_gram487_left_eq : splitChild? row17503Orientation.signs box17503_11_gram487_run0 0 0 1 8 (126722505192529) false = box17503_11_gram487_left := by decide +kernel

private def box17503_11_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram487_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram487_right : Option (Grid 11) := box17503_11_gram487_rightRows.map Grid.ofRows
private theorem box17503_11_gram487_right_eq : splitChild? row17503Orientation.signs box17503_11_gram487_run0 0 0 1 8 (126722505192529) true = box17503_11_gram487_right := by decide +kernel

private def box17503_11_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram487_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_11_gram488_run0 : Option (Grid 11) := box17503_11_gram488_run0Rows.map Grid.ofRows
private theorem box17503_11_gram488_run0_eq : (box17503_11_gram487_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_11_gram488_run0 := by decide +kernel

private theorem box17503_11_gram488_run : box17503_11_gram487_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_11_gram488_run0 :=
  box17503_11_gram488_run0_eq

def box17503_11_gram488 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_11_gram488_checked : box17503_11_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram487_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram488_run (by decide +kernel)

private def box17503_11_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram487_right.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a870a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram489_run0 : Option (Grid 11) := box17503_11_gram489_run0Rows.map Grid.ofRows
private theorem box17503_11_gram489_run0_eq : (box17503_11_gram487_right.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a870a8918487a3518384a1a381a0818031)) = box17503_11_gram489_run0 := by decide +kernel

private def box17503_11_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram489_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a8))).map Grid.toRows)
private def box17503_11_gram489_run8 : Option (Grid 11) := box17503_11_gram489_run8Rows.map Grid.ofRows
private theorem box17503_11_gram489_run8_eq : (box17503_11_gram489_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a8)) = box17503_11_gram489_run8 := by decide +kernel

private def box17503_11_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram489_run8.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a0))).map Grid.toRows)
private def box17503_11_gram489_run16 : Option (Grid 11) := box17503_11_gram489_run16Rows.map Grid.ofRows
private theorem box17503_11_gram489_run16_eq : (box17503_11_gram489_run8.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a0)) = box17503_11_gram489_run16 := by decide +kernel

private def box17503_11_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram489_run16.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184))).map Grid.toRows)
private def box17503_11_gram489_run24 : Option (Grid 11) := box17503_11_gram489_run24Rows.map Grid.ofRows
private theorem box17503_11_gram489_run24_eq : (box17503_11_gram489_run16.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184)) = box17503_11_gram489_run24 := by decide +kernel

private def box17503_11_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram489_run24.bind (run row17503Orientation.signs 2 0x92319321))).map Grid.toRows)
private def box17503_11_gram489_run32 : Option (Grid 11) := box17503_11_gram489_run32Rows.map Grid.ofRows
private theorem box17503_11_gram489_run32_eq : (box17503_11_gram489_run24.bind (run row17503Orientation.signs 2 0x92319321)) = box17503_11_gram489_run32 := by decide +kernel

private theorem box17503_11_gram489_run : box17503_11_gram487_right.bind (run row17503Orientation.signs 34 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a870a8918487a3518384a1a381a0818031) = box17503_11_gram489_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a870a8918487a3518384a1a381a0818031 box17503_11_gram489_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a8 box17503_11_gram489_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a0 box17503_11_gram489_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9231932121a0321021a9a0879276a28572859184 box17503_11_gram489_run24_eq (box17503_11_gram489_run32_eq))))

def box17503_11_gram489 : Tree 11 := .close 34 0x9231932121a0321021a9a0879276a28572859184a97487a174a197817481938184a082a071a8a08787a575a14081a25175a851a870a8918487a3518384a1a381a0818031
private theorem box17503_11_gram489_checked : box17503_11_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram487_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram489_run (by decide +kernel)

def box17503_11_gram487 : Tree 11 := .split 5 0x40a1a08153a8a083a381 1 8 (126722505192529) box17503_11_gram488 box17503_11_gram489
private theorem box17503_11_gram487_checked : box17503_11_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram481_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram487_run box17503_11_gram487_left_eq box17503_11_gram487_right_eq box17503_11_gram488_checked box17503_11_gram489_checked

def box17503_11_gram481 : Tree 11 := .split 1 0xa371 8 10 (-74612961007905) box17503_11_gram482 box17503_11_gram487
private theorem box17503_11_gram481_checked : box17503_11_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram475_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram481_run box17503_11_gram481_left_eq box17503_11_gram481_right_eq box17503_11_gram482_checked box17503_11_gram487_checked

def box17503_11_gram475 : Tree 11 := .split 1 0x8031 1 10 (74612961007904) box17503_11_gram476 box17503_11_gram481
theorem box17503_11_gram475_checked : box17503_11_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram474_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram475_run box17503_11_gram475_left_eq box17503_11_gram475_right_eq box17503_11_gram476_checked box17503_11_gram481_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
