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
private theorem box17503_11_gram548_run : box17503_11_gram514_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram514_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram514_right

private def box17503_11_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram514_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram548_left : Option (Grid 11) := box17503_11_gram548_leftRows.map Grid.ofRows
private theorem box17503_11_gram548_left_eq : splitChild? row17503Orientation.signs box17503_11_gram514_right 0 0 1 8 (175158244879040) false = box17503_11_gram548_left := by decide +kernel

private def box17503_11_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram514_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram548_right : Option (Grid 11) := box17503_11_gram548_rightRows.map Grid.ofRows
private theorem box17503_11_gram548_right_eq : splitChild? row17503Orientation.signs box17503_11_gram514_right 0 0 1 8 (175158244879040) true = box17503_11_gram548_right := by decide +kernel

private def box17503_11_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram548_left.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_11_gram549_run0 : Option (Grid 11) := box17503_11_gram549_run0Rows.map Grid.ofRows
private theorem box17503_11_gram549_run0_eq : (box17503_11_gram548_left.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031)) = box17503_11_gram549_run0 := by decide +kernel

private theorem box17503_11_gram549_run : box17503_11_gram548_left.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031) = box17503_11_gram549_run0 :=
  box17503_11_gram549_run0_eq

private def box17503_11_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram549_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram549_left : Option (Grid 11) := box17503_11_gram549_leftRows.map Grid.ofRows
private theorem box17503_11_gram549_left_eq : splitChild? row17503Orientation.signs box17503_11_gram549_run0 0 0 1 10 (87089276379343) false = box17503_11_gram549_left := by decide +kernel

private def box17503_11_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram549_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram549_right : Option (Grid 11) := box17503_11_gram549_rightRows.map Grid.ofRows
private theorem box17503_11_gram549_right_eq : splitChild? row17503Orientation.signs box17503_11_gram549_run0 0 0 1 10 (87089276379343) true = box17503_11_gram549_right := by decide +kernel

private def box17503_11_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram549_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram550_run0 : Option (Grid 11) := box17503_11_gram550_run0Rows.map Grid.ofRows
private theorem box17503_11_gram550_run0_eq : (box17503_11_gram549_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a154a1a25151a8918487a384a1a381a081)) = box17503_11_gram550_run0 := by decide +kernel

private def box17503_11_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram550_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a1))).map Grid.toRows)
private def box17503_11_gram550_run8 : Option (Grid 11) := box17503_11_gram550_run8Rows.map Grid.ofRows
private theorem box17503_11_gram550_run8_eq : (box17503_11_gram550_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a1)) = box17503_11_gram550_run8 := by decide +kernel

private def box17503_11_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram550_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1))).map Grid.toRows)
private def box17503_11_gram550_run16 : Option (Grid 11) := box17503_11_gram550_run16Rows.map Grid.ofRows
private theorem box17503_11_gram550_run16_eq : (box17503_11_gram550_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1)) = box17503_11_gram550_run16 := by decide +kernel

private theorem box17503_11_gram550_run : box17503_11_gram549_left.bind (run row17503Orientation.signs 23 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a154a1a25151a8918487a384a1a381a081) = box17503_11_gram550_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a154a1a25151a8918487a384a1a381a081 box17503_11_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a1 box17503_11_gram550_run8_eq (box17503_11_gram550_run16_eq))

def box17503_11_gram550 : Tree 11 := .close 23 0xa21021a99276a2857285a97475a174a19781745182a075a871a8a08787a154a1a25151a8918487a384a1a381a081
private theorem box17503_11_gram550_checked : box17503_11_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram549_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram550_run (by decide +kernel)

private def box17503_11_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram549_right.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183708387a153a8918487a384a1a381a371))).map Grid.toRows)
private def box17503_11_gram551_run0 : Option (Grid 11) := box17503_11_gram551_run0Rows.map Grid.ofRows
private theorem box17503_11_gram551_run0_eq : (box17503_11_gram549_right.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183708387a153a8918487a384a1a381a371)) = box17503_11_gram551_run0 := by decide +kernel

private def box17503_11_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram551_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183))).map Grid.toRows)
private def box17503_11_gram551_run8 : Option (Grid 11) := box17503_11_gram551_run8Rows.map Grid.ofRows
private theorem box17503_11_gram551_run8_eq : (box17503_11_gram551_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183)) = box17503_11_gram551_run8 := by decide +kernel

private def box17503_11_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram551_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a17481))).map Grid.toRows)
private def box17503_11_gram551_run16 : Option (Grid 11) := box17503_11_gram551_run16Rows.map Grid.ofRows
private theorem box17503_11_gram551_run16_eq : (box17503_11_gram551_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a17481)) = box17503_11_gram551_run16 := by decide +kernel

private def box17503_11_gram551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram551_run16.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0))).map Grid.toRows)
private def box17503_11_gram551_run24 : Option (Grid 11) := box17503_11_gram551_run24Rows.map Grid.ofRows
private theorem box17503_11_gram551_run24_eq : (box17503_11_gram551_run16.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0)) = box17503_11_gram551_run24 := by decide +kernel

private def box17503_11_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram551_run24.bind (run row17503Orientation.signs 6 0x729697a492a1a92121a09276))).map Grid.toRows)
private def box17503_11_gram551_run32 : Option (Grid 11) := box17503_11_gram551_run32Rows.map Grid.ofRows
private theorem box17503_11_gram551_run32_eq : (box17503_11_gram551_run24.bind (run row17503Orientation.signs 6 0x729697a492a1a92121a09276)) = box17503_11_gram551_run32 := by decide +kernel

private theorem box17503_11_gram551_run : box17503_11_gram549_right.bind (run row17503Orientation.signs 38 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183708387a153a8918487a384a1a381a371) = box17503_11_gram551_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183708387a153a8918487a384a1a381a371 box17503_11_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183 box17503_11_gram551_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a17481 box17503_11_gram551_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0 box17503_11_gram551_run24_eq (box17503_11_gram551_run32_eq))))

def box17503_11_gram551 : Tree 11 := .close 38 0x729697a492a1a92121a09276a28572859184a97475a1978184a082a0a28582a05187918375a174a140a174819381a25175a871a851a8a08791835183708387a153a8918487a384a1a381a371
private theorem box17503_11_gram551_checked : box17503_11_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram549_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram551_run (by decide +kernel)

def box17503_11_gram549 : Tree 11 := .split 6 0x5183a08153a8a083a3818031 1 10 (87089276379343) box17503_11_gram550 box17503_11_gram551
private theorem box17503_11_gram549_checked : box17503_11_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram548_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram549_run box17503_11_gram549_left_eq box17503_11_gram549_right_eq box17503_11_gram550_checked box17503_11_gram551_checked

private def box17503_11_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram548_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_11_gram552_run0 : Option (Grid 11) := box17503_11_gram552_run0Rows.map Grid.ofRows
private theorem box17503_11_gram552_run0_eq : (box17503_11_gram548_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_11_gram552_run0 := by decide +kernel

private theorem box17503_11_gram552_run : box17503_11_gram548_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_11_gram552_run0 :=
  box17503_11_gram552_run0_eq

private def box17503_11_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram552_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram552_left : Option (Grid 11) := box17503_11_gram552_leftRows.map Grid.ofRows
private theorem box17503_11_gram552_left_eq : splitChild? row17503Orientation.signs box17503_11_gram552_run0 0 0 1 10 (87089276379343) false = box17503_11_gram552_left := by decide +kernel

private def box17503_11_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram552_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram552_right : Option (Grid 11) := box17503_11_gram552_rightRows.map Grid.ofRows
private theorem box17503_11_gram552_right_eq : splitChild? row17503Orientation.signs box17503_11_gram552_run0 0 0 1 10 (87089276379343) true = box17503_11_gram552_right := by decide +kernel

private def box17503_11_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram552_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram553_run0 : Option (Grid 11) := box17503_11_gram553_run0Rows.map Grid.ofRows
private theorem box17503_11_gram553_run0_eq : (box17503_11_gram552_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram553_run0 := by decide +kernel

private theorem box17503_11_gram553_run : box17503_11_gram552_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram553_run0 :=
  box17503_11_gram553_run0_eq

private def box17503_11_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram553_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram553_left : Option (Grid 11) := box17503_11_gram553_leftRows.map Grid.ofRows
private theorem box17503_11_gram553_left_eq : splitChild? row17503Orientation.signs box17503_11_gram553_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram553_left := by decide +kernel

private def box17503_11_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram553_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram553_right : Option (Grid 11) := box17503_11_gram553_rightRows.map Grid.ofRows
private theorem box17503_11_gram553_right_eq : splitChild? row17503Orientation.signs box17503_11_gram553_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram553_right := by decide +kernel

private def box17503_11_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram553_left.bind (run row17503Orientation.signs 8 0x75a887a1745187a575a154a1a25151a884a1))).map Grid.toRows)
private def box17503_11_gram554_run0 : Option (Grid 11) := box17503_11_gram554_run0Rows.map Grid.ofRows
private theorem box17503_11_gram554_run0_eq : (box17503_11_gram553_left.bind (run row17503Orientation.signs 8 0x75a887a1745187a575a154a1a25151a884a1)) = box17503_11_gram554_run0 := by decide +kernel

private def box17503_11_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram554_run0.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_11_gram554_run8 : Option (Grid 11) := box17503_11_gram554_run8Rows.map Grid.ofRows
private theorem box17503_11_gram554_run8_eq : (box17503_11_gram554_run0.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_11_gram554_run8 := by decide +kernel

private theorem box17503_11_gram554_run : box17503_11_gram553_left.bind (run row17503Orientation.signs 9 0x75a887a1745187a575a154a1a25151a884a1) = box17503_11_gram554_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a887a1745187a575a154a1a25151a884a1 box17503_11_gram554_run0_eq (box17503_11_gram554_run8_eq)

private def box17503_11_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram554_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram554_left : Option (Grid 11) := box17503_11_gram554_leftRows.map Grid.ofRows
private theorem box17503_11_gram554_left_eq : splitChild? row17503Orientation.signs box17503_11_gram554_run8 0 0 1 8 (187267179800668) false = box17503_11_gram554_left := by decide +kernel

private def box17503_11_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram554_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram554_right : Option (Grid 11) := box17503_11_gram554_rightRows.map Grid.ofRows
private theorem box17503_11_gram554_right_eq : splitChild? row17503Orientation.signs box17503_11_gram554_run8 0 0 1 8 (187267179800668) true = box17503_11_gram554_right := by decide +kernel

private def box17503_11_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram554_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8a08791849183708387a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram555_run0 : Option (Grid 11) := box17503_11_gram555_run0Rows.map Grid.ofRows
private theorem box17503_11_gram555_run0_eq : (box17503_11_gram554_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8a08791849183708387a184a1a0818031)) = box17503_11_gram555_run0 := by decide +kernel

private def box17503_11_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram555_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8))).map Grid.toRows)
private def box17503_11_gram555_run8 : Option (Grid 11) := box17503_11_gram555_run8Rows.map Grid.ofRows
private theorem box17503_11_gram555_run8_eq : (box17503_11_gram555_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8)) = box17503_11_gram555_run8 := by decide +kernel

private def box17503_11_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram555_run8.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a2857285a974))).map Grid.toRows)
private def box17503_11_gram555_run16 : Option (Grid 11) := box17503_11_gram555_run16Rows.map Grid.ofRows
private theorem box17503_11_gram555_run16_eq : (box17503_11_gram555_run8.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a2857285a974)) = box17503_11_gram555_run16 := by decide +kernel

private theorem box17503_11_gram555_run : box17503_11_gram554_left.bind (run row17503Orientation.signs 23 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8a08791849183708387a184a1a0818031) = box17503_11_gram555_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8a08791849183708387a184a1a0818031 box17503_11_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8 box17503_11_gram555_run8_eq (box17503_11_gram555_run16_eq))

def box17503_11_gram555 : Tree 11 := .close 23 0xa21021a9a0879276a2857285a97497a175a174a1a981978182a051a870a8a08791849183708387a184a1a0818031
private theorem box17503_11_gram555_checked : box17503_11_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram555_run (by decide +kernel)

private def box17503_11_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram554_right.bind (run row17503Orientation.signs 8 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram556_run0 : Option (Grid 11) := box17503_11_gram556_run0Rows.map Grid.ofRows
private theorem box17503_11_gram556_run0_eq : (box17503_11_gram554_right.bind (run row17503Orientation.signs 8 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a850a89384918484a1a3814381a0818031)) = box17503_11_gram556_run0 := by decide +kernel

private def box17503_11_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram556_run0.bind (run row17503Orientation.signs 8 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a8))).map Grid.toRows)
private def box17503_11_gram556_run8 : Option (Grid 11) := box17503_11_gram556_run8Rows.map Grid.ofRows
private theorem box17503_11_gram556_run8_eq : (box17503_11_gram556_run0.bind (run row17503Orientation.signs 8 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a8)) = box17503_11_gram556_run8 := by decide +kernel

private def box17503_11_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram556_run8.bind (run row17503Orientation.signs 8 0x5081502121a0512021a99276a28597a17251a94182a021a09785a285))).map Grid.toRows)
private def box17503_11_gram556_run16 : Option (Grid 11) := box17503_11_gram556_run16Rows.map Grid.ofRows
private theorem box17503_11_gram556_run16_eq : (box17503_11_gram556_run8.bind (run row17503Orientation.signs 8 0x5081502121a0512021a99276a28597a17251a94182a021a09785a285)) = box17503_11_gram556_run16 := by decide +kernel

private def box17503_11_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram556_run16.bind (run row17503Orientation.signs 6 0x5081502121a0512021a99276))).map Grid.toRows)
private def box17503_11_gram556_run24 : Option (Grid 11) := box17503_11_gram556_run24Rows.map Grid.ofRows
private theorem box17503_11_gram556_run24_eq : (box17503_11_gram556_run16.bind (run row17503Orientation.signs 6 0x5081502121a0512021a99276)) = box17503_11_gram556_run24 := by decide +kernel

private theorem box17503_11_gram556_run : box17503_11_gram554_right.bind (run row17503Orientation.signs 30 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a850a89384918484a1a3814381a0818031) = box17503_11_gram556_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a850a89384918484a1a3814381a0818031 box17503_11_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a8 box17503_11_gram556_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x5081502121a0512021a99276a28597a17251a94182a021a09785a285 box17503_11_gram556_run16_eq (box17503_11_gram556_run24_eq)))

def box17503_11_gram556 : Tree 11 := .close 30 0x5081502121a0512021a99276a28597a17251a94182a021a09785a2859183954375a154a1438182a053a851a850a89384918484a1a3814381a0818031
private theorem box17503_11_gram556_checked : box17503_11_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram554_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram556_run (by decide +kernel)

def box17503_11_gram554 : Tree 11 := .split 9 0x75a887a1745187a575a154a1a25151a884a1 1 8 (187267179800668) box17503_11_gram555 box17503_11_gram556
private theorem box17503_11_gram554_checked : box17503_11_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram553_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram554_run box17503_11_gram554_left_eq box17503_11_gram554_right_eq box17503_11_gram555_checked box17503_11_gram556_checked

private def box17503_11_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram553_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a25175a854a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram557_run0 : Option (Grid 11) := box17503_11_gram557_run0Rows.map Grid.ofRows
private theorem box17503_11_gram557_run0_eq : (box17503_11_gram553_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a25175a854a851a8918487a384a1a381a081)) = box17503_11_gram557_run0 := by decide +kernel

private def box17503_11_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram557_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a251))).map Grid.toRows)
private def box17503_11_gram557_run8 : Option (Grid 11) := box17503_11_gram557_run8Rows.map Grid.ofRows
private theorem box17503_11_gram557_run8_eq : (box17503_11_gram557_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a251)) = box17503_11_gram557_run8 := by decide +kernel

private def box17503_11_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram557_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a09183))).map Grid.toRows)
private def box17503_11_gram557_run16 : Option (Grid 11) := box17503_11_gram557_run16Rows.map Grid.ofRows
private theorem box17503_11_gram557_run16_eq : (box17503_11_gram557_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a09183)) = box17503_11_gram557_run16 := by decide +kernel

private def box17503_11_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram557_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28591839381))).map Grid.toRows)
private def box17503_11_gram557_run24 : Option (Grid 11) := box17503_11_gram557_run24Rows.map Grid.ofRows
private theorem box17503_11_gram557_run24_eq : (box17503_11_gram557_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28591839381)) = box17503_11_gram557_run24 := by decide +kernel

private def box17503_11_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram557_run24.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a28591839381))).map Grid.toRows)
private def box17503_11_gram557_run32 : Option (Grid 11) := box17503_11_gram557_run32Rows.map Grid.ofRows
private theorem box17503_11_gram557_run32_eq : (box17503_11_gram557_run24.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a28591839381)) = box17503_11_gram557_run32 := by decide +kernel

private def box17503_11_gram557_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram557_run32.bind (run row17503Orientation.signs 3 0xa28591839381))).map Grid.toRows)
private def box17503_11_gram557_run40 : Option (Grid 11) := box17503_11_gram557_run40Rows.map Grid.ofRows
private theorem box17503_11_gram557_run40_eq : (box17503_11_gram557_run32.bind (run row17503Orientation.signs 3 0xa28591839381)) = box17503_11_gram557_run40 := by decide +kernel

private theorem box17503_11_gram557_run : box17503_11_gram553_right.bind (run row17503Orientation.signs 43 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a25175a854a851a8918487a384a1a381a081) = box17503_11_gram557_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a25175a854a851a8918487a384a1a381a081 box17503_11_gram557_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a251 box17503_11_gram557_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a09183 box17503_11_gram557_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28591839381 box17503_11_gram557_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa2859183938182a0a2859183938182a0a28591839381 box17503_11_gram557_run32_eq (box17503_11_gram557_run40_eq)))))

private def box17503_11_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram557_run40 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram557_left : Option (Grid 11) := box17503_11_gram557_leftRows.map Grid.ofRows
private theorem box17503_11_gram557_left_eq : splitChild? row17503Orientation.signs box17503_11_gram557_run40 0 0 1 8 (187267179800668) false = box17503_11_gram557_left := by decide +kernel

private def box17503_11_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram557_run40 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram557_right : Option (Grid 11) := box17503_11_gram557_rightRows.map Grid.ofRows
private theorem box17503_11_gram557_right_eq : splitChild? row17503Orientation.signs box17503_11_gram557_run40 0 0 1 8 (187267179800668) true = box17503_11_gram557_right := by decide +kernel

private def box17503_11_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram557_left.bind (run row17503Orientation.signs 8 0x512021a951a850a8927672859184a97487a184a19781a081))).map Grid.toRows)
private def box17503_11_gram558_run0 : Option (Grid 11) := box17503_11_gram558_run0Rows.map Grid.ofRows
private theorem box17503_11_gram558_run0_eq : (box17503_11_gram557_left.bind (run row17503Orientation.signs 8 0x512021a951a850a8927672859184a97487a184a19781a081)) = box17503_11_gram558_run0 := by decide +kernel

private def box17503_11_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram558_run0.bind (run row17503Orientation.signs 4 0x512021a951a850a8))).map Grid.toRows)
private def box17503_11_gram558_run8 : Option (Grid 11) := box17503_11_gram558_run8Rows.map Grid.ofRows
private theorem box17503_11_gram558_run8_eq : (box17503_11_gram558_run0.bind (run row17503Orientation.signs 4 0x512021a951a850a8)) = box17503_11_gram558_run8 := by decide +kernel

private theorem box17503_11_gram558_run : box17503_11_gram557_left.bind (run row17503Orientation.signs 12 0x512021a951a850a8927672859184a97487a184a19781a081) = box17503_11_gram558_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512021a951a850a8927672859184a97487a184a19781a081 box17503_11_gram558_run0_eq (box17503_11_gram558_run8_eq)

def box17503_11_gram558 : Tree 11 := .close 12 0x512021a951a850a8927672859184a97487a184a19781a081
private theorem box17503_11_gram558_checked : box17503_11_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram557_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram558_run (by decide +kernel)

private def box17503_11_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram557_right.bind (run row17503Orientation.signs 8 0x729697a192a19781a2517251a94121a051a8a2859184918384a19381a081803182a0))).map Grid.toRows)
private def box17503_11_gram559_run0 : Option (Grid 11) := box17503_11_gram559_run0Rows.map Grid.ofRows
private theorem box17503_11_gram559_run0_eq : (box17503_11_gram557_right.bind (run row17503Orientation.signs 8 0x729697a192a19781a2517251a94121a051a8a2859184918384a19381a081803182a0)) = box17503_11_gram559_run0 := by decide +kernel

private def box17503_11_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram559_run0.bind (run row17503Orientation.signs 8 0x729697a192a19781a2517251a94121a051a8))).map Grid.toRows)
private def box17503_11_gram559_run8 : Option (Grid 11) := box17503_11_gram559_run8Rows.map Grid.ofRows
private theorem box17503_11_gram559_run8_eq : (box17503_11_gram559_run0.bind (run row17503Orientation.signs 8 0x729697a192a19781a2517251a94121a051a8)) = box17503_11_gram559_run8 := by decide +kernel

private def box17503_11_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram559_run8.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_11_gram559_run16 : Option (Grid 11) := box17503_11_gram559_run16Rows.map Grid.ofRows
private theorem box17503_11_gram559_run16_eq : (box17503_11_gram559_run8.bind (run row17503Orientation.signs 1 0x7296)) = box17503_11_gram559_run16 := by decide +kernel

private theorem box17503_11_gram559_run : box17503_11_gram557_right.bind (run row17503Orientation.signs 17 0x729697a192a19781a2517251a94121a051a8a2859184918384a19381a081803182a0) = box17503_11_gram559_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x729697a192a19781a2517251a94121a051a8a2859184918384a19381a081803182a0 box17503_11_gram559_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x729697a192a19781a2517251a94121a051a8 box17503_11_gram559_run8_eq (box17503_11_gram559_run16_eq))

def box17503_11_gram559 : Tree 11 := .close 17 0x729697a192a19781a2517251a94121a051a8a2859184918384a19381a081803182a0
private theorem box17503_11_gram559_checked : box17503_11_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram557_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram559_run (by decide +kernel)

def box17503_11_gram557 : Tree 11 := .split 43 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a28582a0a28582a0918374a171a8a087708387a175a17451a25175a854a851a8918487a384a1a381a081 1 8 (187267179800668) box17503_11_gram558 box17503_11_gram559
private theorem box17503_11_gram557_checked : box17503_11_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram553_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram557_run box17503_11_gram557_left_eq box17503_11_gram557_right_eq box17503_11_gram558_checked box17503_11_gram559_checked

def box17503_11_gram553 : Tree 11 := .split 2 0xa083a381 8 10 (-62136645636466) box17503_11_gram554 box17503_11_gram557
private theorem box17503_11_gram553_checked : box17503_11_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram552_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram553_run box17503_11_gram553_left_eq box17503_11_gram553_right_eq box17503_11_gram554_checked box17503_11_gram557_checked

private def box17503_11_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram552_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_11_gram560_run0 : Option (Grid 11) := box17503_11_gram560_run0Rows.map Grid.ofRows
private theorem box17503_11_gram560_run0_eq : (box17503_11_gram552_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_11_gram560_run0 := by decide +kernel

private theorem box17503_11_gram560_run : box17503_11_gram552_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_11_gram560_run0 :=
  box17503_11_gram560_run0_eq

private def box17503_11_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram560_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram560_left : Option (Grid 11) := box17503_11_gram560_leftRows.map Grid.ofRows
private theorem box17503_11_gram560_left_eq : splitChild? row17503Orientation.signs box17503_11_gram560_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram560_left := by decide +kernel

private def box17503_11_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram560_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram560_right : Option (Grid 11) := box17503_11_gram560_rightRows.map Grid.ofRows
private theorem box17503_11_gram560_right_eq : splitChild? row17503Orientation.signs box17503_11_gram560_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram560_right := by decide +kernel

private def box17503_11_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram560_left.bind (run row17503Orientation.signs 8 0xa0879183708387a1745187a5938475a154a1438151a8918484a1))).map Grid.toRows)
private def box17503_11_gram561_run0 : Option (Grid 11) := box17503_11_gram561_run0Rows.map Grid.ofRows
private theorem box17503_11_gram561_run0_eq : (box17503_11_gram560_left.bind (run row17503Orientation.signs 8 0xa0879183708387a1745187a5938475a154a1438151a8918484a1)) = box17503_11_gram561_run0 := by decide +kernel

private def box17503_11_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram561_run0.bind (run row17503Orientation.signs 5 0xa0879183708387a17451))).map Grid.toRows)
private def box17503_11_gram561_run8 : Option (Grid 11) := box17503_11_gram561_run8Rows.map Grid.ofRows
private theorem box17503_11_gram561_run8_eq : (box17503_11_gram561_run0.bind (run row17503Orientation.signs 5 0xa0879183708387a17451)) = box17503_11_gram561_run8 := by decide +kernel

private theorem box17503_11_gram561_run : box17503_11_gram560_left.bind (run row17503Orientation.signs 13 0xa0879183708387a1745187a5938475a154a1438151a8918484a1) = box17503_11_gram561_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa0879183708387a1745187a5938475a154a1438151a8918484a1 box17503_11_gram561_run0_eq (box17503_11_gram561_run8_eq)

private def box17503_11_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram561_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram561_left : Option (Grid 11) := box17503_11_gram561_leftRows.map Grid.ofRows
private theorem box17503_11_gram561_left_eq : splitChild? row17503Orientation.signs box17503_11_gram561_run8 0 0 1 8 (187267179800668) false = box17503_11_gram561_left := by decide +kernel

private def box17503_11_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram561_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram561_right : Option (Grid 11) := box17503_11_gram561_rightRows.map Grid.ofRows
private theorem box17503_11_gram561_right_eq : splitChild? row17503Orientation.signs box17503_11_gram561_run8 0 0 1 8 (187267179800668) true = box17503_11_gram561_right := by decide +kernel

private def box17503_11_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram561_left.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram562_run0 : Option (Grid 11) := box17503_11_gram562_run0Rows.map Grid.ofRows
private theorem box17503_11_gram562_run0_eq : (box17503_11_gram561_left.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a89184918387a184a1a3819381a0818031)) = box17503_11_gram562_run0 := by decide +kernel

private def box17503_11_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram562_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a8))).map Grid.toRows)
private def box17503_11_gram562_run8 : Option (Grid 11) := box17503_11_gram562_run8Rows.map Grid.ofRows
private theorem box17503_11_gram562_run8_eq : (box17503_11_gram562_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a8)) = box17503_11_gram562_run8 := by decide +kernel

private def box17503_11_gram562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram562_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a1))).map Grid.toRows)
private def box17503_11_gram562_run16 : Option (Grid 11) := box17503_11_gram562_run16Rows.map Grid.ofRows
private theorem box17503_11_gram562_run16_eq : (box17503_11_gram562_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a1)) = box17503_11_gram562_run16 := by decide +kernel

private def box17503_11_gram562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram562_run16.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276))).map Grid.toRows)
private def box17503_11_gram562_run24 : Option (Grid 11) := box17503_11_gram562_run24Rows.map Grid.ofRows
private theorem box17503_11_gram562_run24_eq : (box17503_11_gram562_run16.bind (run row17503Orientation.signs 8 0x9276928597a49543a92182a021a09276)) = box17503_11_gram562_run24 := by decide +kernel

private theorem box17503_11_gram562_run : box17503_11_gram561_left.bind (run row17503Orientation.signs 32 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a89184918387a184a1a3819381a0818031) = box17503_11_gram562_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a89184918387a184a1a3819381a0818031 box17503_11_gram562_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a8 box17503_11_gram562_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a1 box17503_11_gram562_run16_eq (box17503_11_gram562_run24_eq)))

def box17503_11_gram562 : Tree 11 := .close 32 0x9276928597a49543a92182a021a09276a28597819381725182a021a0918375a154a193814381a251215053a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_11_gram562_checked : box17503_11_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram561_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram562_run (by decide +kernel)

private def box17503_11_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram561_right.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031215051a850a89384918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram563_run0 : Option (Grid 11) := box17503_11_gram563_run0Rows.map Grid.ofRows
private theorem box17503_11_gram563_run0_eq : (box17503_11_gram561_right.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031215051a850a89384918484a1a0818031)) = box17503_11_gram563_run0 := by decide +kernel

private def box17503_11_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram563_run0.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031))).map Grid.toRows)
private def box17503_11_gram563_run8 : Option (Grid 11) := box17503_11_gram563_run8Rows.map Grid.ofRows
private theorem box17503_11_gram563_run8_eq : (box17503_11_gram563_run0.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031)) = box17503_11_gram563_run8 := by decide +kernel

private def box17503_11_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram563_run8.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram563_run16 : Option (Grid 11) := box17503_11_gram563_run16Rows.map Grid.ofRows
private theorem box17503_11_gram563_run16_eq : (box17503_11_gram563_run8.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285)) = box17503_11_gram563_run16 := by decide +kernel

private def box17503_11_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram563_run16.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a0))).map Grid.toRows)
private def box17503_11_gram563_run24 : Option (Grid 11) := box17503_11_gram563_run24Rows.map Grid.ofRows
private theorem box17503_11_gram563_run24_eq : (box17503_11_gram563_run16.bind (run row17503Orientation.signs 8 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a0)) = box17503_11_gram563_run24 := by decide +kernel

private def box17503_11_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram563_run24.bind (run row17503Orientation.signs 5 0x53a87296a32121a0a285))).map Grid.toRows)
private def box17503_11_gram563_run32 : Option (Grid 11) := box17503_11_gram563_run32Rows.map Grid.ofRows
private theorem box17503_11_gram563_run32_eq : (box17503_11_gram563_run24.bind (run row17503Orientation.signs 5 0x53a87296a32121a0a285)) = box17503_11_gram563_run32 := by decide +kernel

private theorem box17503_11_gram563_run : box17503_11_gram561_right.bind (run row17503Orientation.signs 37 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031215051a850a89384918484a1a0818031) = box17503_11_gram563_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031215051a850a89384918484a1a0818031 box17503_11_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031 box17503_11_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285 box17503_11_gram563_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a0 box17503_11_gram563_run24_eq (box17503_11_gram563_run32_eq))))

private def box17503_11_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram563_run32 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram563_left : Option (Grid 11) := box17503_11_gram563_leftRows.map Grid.ofRows
private theorem box17503_11_gram563_left_eq : splitChild? row17503Orientation.signs box17503_11_gram563_run32 0 0 1 10 (93327434065063) false = box17503_11_gram563_left := by decide +kernel

private def box17503_11_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram563_run32 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram563_right : Option (Grid 11) := box17503_11_gram563_rightRows.map Grid.ofRows
private theorem box17503_11_gram563_right_eq : splitChild? row17503Orientation.signs box17503_11_gram563_run32 0 0 1 10 (93327434065063) true = box17503_11_gram563_right := by decide +kernel

private def box17503_11_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram563_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a175a184a154a140a1a0817251a94121a0))).map Grid.toRows)
private def box17503_11_gram564_run0 : Option (Grid 11) := box17503_11_gram564_run0Rows.map Grid.ofRows
private theorem box17503_11_gram564_run0_eq : (box17503_11_gram563_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a175a184a154a140a1a0817251a94121a0)) = box17503_11_gram564_run0 := by decide +kernel

private def box17503_11_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram564_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a1))).map Grid.toRows)
private def box17503_11_gram564_run8 : Option (Grid 11) := box17503_11_gram564_run8Rows.map Grid.ofRows
private theorem box17503_11_gram564_run8_eq : (box17503_11_gram564_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a1)) = box17503_11_gram564_run8 := by decide +kernel

private def box17503_11_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram564_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a92121a021a9))).map Grid.toRows)
private def box17503_11_gram564_run16 : Option (Grid 11) := box17503_11_gram564_run16Rows.map Grid.ofRows
private theorem box17503_11_gram564_run16_eq : (box17503_11_gram564_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a92121a021a9)) = box17503_11_gram564_run16 := by decide +kernel

private theorem box17503_11_gram564_run : box17503_11_gram563_left.bind (run row17503Orientation.signs 24 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a175a184a154a140a1a0817251a94121a0) = box17503_11_gram564_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a175a184a154a140a1a0817251a94121a0 box17503_11_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a1 box17503_11_gram564_run8_eq (box17503_11_gram564_run16_eq))

def box17503_11_gram564 : Tree 11 := .close 24 0x905295a192a1a251a941a92121a021a951a850a89276978591849084954387a175a184a154a140a1a0817251a94121a0
private theorem box17503_11_gram564_checked : box17503_11_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram563_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram564_run (by decide +kernel)

private def box17503_11_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram563_right.bind (run row17503Orientation.signs 7 0x927697a192a17251918484a1a941))).map Grid.toRows)
private def box17503_11_gram565_run0 : Option (Grid 11) := box17503_11_gram565_run0Rows.map Grid.ofRows
private theorem box17503_11_gram565_run0_eq : (box17503_11_gram563_right.bind (run row17503Orientation.signs 7 0x927697a192a17251918484a1a941)) = box17503_11_gram565_run0 := by decide +kernel

private theorem box17503_11_gram565_run : box17503_11_gram563_right.bind (run row17503Orientation.signs 7 0x927697a192a17251918484a1a941) = box17503_11_gram565_run0 :=
  box17503_11_gram565_run0_eq

def box17503_11_gram565 : Tree 11 := .close 7 0x927697a192a17251918484a1a941
private theorem box17503_11_gram565_checked : box17503_11_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram563_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram565_run (by decide +kernel)

def box17503_11_gram563 : Tree 11 := .split 37 0x53a87296a32121a0a2859285954382a0321053a8a285a32182a021a0a28582a0a28582a0a28582a0a285918382a0938475a154a14381a2519031215051a850a89384918484a1a0818031 1 10 (93327434065063) box17503_11_gram564 box17503_11_gram565
private theorem box17503_11_gram563_checked : box17503_11_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram561_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram563_run box17503_11_gram563_left_eq box17503_11_gram563_right_eq box17503_11_gram564_checked box17503_11_gram565_checked

def box17503_11_gram561 : Tree 11 := .split 13 0xa0879183708387a1745187a5938475a154a1438151a8918484a1 1 8 (187267179800668) box17503_11_gram562 box17503_11_gram563
private theorem box17503_11_gram561_checked : box17503_11_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram560_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram561_run box17503_11_gram561_left_eq box17503_11_gram561_right_eq box17503_11_gram562_checked box17503_11_gram563_checked

private def box17503_11_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram560_right.bind (run row17503Orientation.signs 8 0x918375a8a087708387a187a575a1938151a89184918384a1))).map Grid.toRows)
private def box17503_11_gram566_run0 : Option (Grid 11) := box17503_11_gram566_run0Rows.map Grid.ofRows
private theorem box17503_11_gram566_run0_eq : (box17503_11_gram560_right.bind (run row17503Orientation.signs 8 0x918375a8a087708387a187a575a1938151a89184918384a1)) = box17503_11_gram566_run0 := by decide +kernel

private def box17503_11_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram566_run0.bind (run row17503Orientation.signs 4 0x918375a8a0877083))).map Grid.toRows)
private def box17503_11_gram566_run8 : Option (Grid 11) := box17503_11_gram566_run8Rows.map Grid.ofRows
private theorem box17503_11_gram566_run8_eq : (box17503_11_gram566_run0.bind (run row17503Orientation.signs 4 0x918375a8a0877083)) = box17503_11_gram566_run8 := by decide +kernel

private theorem box17503_11_gram566_run : box17503_11_gram560_right.bind (run row17503Orientation.signs 12 0x918375a8a087708387a187a575a1938151a89184918384a1) = box17503_11_gram566_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x918375a8a087708387a187a575a1938151a89184918384a1 box17503_11_gram566_run0_eq (box17503_11_gram566_run8_eq)

private def box17503_11_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram566_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram566_left : Option (Grid 11) := box17503_11_gram566_leftRows.map Grid.ofRows
private theorem box17503_11_gram566_left_eq : splitChild? row17503Orientation.signs box17503_11_gram566_run8 0 0 1 8 (187267179800668) false = box17503_11_gram566_left := by decide +kernel

private def box17503_11_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram566_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram566_right : Option (Grid 11) := box17503_11_gram566_rightRows.map Grid.ofRows
private theorem box17503_11_gram566_right_eq : splitChild? row17503Orientation.signs box17503_11_gram566_run8 0 0 1 8 (187267179800668) true = box17503_11_gram566_right := by decide +kernel

private def box17503_11_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram566_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram567_run0 : Option (Grid 11) := box17503_11_gram567_run0Rows.map Grid.ofRows
private theorem box17503_11_gram567_run0_eq : (box17503_11_gram566_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031)) = box17503_11_gram567_run0 := by decide +kernel

private def box17503_11_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram567_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a087))).map Grid.toRows)
private def box17503_11_gram567_run8 : Option (Grid 11) := box17503_11_gram567_run8Rows.map Grid.ofRows
private theorem box17503_11_gram567_run8_eq : (box17503_11_gram567_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a087)) = box17503_11_gram567_run8 := by decide +kernel

private def box17503_11_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram567_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a2517251))).map Grid.toRows)
private def box17503_11_gram567_run16 : Option (Grid 11) := box17503_11_gram567_run16Rows.map Grid.ofRows
private theorem box17503_11_gram567_run16_eq : (box17503_11_gram567_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a2517251)) = box17503_11_gram567_run16 := by decide +kernel

private def box17503_11_gram567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram567_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a1))).map Grid.toRows)
private def box17503_11_gram567_run24 : Option (Grid 11) := box17503_11_gram567_run24Rows.map Grid.ofRows
private theorem box17503_11_gram567_run24_eq : (box17503_11_gram567_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0927690849183954397a1)) = box17503_11_gram567_run24 := by decide +kernel

private def box17503_11_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram567_run24.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_11_gram567_run32 : Option (Grid 11) := box17503_11_gram567_run32Rows.map Grid.ofRows
private theorem box17503_11_gram567_run32_eq : (box17503_11_gram567_run24.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_11_gram567_run32 := by decide +kernel

private theorem box17503_11_gram567_run : box17503_11_gram566_left.bind (run row17503Orientation.signs 34 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031) = box17503_11_gram567_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031 box17503_11_gram567_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a087 box17503_11_gram567_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a2517251 box17503_11_gram567_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a1a92121a0927690849183954397a1 box17503_11_gram567_run24_eq (box17503_11_gram567_run32_eq))))

def box17503_11_gram567 : Tree 11 := .close 34 0x905295a192a1a92121a0927690849183954397a154a1a9819781938143814081a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_11_gram567_checked : box17503_11_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram566_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram567_run (by decide +kernel)

private def box17503_11_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram566_right.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184918384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram568_run0 : Option (Grid 11) := box17503_11_gram568_run0Rows.map Grid.ofRows
private theorem box17503_11_gram568_run0_eq : (box17503_11_gram566_right.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184918384a140a1a38193814381a0818031)) = box17503_11_gram568_run0 := by decide +kernel

private def box17503_11_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram568_run0.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184))).map Grid.toRows)
private def box17503_11_gram568_run8 : Option (Grid 11) := box17503_11_gram568_run8Rows.map Grid.ofRows
private theorem box17503_11_gram568_run8_eq : (box17503_11_gram568_run0.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184)) = box17503_11_gram568_run8 := by decide +kernel

private def box17503_11_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram568_run8.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381))).map Grid.toRows)
private def box17503_11_gram568_run16 : Option (Grid 11) := box17503_11_gram568_run16Rows.map Grid.ofRows
private theorem box17503_11_gram568_run16_eq : (box17503_11_gram568_run8.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381)) = box17503_11_gram568_run16 := by decide +kernel

private def box17503_11_gram568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram568_run16.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183))).map Grid.toRows)
private def box17503_11_gram568_run24 : Option (Grid 11) := box17503_11_gram568_run24Rows.map Grid.ofRows
private theorem box17503_11_gram568_run24_eq : (box17503_11_gram568_run16.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183)) = box17503_11_gram568_run24 := by decide +kernel

private def box17503_11_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram568_run24.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a28591839543))).map Grid.toRows)
private def box17503_11_gram568_run32 : Option (Grid 11) := box17503_11_gram568_run32Rows.map Grid.ofRows
private theorem box17503_11_gram568_run32_eq : (box17503_11_gram568_run24.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a28591839543)) = box17503_11_gram568_run32 := by decide +kernel

private def box17503_11_gram568_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram568_run32.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1))).map Grid.toRows)
private def box17503_11_gram568_run40 : Option (Grid 11) := box17503_11_gram568_run40Rows.map Grid.ofRows
private theorem box17503_11_gram568_run40_eq : (box17503_11_gram568_run32.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1)) = box17503_11_gram568_run40 := by decide +kernel

private def box17503_11_gram568_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram568_run40.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a9))).map Grid.toRows)
private def box17503_11_gram568_run48 : Option (Grid 11) := box17503_11_gram568_run48Rows.map Grid.ofRows
private theorem box17503_11_gram568_run48_eq : (box17503_11_gram568_run40.bind (run row17503Orientation.signs 8 0x943292a142a1938191a0a94032402140a9204310421021a9)) = box17503_11_gram568_run48 := by decide +kernel

private def box17503_11_gram568_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram568_run48.bind (run row17503Orientation.signs 4 0x943292a142a19381))).map Grid.toRows)
private def box17503_11_gram568_run56 : Option (Grid 11) := box17503_11_gram568_run56Rows.map Grid.ofRows
private theorem box17503_11_gram568_run56_eq : (box17503_11_gram568_run48.bind (run row17503Orientation.signs 4 0x943292a142a19381)) = box17503_11_gram568_run56 := by decide +kernel

private theorem box17503_11_gram568_run : box17503_11_gram566_right.bind (run row17503Orientation.signs 60 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184918384a140a1a38193814381a0818031) = box17503_11_gram568_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184918384a140a1a38193814381a0818031 box17503_11_gram568_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184 box17503_11_gram568_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381 box17503_11_gram568_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183 box17503_11_gram568_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a28591839543 box17503_11_gram568_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1 box17503_11_gram568_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x943292a142a1938191a0a94032402140a9204310421021a9 box17503_11_gram568_run48_eq (box17503_11_gram568_run56_eq)))))))

def box17503_11_gram568 : Tree 11 := .close 60 0x943292a142a1938191a0a94032402140a9204310421021a940989276a2857285905297a192a142a1a94182a042a021a09276a2859183954397a193817251a94182a021a0a2859183938182a09084918375a154a193814381a2519031215053a851a850a893849184918384a140a1a38193814381a0818031
private theorem box17503_11_gram568_checked : box17503_11_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram566_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram568_run (by decide +kernel)

def box17503_11_gram566 : Tree 11 := .split 12 0x918375a8a087708387a187a575a1938151a89184918384a1 1 8 (187267179800668) box17503_11_gram567 box17503_11_gram568
private theorem box17503_11_gram566_checked : box17503_11_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram560_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram566_run box17503_11_gram566_left_eq box17503_11_gram566_right_eq box17503_11_gram567_checked box17503_11_gram568_checked

def box17503_11_gram560 : Tree 11 := .split 1 0x51a4 8 10 (-62136645636466) box17503_11_gram561 box17503_11_gram566
private theorem box17503_11_gram560_checked : box17503_11_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram552_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram560_run box17503_11_gram560_left_eq box17503_11_gram560_right_eq box17503_11_gram561_checked box17503_11_gram566_checked

def box17503_11_gram552 : Tree 11 := .split 2 0x84318031 1 10 (87089276379343) box17503_11_gram553 box17503_11_gram560
private theorem box17503_11_gram552_checked : box17503_11_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram548_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram552_run box17503_11_gram552_left_eq box17503_11_gram552_right_eq box17503_11_gram553_checked box17503_11_gram560_checked

def box17503_11_gram548 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram549 box17503_11_gram552
theorem box17503_11_gram548_checked : box17503_11_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram514_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram548_run box17503_11_gram548_left_eq box17503_11_gram548_right_eq box17503_11_gram549_checked box17503_11_gram552_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
