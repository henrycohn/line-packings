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
private theorem box17503_10_gram307_run : box17503_10_gram306_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram306_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram306_left

private def box17503_10_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram306_left 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram307_left : Option (Grid 11) := box17503_10_gram307_leftRows.map Grid.ofRows
private theorem box17503_10_gram307_left_eq : splitChild? row17503Orientation.signs box17503_10_gram306_left 0 0 8 10 (-123794306852361) false = box17503_10_gram307_left := by decide +kernel

private def box17503_10_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram306_left 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram307_right : Option (Grid 11) := box17503_10_gram307_rightRows.map Grid.ofRows
private theorem box17503_10_gram307_right_eq : splitChild? row17503Orientation.signs box17503_10_gram306_left 0 0 8 10 (-123794306852361) true = box17503_10_gram307_right := by decide +kernel

private def box17503_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram307_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram308_run0 : Option (Grid 11) := box17503_10_gram308_run0Rows.map Grid.ofRows
private theorem box17503_10_gram308_run0_eq : (box17503_10_gram307_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram308_run0 := by decide +kernel

private theorem box17503_10_gram308_run : box17503_10_gram307_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_10_gram308_run0 :=
  box17503_10_gram308_run0_eq

private def box17503_10_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram308_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram308_left : Option (Grid 11) := box17503_10_gram308_leftRows.map Grid.ofRows
private theorem box17503_10_gram308_left_eq : splitChild? row17503Orientation.signs box17503_10_gram308_run0 0 0 1 8 (174642295447019) false = box17503_10_gram308_left := by decide +kernel

private def box17503_10_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram308_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram308_right : Option (Grid 11) := box17503_10_gram308_rightRows.map Grid.ofRows
private theorem box17503_10_gram308_right_eq : splitChild? row17503Orientation.signs box17503_10_gram308_run0 0 0 1 8 (174642295447019) true = box17503_10_gram308_right := by decide +kernel

private def box17503_10_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram308_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_10_gram309_run0 : Option (Grid 11) := box17503_10_gram309_run0Rows.map Grid.ofRows
private theorem box17503_10_gram309_run0_eq : (box17503_10_gram308_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_10_gram309_run0 := by decide +kernel

private theorem box17503_10_gram309_run : box17503_10_gram308_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_10_gram309_run0 :=
  box17503_10_gram309_run0_eq

private def box17503_10_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram309_run0 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram309_left : Option (Grid 11) := box17503_10_gram309_leftRows.map Grid.ofRows
private theorem box17503_10_gram309_left_eq : splitChild? row17503Orientation.signs box17503_10_gram309_run0 0 0 1 10 (61167687849076) false = box17503_10_gram309_left := by decide +kernel

private def box17503_10_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram309_run0 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram309_right : Option (Grid 11) := box17503_10_gram309_rightRows.map Grid.ofRows
private theorem box17503_10_gram309_right_eq : splitChild? row17503Orientation.signs box17503_10_gram309_run0 0 0 1 10 (61167687849076) true = box17503_10_gram309_right := by decide +kernel

private def box17503_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram309_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram310_run0 : Option (Grid 11) := box17503_10_gram310_run0Rows.map Grid.ofRows
private theorem box17503_10_gram310_run0_eq : (box17503_10_gram309_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram310_run0 := by decide +kernel

private theorem box17503_10_gram310_run : box17503_10_gram309_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram310_run0 :=
  box17503_10_gram310_run0_eq

private def box17503_10_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram310_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram310_left : Option (Grid 11) := box17503_10_gram310_leftRows.map Grid.ofRows
private theorem box17503_10_gram310_left_eq : splitChild? row17503Orientation.signs box17503_10_gram310_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram310_left := by decide +kernel

private def box17503_10_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram310_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram310_right : Option (Grid 11) := box17503_10_gram310_rightRows.map Grid.ofRows
private theorem box17503_10_gram310_right_eq : splitChild? row17503Orientation.signs box17503_10_gram310_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram310_right := by decide +kernel

private def box17503_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram310_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a075a154a1a25151a8512050a8a981a081))).map Grid.toRows)
private def box17503_10_gram311_run0 : Option (Grid 11) := box17503_10_gram311_run0Rows.map Grid.ofRows
private theorem box17503_10_gram311_run0_eq : (box17503_10_gram310_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a075a154a1a25151a8512050a8a981a081)) = box17503_10_gram311_run0 := by decide +kernel

private def box17503_10_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram311_run0.bind (run row17503Orientation.signs 8 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a0))).map Grid.toRows)
private def box17503_10_gram311_run8 : Option (Grid 11) := box17503_10_gram311_run8Rows.map Grid.ofRows
private theorem box17503_10_gram311_run8_eq : (box17503_10_gram311_run0.bind (run row17503Orientation.signs 8 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a0)) = box17503_10_gram311_run8 := by decide +kernel

private def box17503_10_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram311_run8.bind (run row17503Orientation.signs 8 0x927697a192a17251a94191a221a09276a285))).map Grid.toRows)
private def box17503_10_gram311_run16 : Option (Grid 11) := box17503_10_gram311_run16Rows.map Grid.ofRows
private theorem box17503_10_gram311_run16_eq : (box17503_10_gram311_run8.bind (run row17503Orientation.signs 8 0x927697a192a17251a94191a221a09276a285)) = box17503_10_gram311_run16 := by decide +kernel

private def box17503_10_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram311_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_10_gram311_run24 : Option (Grid 11) := box17503_10_gram311_run24Rows.map Grid.ofRows
private theorem box17503_10_gram311_run24_eq : (box17503_10_gram311_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_10_gram311_run24 := by decide +kernel

private theorem box17503_10_gram311_run : box17503_10_gram310_left.bind (run row17503Orientation.signs 25 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a075a154a1a25151a8512050a8a981a081) = box17503_10_gram311_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a075a154a1a25151a8512050a8a981a081 box17503_10_gram311_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a0 box17503_10_gram311_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a17251a94191a221a09276a285 box17503_10_gram311_run16_eq (box17503_10_gram311_run24_eq)))

def box17503_10_gram311 : Tree 11 := .close 25 0x927697a192a17251a94191a221a09276a285725182a021a0a28597a474a1745182a075a154a1a25151a8512050a8a981a081
private theorem box17503_10_gram311_checked : box17503_10_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram310_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram311_run (by decide +kernel)

private def box17503_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram310_right.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1438153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram312_run0 : Option (Grid 11) := box17503_10_gram312_run0Rows.map Grid.ofRows
private theorem box17503_10_gram312_run0_eq : (box17503_10_gram310_right.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1438153a8a984918487a384a1a381a081)) = box17503_10_gram312_run0 := by decide +kernel

private def box17503_10_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram312_run0.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1))).map Grid.toRows)
private def box17503_10_gram312_run8 : Option (Grid 11) := box17503_10_gram312_run8Rows.map Grid.ofRows
private theorem box17503_10_gram312_run8_eq : (box17503_10_gram312_run0.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1)) = box17503_10_gram312_run8 := by decide +kernel

private def box17503_10_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram312_run8.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a5))).map Grid.toRows)
private def box17503_10_gram312_run16 : Option (Grid 11) := box17503_10_gram312_run16Rows.map Grid.ofRows
private theorem box17503_10_gram312_run16_eq : (box17503_10_gram312_run8.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a5)) = box17503_10_gram312_run16 := by decide +kernel

private def box17503_10_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram312_run16.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a0))).map Grid.toRows)
private def box17503_10_gram312_run24 : Option (Grid 11) := box17503_10_gram312_run24Rows.map Grid.ofRows
private theorem box17503_10_gram312_run24_eq : (box17503_10_gram312_run16.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a94242a17251425182a0)) = box17503_10_gram312_run24 := by decide +kernel

private def box17503_10_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram312_run24.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_10_gram312_run32 : Option (Grid 11) := box17503_10_gram312_run32Rows.map Grid.ofRows
private theorem box17503_10_gram312_run32_eq : (box17503_10_gram312_run24.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_10_gram312_run32 := by decide +kernel

private theorem box17503_10_gram312_run : box17503_10_gram310_right.bind (run row17503Orientation.signs 34 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1438153a8a984918487a384a1a381a081) = box17503_10_gram312_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1438153a8a984918487a384a1a381a081 box17503_10_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1 box17503_10_gram312_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a5 box17503_10_gram312_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a99276a2853294a94242a17251425182a0 box17503_10_gram312_run24_eq (box17503_10_gram312_run32_eq))))

def box17503_10_gram312 : Tree 11 := .close 34 0x321021a99276a2853294a94242a17251425182a021a042989276a285725182a021a082a575a154a19781a25151a89384518387a1438153a8a984918487a384a1a381a081
private theorem box17503_10_gram312_checked : box17503_10_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram310_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram312_run (by decide +kernel)

def box17503_10_gram310 : Tree 11 := .split 1 0xa041 8 10 (-136319630653018) box17503_10_gram311 box17503_10_gram312
private theorem box17503_10_gram310_checked : box17503_10_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram309_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram310_run box17503_10_gram310_left_eq box17503_10_gram310_right_eq box17503_10_gram311_checked box17503_10_gram312_checked

private def box17503_10_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram309_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram313_run0 : Option (Grid 11) := box17503_10_gram313_run0Rows.map Grid.ofRows
private theorem box17503_10_gram313_run0_eq : (box17503_10_gram309_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram313_run0 := by decide +kernel

private theorem box17503_10_gram313_run : box17503_10_gram309_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram313_run0 :=
  box17503_10_gram313_run0_eq

private def box17503_10_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram313_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram313_left : Option (Grid 11) := box17503_10_gram313_leftRows.map Grid.ofRows
private theorem box17503_10_gram313_left_eq : splitChild? row17503Orientation.signs box17503_10_gram313_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram313_left := by decide +kernel

private def box17503_10_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram313_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram313_right : Option (Grid 11) := box17503_10_gram313_rightRows.map Grid.ofRows
private theorem box17503_10_gram313_right_eq : splitChild? row17503Orientation.signs box17503_10_gram313_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram313_right := by decide +kernel

private def box17503_10_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram313_left.bind (run row17503Orientation.signs 7 0x75a1512075a851a850a8a285a081))).map Grid.toRows)
private def box17503_10_gram314_run0 : Option (Grid 11) := box17503_10_gram314_run0Rows.map Grid.ofRows
private theorem box17503_10_gram314_run0_eq : (box17503_10_gram313_left.bind (run row17503Orientation.signs 7 0x75a1512075a851a850a8a285a081)) = box17503_10_gram314_run0 := by decide +kernel

private theorem box17503_10_gram314_run : box17503_10_gram313_left.bind (run row17503Orientation.signs 7 0x75a1512075a851a850a8a285a081) = box17503_10_gram314_run0 :=
  box17503_10_gram314_run0_eq

private def box17503_10_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram314_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram314_left : Option (Grid 11) := box17503_10_gram314_leftRows.map Grid.ofRows
private theorem box17503_10_gram314_left_eq : splitChild? row17503Orientation.signs box17503_10_gram314_run0 0 0 1 8 (162490318342379) false = box17503_10_gram314_left := by decide +kernel

private def box17503_10_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram314_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram314_right : Option (Grid 11) := box17503_10_gram314_rightRows.map Grid.ofRows
private theorem box17503_10_gram314_right_eq : splitChild? row17503Orientation.signs box17503_10_gram314_run0 0 0 1 8 (162490318342379) true = box17503_10_gram314_right := by decide +kernel

private def box17503_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram314_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a85187918487a3908387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram315_run0 : Option (Grid 11) := box17503_10_gram315_run0Rows.map Grid.ofRows
private theorem box17503_10_gram315_run0_eq : (box17503_10_gram314_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a85187918487a3908387a184a1a3819381a0818031)) = box17503_10_gram315_run0 := by decide +kernel

private def box17503_10_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram315_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a851879184))).map Grid.toRows)
private def box17503_10_gram315_run8 : Option (Grid 11) := box17503_10_gram315_run8Rows.map Grid.ofRows
private theorem box17503_10_gram315_run8_eq : (box17503_10_gram315_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a851879184)) = box17503_10_gram315_run8 := by decide +kernel

private def box17503_10_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram315_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a985a285954397a154a172a193814381))).map Grid.toRows)
private def box17503_10_gram315_run16 : Option (Grid 11) := box17503_10_gram315_run16Rows.map Grid.ofRows
private theorem box17503_10_gram315_run16_eq : (box17503_10_gram315_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a985a285954397a154a172a193814381)) = box17503_10_gram315_run16 := by decide +kernel

private def box17503_10_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram315_run16.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_10_gram315_run24 : Option (Grid 11) := box17503_10_gram315_run24Rows.map Grid.ofRows
private theorem box17503_10_gram315_run24_eq : (box17503_10_gram315_run16.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_10_gram315_run24 := by decide +kernel

private theorem box17503_10_gram315_run : box17503_10_gram314_left.bind (run row17503Orientation.signs 27 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a85187918487a3908387a184a1a3819381a0818031) = box17503_10_gram315_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a85187918487a3908387a184a1a3819381a0818031 box17503_10_gram315_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a851879184 box17503_10_gram315_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a985a285954397a154a172a193814381 box17503_10_gram315_run16_eq (box17503_10_gram315_run24_eq)))

def box17503_10_gram315 : Tree 11 := .close 27 0xa21021a99276a985a285954397a154a172a193814381a25182a021a0a98053a851a85187918487a3908387a184a1a3819381a0818031
private theorem box17503_10_gram315_checked : box17503_10_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram314_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram315_run (by decide +kernel)

private def box17503_10_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram314_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram316_run0 : Option (Grid 11) := box17503_10_gram316_run0Rows.map Grid.ofRows
private theorem box17503_10_gram316_run0_eq : (box17503_10_gram314_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031)) = box17503_10_gram316_run0 := by decide +kernel

private def box17503_10_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram316_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285))).map Grid.toRows)
private def box17503_10_gram316_run8 : Option (Grid 11) := box17503_10_gram316_run8Rows.map Grid.ofRows
private theorem box17503_10_gram316_run8_eq : (box17503_10_gram316_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285)) = box17503_10_gram316_run8 := by decide +kernel

private theorem box17503_10_gram316_run : box17503_10_gram314_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031) = box17503_10_gram316_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031 box17503_10_gram316_run0_eq (box17503_10_gram316_run8_eq)

def box17503_10_gram316 : Tree 11 := .close 16 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031
private theorem box17503_10_gram316_checked : box17503_10_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram314_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram316_run (by decide +kernel)

def box17503_10_gram314 : Tree 11 := .split 7 0x75a1512075a851a850a8a285a081 1 8 (162490318342379) box17503_10_gram315 box17503_10_gram316
private theorem box17503_10_gram314_checked : box17503_10_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram313_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram314_run box17503_10_gram314_left_eq box17503_10_gram314_right_eq box17503_10_gram315_checked box17503_10_gram316_checked

private def box17503_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram313_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1a25151a8518353a8a98484a1a381a081))).map Grid.toRows)
private def box17503_10_gram317_run0 : Option (Grid 11) := box17503_10_gram317_run0Rows.map Grid.ofRows
private theorem box17503_10_gram317_run0_eq : (box17503_10_gram313_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1a25151a8518353a8a98484a1a381a081)) = box17503_10_gram317_run0 := by decide +kernel

private def box17503_10_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram317_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1))).map Grid.toRows)
private def box17503_10_gram317_run8 : Option (Grid 11) := box17503_10_gram317_run8Rows.map Grid.ofRows
private theorem box17503_10_gram317_run8_eq : (box17503_10_gram317_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1)) = box17503_10_gram317_run8 := by decide +kernel

private def box17503_10_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram317_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a285))).map Grid.toRows)
private def box17503_10_gram317_run16 : Option (Grid 11) := box17503_10_gram317_run16Rows.map Grid.ofRows
private theorem box17503_10_gram317_run16_eq : (box17503_10_gram317_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a285)) = box17503_10_gram317_run16 := by decide +kernel

private def box17503_10_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram317_run16.bind (run row17503Orientation.signs 6 0x9276976297a192a172a1a941))).map Grid.toRows)
private def box17503_10_gram317_run24 : Option (Grid 11) := box17503_10_gram317_run24Rows.map Grid.ofRows
private theorem box17503_10_gram317_run24_eq : (box17503_10_gram317_run16.bind (run row17503Orientation.signs 6 0x9276976297a192a172a1a941)) = box17503_10_gram317_run24 := by decide +kernel

private theorem box17503_10_gram317_run : box17503_10_gram313_right.bind (run row17503Orientation.signs 30 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1a25151a8518353a8a98484a1a381a081) = box17503_10_gram317_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1a25151a8518353a8a98484a1a381a081 box17503_10_gram317_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1 box17503_10_gram317_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a285 box17503_10_gram317_run16_eq (box17503_10_gram317_run24_eq)))

def box17503_10_gram317 : Tree 11 := .close 30 0x9276976297a192a172a1a94191a221a09276a285725182a021a0a28582a0a28597a474a1745182a075a154a1a25151a8518353a8a98484a1a381a081
private theorem box17503_10_gram317_checked : box17503_10_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram313_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram317_run (by decide +kernel)

def box17503_10_gram313 : Tree 11 := .split 1 0xa041 8 10 (-136319630653018) box17503_10_gram314 box17503_10_gram317
private theorem box17503_10_gram313_checked : box17503_10_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram309_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram313_run box17503_10_gram313_left_eq box17503_10_gram313_right_eq box17503_10_gram314_checked box17503_10_gram317_checked

def box17503_10_gram309 : Tree 11 := .split 4 0x4031438184a18031 1 10 (61167687849076) box17503_10_gram310 box17503_10_gram313
private theorem box17503_10_gram309_checked : box17503_10_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram308_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram309_run box17503_10_gram309_left_eq box17503_10_gram309_right_eq box17503_10_gram310_checked box17503_10_gram313_checked

private def box17503_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram308_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031))).map Grid.toRows)
private def box17503_10_gram318_run0 : Option (Grid 11) := box17503_10_gram318_run0Rows.map Grid.ofRows
private theorem box17503_10_gram318_run0_eq : (box17503_10_gram308_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031)) = box17503_10_gram318_run0 := by decide +kernel

private theorem box17503_10_gram318_run : box17503_10_gram308_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031) = box17503_10_gram318_run0 :=
  box17503_10_gram318_run0_eq

private def box17503_10_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram318_run0 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram318_left : Option (Grid 11) := box17503_10_gram318_leftRows.map Grid.ofRows
private theorem box17503_10_gram318_left_eq : splitChild? row17503Orientation.signs box17503_10_gram318_run0 0 0 1 10 (61167687849076) false = box17503_10_gram318_left := by decide +kernel

private def box17503_10_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram318_run0 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram318_right : Option (Grid 11) := box17503_10_gram318_rightRows.map Grid.ofRows
private theorem box17503_10_gram318_right_eq : splitChild? row17503Orientation.signs box17503_10_gram318_run0 0 0 1 10 (61167687849076) true = box17503_10_gram318_right := by decide +kernel

private def box17503_10_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram318_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1))).map Grid.toRows)
private def box17503_10_gram319_run0 : Option (Grid 11) := box17503_10_gram319_run0Rows.map Grid.ofRows
private theorem box17503_10_gram319_run0_eq : (box17503_10_gram318_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1)) = box17503_10_gram319_run0 := by decide +kernel

private theorem box17503_10_gram319_run : box17503_10_gram318_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1) = box17503_10_gram319_run0 :=
  box17503_10_gram319_run0_eq

private def box17503_10_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram319_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram319_left : Option (Grid 11) := box17503_10_gram319_leftRows.map Grid.ofRows
private theorem box17503_10_gram319_left_eq : splitChild? row17503Orientation.signs box17503_10_gram319_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram319_left := by decide +kernel

private def box17503_10_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram319_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram319_right : Option (Grid 11) := box17503_10_gram319_rightRows.map Grid.ofRows
private theorem box17503_10_gram319_right_eq : splitChild? row17503Orientation.signs box17503_10_gram319_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram319_right := by decide +kernel

private def box17503_10_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram319_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081))).map Grid.toRows)
private def box17503_10_gram320_run0 : Option (Grid 11) := box17503_10_gram320_run0Rows.map Grid.ofRows
private theorem box17503_10_gram320_run0_eq : (box17503_10_gram319_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081)) = box17503_10_gram320_run0 := by decide +kernel

private theorem box17503_10_gram320_run : box17503_10_gram319_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081) = box17503_10_gram320_run0 :=
  box17503_10_gram320_run0_eq

private def box17503_10_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram320_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram320_left : Option (Grid 11) := box17503_10_gram320_leftRows.map Grid.ofRows
private theorem box17503_10_gram320_left_eq : splitChild? row17503Orientation.signs box17503_10_gram320_run0 0 0 1 8 (186794272551659) false = box17503_10_gram320_left := by decide +kernel

private def box17503_10_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram320_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram320_right : Option (Grid 11) := box17503_10_gram320_rightRows.map Grid.ofRows
private theorem box17503_10_gram320_right_eq : splitChild? row17503Orientation.signs box17503_10_gram320_run0 0 0 1 8 (186794272551659) true = box17503_10_gram320_right := by decide +kernel

private def box17503_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram320_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram321_run0 : Option (Grid 11) := box17503_10_gram321_run0Rows.map Grid.ofRows
private theorem box17503_10_gram321_run0_eq : (box17503_10_gram320_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031)) = box17503_10_gram321_run0 := by decide +kernel

private def box17503_10_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram321_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0))).map Grid.toRows)
private def box17503_10_gram321_run8 : Option (Grid 11) := box17503_10_gram321_run8Rows.map Grid.ofRows
private theorem box17503_10_gram321_run8_eq : (box17503_10_gram321_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0)) = box17503_10_gram321_run8 := by decide +kernel

private theorem box17503_10_gram321_run : box17503_10_gram320_left.bind (run row17503Orientation.signs 15 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031) = box17503_10_gram321_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031 box17503_10_gram321_run0_eq (box17503_10_gram321_run8_eq)

def box17503_10_gram321 : Tree 11 := .close 15 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031
private theorem box17503_10_gram321_checked : box17503_10_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram320_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram321_run (by decide +kernel)

private def box17503_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram320_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_10_gram322_run0 : Option (Grid 11) := box17503_10_gram322_run0Rows.map Grid.ofRows
private theorem box17503_10_gram322_run0_eq : (box17503_10_gram320_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_10_gram322_run0 := by decide +kernel

private def box17503_10_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram322_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_10_gram322_run8 : Option (Grid 11) := box17503_10_gram322_run8Rows.map Grid.ofRows
private theorem box17503_10_gram322_run8_eq : (box17503_10_gram322_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_10_gram322_run8 := by decide +kernel

private theorem box17503_10_gram322_run : box17503_10_gram320_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_10_gram322_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_10_gram322_run0_eq (box17503_10_gram322_run8_eq)

def box17503_10_gram322 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_10_gram322_checked : box17503_10_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram320_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram322_run (by decide +kernel)

def box17503_10_gram320 : Tree 11 := .split 5 0x512050a8a285a984a081 1 8 (186794272551659) box17503_10_gram321 box17503_10_gram322
private theorem box17503_10_gram320_checked : box17503_10_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram319_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram320_run box17503_10_gram320_left_eq box17503_10_gram320_right_eq box17503_10_gram321_checked box17503_10_gram322_checked

private def box17503_10_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram319_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_10_gram323_run0 : Option (Grid 11) := box17503_10_gram323_run0Rows.map Grid.ofRows
private theorem box17503_10_gram323_run0_eq : (box17503_10_gram319_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_10_gram323_run0 := by decide +kernel

private theorem box17503_10_gram323_run : box17503_10_gram319_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_10_gram323_run0 :=
  box17503_10_gram323_run0_eq

private def box17503_10_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram323_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram323_left : Option (Grid 11) := box17503_10_gram323_leftRows.map Grid.ofRows
private theorem box17503_10_gram323_left_eq : splitChild? row17503Orientation.signs box17503_10_gram323_run0 0 0 1 8 (186794272551659) false = box17503_10_gram323_left := by decide +kernel

private def box17503_10_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram323_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram323_right : Option (Grid 11) := box17503_10_gram323_rightRows.map Grid.ofRows
private theorem box17503_10_gram323_right_eq : splitChild? row17503Orientation.signs box17503_10_gram323_run0 0 0 1 8 (186794272551659) true = box17503_10_gram323_right := by decide +kernel

private def box17503_10_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram323_left.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a0927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram324_run0 : Option (Grid 11) := box17503_10_gram324_run0Rows.map Grid.ofRows
private theorem box17503_10_gram324_run0_eq : (box17503_10_gram323_left.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a0927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031)) = box17503_10_gram324_run0 := by decide +kernel

private def box17503_10_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram324_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a0927697a172a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_10_gram324_run8 : Option (Grid 11) := box17503_10_gram324_run8Rows.map Grid.ofRows
private theorem box17503_10_gram324_run8_eq : (box17503_10_gram324_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a0927697a172a1a25121a0a98051a8)) = box17503_10_gram324_run8 := by decide +kernel

private def box17503_10_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram324_run8.bind (run row17503Orientation.signs 4 0xa092905292a1a251))).map Grid.toRows)
private def box17503_10_gram324_run16 : Option (Grid 11) := box17503_10_gram324_run16Rows.map Grid.ofRows
private theorem box17503_10_gram324_run16_eq : (box17503_10_gram324_run8.bind (run row17503Orientation.signs 4 0xa092905292a1a251)) = box17503_10_gram324_run16 := by decide +kernel

private theorem box17503_10_gram324_run : box17503_10_gram323_left.bind (run row17503Orientation.signs 20 0xa092905292a1a25121a0927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031) = box17503_10_gram324_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa092905292a1a25121a0927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031 box17503_10_gram324_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a1a25121a0927697a172a1a25121a0a98051a8 box17503_10_gram324_run8_eq (box17503_10_gram324_run16_eq))

def box17503_10_gram324 : Tree 11 := .close 20 0xa092905292a1a25121a0927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031
private theorem box17503_10_gram324_checked : box17503_10_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram323_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram324_run (by decide +kernel)

private def box17503_10_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram323_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a0818431))).map Grid.toRows)
private def box17503_10_gram325_run0 : Option (Grid 11) := box17503_10_gram325_run0Rows.map Grid.ofRows
private theorem box17503_10_gram325_run0_eq : (box17503_10_gram323_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a0818431)) = box17503_10_gram325_run0 := by decide +kernel

private def box17503_10_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram325_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a041))).map Grid.toRows)
private def box17503_10_gram325_run8 : Option (Grid 11) := box17503_10_gram325_run8Rows.map Grid.ofRows
private theorem box17503_10_gram325_run8_eq : (box17503_10_gram325_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a041)) = box17503_10_gram325_run8 := by decide +kernel

private def box17503_10_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram325_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_10_gram325_run16 : Option (Grid 11) := box17503_10_gram325_run16Rows.map Grid.ofRows
private theorem box17503_10_gram325_run16_eq : (box17503_10_gram325_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_10_gram325_run16 := by decide +kernel

private theorem box17503_10_gram325_run : box17503_10_gram323_right.bind (run row17503Orientation.signs 20 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a0818431) = box17503_10_gram325_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a0818431 box17503_10_gram325_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a25121a0a98051a8908490a1a041 box17503_10_gram325_run8_eq (box17503_10_gram325_run16_eq))

def box17503_10_gram325 : Tree 11 := .close 20 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a0818431
private theorem box17503_10_gram325_checked : box17503_10_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram323_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram325_run (by decide +kernel)

def box17503_10_gram323 : Tree 11 := .split 2 0x512050a8 1 8 (186794272551659) box17503_10_gram324 box17503_10_gram325
private theorem box17503_10_gram323_checked : box17503_10_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram319_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram323_run box17503_10_gram323_left_eq box17503_10_gram323_right_eq box17503_10_gram324_checked box17503_10_gram325_checked

def box17503_10_gram319 : Tree 11 := .split 7 0xa041403143819041918484a140a1 8 10 (-136319630653018) box17503_10_gram320 box17503_10_gram323
private theorem box17503_10_gram319_checked : box17503_10_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram318_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram319_run box17503_10_gram319_left_eq box17503_10_gram319_right_eq box17503_10_gram320_checked box17503_10_gram323_checked

private def box17503_10_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram318_right.bind (run row17503Orientation.signs 5 0xa04140314381904184a1))).map Grid.toRows)
private def box17503_10_gram326_run0 : Option (Grid 11) := box17503_10_gram326_run0Rows.map Grid.ofRows
private theorem box17503_10_gram326_run0_eq : (box17503_10_gram318_right.bind (run row17503Orientation.signs 5 0xa04140314381904184a1)) = box17503_10_gram326_run0 := by decide +kernel

private theorem box17503_10_gram326_run : box17503_10_gram318_right.bind (run row17503Orientation.signs 5 0xa04140314381904184a1) = box17503_10_gram326_run0 :=
  box17503_10_gram326_run0_eq

private def box17503_10_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram326_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram326_left : Option (Grid 11) := box17503_10_gram326_leftRows.map Grid.ofRows
private theorem box17503_10_gram326_left_eq : splitChild? row17503Orientation.signs box17503_10_gram326_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram326_left := by decide +kernel

private def box17503_10_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram326_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram326_right : Option (Grid 11) := box17503_10_gram326_rightRows.map Grid.ofRows
private theorem box17503_10_gram326_right_eq : splitChild? row17503Orientation.signs box17503_10_gram326_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram326_right := by decide +kernel

private def box17503_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram326_left.bind (run row17503Orientation.signs 4 0xa941a285918484a1))).map Grid.toRows)
private def box17503_10_gram327_run0 : Option (Grid 11) := box17503_10_gram327_run0Rows.map Grid.ofRows
private theorem box17503_10_gram327_run0_eq : (box17503_10_gram326_left.bind (run row17503Orientation.signs 4 0xa941a285918484a1)) = box17503_10_gram327_run0 := by decide +kernel

private theorem box17503_10_gram327_run : box17503_10_gram326_left.bind (run row17503Orientation.signs 4 0xa941a285918484a1) = box17503_10_gram327_run0 :=
  box17503_10_gram327_run0_eq

private def box17503_10_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram327_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram327_left : Option (Grid 11) := box17503_10_gram327_leftRows.map Grid.ofRows
private theorem box17503_10_gram327_left_eq : splitChild? row17503Orientation.signs box17503_10_gram327_run0 0 0 1 8 (186794272551659) false = box17503_10_gram327_left := by decide +kernel

private def box17503_10_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram327_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram327_right : Option (Grid 11) := box17503_10_gram327_rightRows.map Grid.ofRows
private theorem box17503_10_gram327_right_eq : splitChild? row17503Orientation.signs box17503_10_gram327_run0 0 0 1 8 (186794272551659) true = box17503_10_gram327_right := by decide +kernel

private def box17503_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram327_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a851a850a8938484a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram328_run0 : Option (Grid 11) := box17503_10_gram328_run0Rows.map Grid.ofRows
private theorem box17503_10_gram328_run0_eq : (box17503_10_gram327_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a851a850a8938484a1a3814381a0818031)) = box17503_10_gram328_run0 := by decide +kernel

private def box17503_10_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram328_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a8))).map Grid.toRows)
private def box17503_10_gram328_run8 : Option (Grid 11) := box17503_10_gram328_run8Rows.map Grid.ofRows
private theorem box17503_10_gram328_run8_eq : (box17503_10_gram328_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a8)) = box17503_10_gram328_run8 := by decide +kernel

private def box17503_10_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram328_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084))).map Grid.toRows)
private def box17503_10_gram328_run16 : Option (Grid 11) := box17503_10_gram328_run16Rows.map Grid.ofRows
private theorem box17503_10_gram328_run16_eq : (box17503_10_gram328_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084)) = box17503_10_gram328_run16 := by decide +kernel

private def box17503_10_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram328_run16.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a172a1))).map Grid.toRows)
private def box17503_10_gram328_run24 : Option (Grid 11) := box17503_10_gram328_run24Rows.map Grid.ofRows
private theorem box17503_10_gram328_run24_eq : (box17503_10_gram328_run16.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a172a1)) = box17503_10_gram328_run24 := by decide +kernel

private theorem box17503_10_gram328_run : box17503_10_gram327_left.bind (run row17503Orientation.signs 30 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a851a850a8938484a1a3814381a0818031) = box17503_10_gram328_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a851a850a8938484a1a3814381a0818031 box17503_10_gram328_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a8 box17503_10_gram328_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084 box17503_10_gram328_run16_eq (box17503_10_gram328_run24_eq)))

def box17503_10_gram328 : Tree 11 := .close 30 0xa21021a99276a28597a172a1a251823121a0a980321051a851989084954354a190a1a041403121a0512053a851a850a8938484a1a3814381a0818031
private theorem box17503_10_gram328_checked : box17503_10_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram327_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram328_run (by decide +kernel)

private def box17503_10_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram327_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8918484a1a0818431))).map Grid.toRows)
private def box17503_10_gram329_run0 : Option (Grid 11) := box17503_10_gram329_run0Rows.map Grid.ofRows
private theorem box17503_10_gram329_run0_eq : (box17503_10_gram327_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8918484a1a0818431)) = box17503_10_gram329_run0 := by decide +kernel

private def box17503_10_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram329_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0))).map Grid.toRows)
private def box17503_10_gram329_run8 : Option (Grid 11) := box17503_10_gram329_run8Rows.map Grid.ofRows
private theorem box17503_10_gram329_run8_eq : (box17503_10_gram329_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0)) = box17503_10_gram329_run8 := by decide +kernel

private theorem box17503_10_gram329_run : box17503_10_gram327_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a94121a0512091a851a850a8918484a1a0818431) = box17503_10_gram329_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a94121a0512091a851a850a8918484a1a0818431 box17503_10_gram329_run0_eq (box17503_10_gram329_run8_eq)

def box17503_10_gram329 : Tree 11 := .close 15 0x927697a192a172a1a251a94121a0512091a851a850a8918484a1a0818431
private theorem box17503_10_gram329_checked : box17503_10_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram327_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram329_run (by decide +kernel)

def box17503_10_gram327 : Tree 11 := .split 4 0xa941a285918484a1 1 8 (186794272551659) box17503_10_gram328 box17503_10_gram329
private theorem box17503_10_gram327_checked : box17503_10_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram326_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram327_run box17503_10_gram327_left_eq box17503_10_gram327_right_eq box17503_10_gram328_checked box17503_10_gram329_checked

private def box17503_10_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram326_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_10_gram330_run0 : Option (Grid 11) := box17503_10_gram330_run0Rows.map Grid.ofRows
private theorem box17503_10_gram330_run0_eq : (box17503_10_gram326_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_10_gram330_run0 := by decide +kernel

private theorem box17503_10_gram330_run : box17503_10_gram326_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_10_gram330_run0 :=
  box17503_10_gram330_run0_eq

private def box17503_10_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram330_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram330_left : Option (Grid 11) := box17503_10_gram330_leftRows.map Grid.ofRows
private theorem box17503_10_gram330_left_eq : splitChild? row17503Orientation.signs box17503_10_gram330_run0 0 0 1 8 (186794272551659) false = box17503_10_gram330_left := by decide +kernel

private def box17503_10_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram330_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram330_right : Option (Grid 11) := box17503_10_gram330_rightRows.map Grid.ofRows
private theorem box17503_10_gram330_right_eq : splitChild? row17503Orientation.signs box17503_10_gram330_run0 0 0 1 8 (186794272551659) true = box17503_10_gram330_right := by decide +kernel

private def box17503_10_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram330_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0512050a884a190a140a14381a0818031))).map Grid.toRows)
private def box17503_10_gram331_run0 : Option (Grid 11) := box17503_10_gram331_run0Rows.map Grid.ofRows
private theorem box17503_10_gram331_run0_eq : (box17503_10_gram330_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0512050a884a190a140a14381a0818031)) = box17503_10_gram331_run0 := by decide +kernel

private def box17503_10_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram331_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0))).map Grid.toRows)
private def box17503_10_gram331_run8 : Option (Grid 11) := box17503_10_gram331_run8Rows.map Grid.ofRows
private theorem box17503_10_gram331_run8_eq : (box17503_10_gram331_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0)) = box17503_10_gram331_run8 := by decide +kernel

private def box17503_10_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram331_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251725121a0a9809276))).map Grid.toRows)
private def box17503_10_gram331_run16 : Option (Grid 11) := box17503_10_gram331_run16Rows.map Grid.ofRows
private theorem box17503_10_gram331_run16_eq : (box17503_10_gram331_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251725121a0a9809276)) = box17503_10_gram331_run16 := by decide +kernel

private def box17503_10_gram331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram331_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_10_gram331_run24 : Option (Grid 11) := box17503_10_gram331_run24Rows.map Grid.ofRows
private theorem box17503_10_gram331_run24_eq : (box17503_10_gram331_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_10_gram331_run24 := by decide +kernel

private theorem box17503_10_gram331_run : box17503_10_gram330_left.bind (run row17503Orientation.signs 28 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0512050a884a190a140a14381a0818031) = box17503_10_gram331_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0512050a884a190a140a14381a0818031 box17503_10_gram331_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0 box17503_10_gram331_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276976297a192a1a251725121a0a9809276 box17503_10_gram331_run16_eq (box17503_10_gram331_run24_eq)))

def box17503_10_gram331 : Tree 11 := .close 28 0x21a7219772969276976297a192a1a251725121a0a9809276908497a175a172a1a251403151a821a0512050a884a190a140a14381a0818031
private theorem box17503_10_gram331_checked : box17503_10_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram330_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram331_run (by decide +kernel)

private def box17503_10_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram330_right.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031))).map Grid.toRows)
private def box17503_10_gram332_run0 : Option (Grid 11) := box17503_10_gram332_run0Rows.map Grid.ofRows
private theorem box17503_10_gram332_run0_eq : (box17503_10_gram330_right.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031)) = box17503_10_gram332_run0 := by decide +kernel

private def box17503_10_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram332_run0.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a8))).map Grid.toRows)
private def box17503_10_gram332_run8 : Option (Grid 11) := box17503_10_gram332_run8Rows.map Grid.ofRows
private theorem box17503_10_gram332_run8_eq : (box17503_10_gram332_run0.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a8)) = box17503_10_gram332_run8 := by decide +kernel

private def box17503_10_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram332_run8.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251))).map Grid.toRows)
private def box17503_10_gram332_run16 : Option (Grid 11) := box17503_10_gram332_run16Rows.map Grid.ofRows
private theorem box17503_10_gram332_run16_eq : (box17503_10_gram332_run8.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251)) = box17503_10_gram332_run16 := by decide +kernel

private def box17503_10_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram332_run16.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a2518231))).map Grid.toRows)
private def box17503_10_gram332_run24 : Option (Grid 11) := box17503_10_gram332_run24Rows.map Grid.ofRows
private theorem box17503_10_gram332_run24_eq : (box17503_10_gram332_run16.bind (run row17503Orientation.signs 8 0x512021a950a89276a28597a172a1a2518231)) = box17503_10_gram332_run24 := by decide +kernel

private def box17503_10_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram332_run24.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_10_gram332_run32 : Option (Grid 11) := box17503_10_gram332_run32Rows.map Grid.ofRows
private theorem box17503_10_gram332_run32_eq : (box17503_10_gram332_run24.bind (run row17503Orientation.signs 1 0x5120)) = box17503_10_gram332_run32 := by decide +kernel

private theorem box17503_10_gram332_run : box17503_10_gram330_right.bind (run row17503Orientation.signs 33 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031) = box17503_10_gram332_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031 box17503_10_gram332_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a8 box17503_10_gram332_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251 box17503_10_gram332_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a950a89276a28597a172a1a2518231 box17503_10_gram332_run24_eq (box17503_10_gram332_run32_eq))))

def box17503_10_gram332 : Tree 11 := .close 33 0x512021a950a89276a28597a172a1a251823121a0321051a85198954354a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031
private theorem box17503_10_gram332_checked : box17503_10_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram330_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram332_run (by decide +kernel)

def box17503_10_gram330 : Tree 11 := .split 2 0xa94191a8 1 8 (186794272551659) box17503_10_gram331 box17503_10_gram332
private theorem box17503_10_gram330_checked : box17503_10_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram326_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram330_run box17503_10_gram330_left_eq box17503_10_gram330_right_eq box17503_10_gram331_checked box17503_10_gram332_checked

def box17503_10_gram326 : Tree 11 := .split 5 0xa04140314381904184a1 8 10 (-136319630653018) box17503_10_gram327 box17503_10_gram330
private theorem box17503_10_gram326_checked : box17503_10_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram318_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram326_run box17503_10_gram326_left_eq box17503_10_gram326_right_eq box17503_10_gram327_checked box17503_10_gram330_checked

def box17503_10_gram318 : Tree 11 := .split 5 0x40314381a08184318031 1 10 (61167687849076) box17503_10_gram319 box17503_10_gram326
private theorem box17503_10_gram318_checked : box17503_10_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram308_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram318_run box17503_10_gram318_left_eq box17503_10_gram318_right_eq box17503_10_gram319_checked box17503_10_gram326_checked

def box17503_10_gram308 : Tree 11 := .split 1 0xa285 1 8 (174642295447019) box17503_10_gram309 box17503_10_gram318
private theorem box17503_10_gram308_checked : box17503_10_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram307_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram308_run box17503_10_gram308_left_eq box17503_10_gram308_right_eq box17503_10_gram309_checked box17503_10_gram318_checked

private theorem box17503_10_gram333_run : box17503_10_gram307_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram307_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram307_right

private def box17503_10_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram307_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram333_left : Option (Grid 11) := box17503_10_gram333_leftRows.map Grid.ofRows
private theorem box17503_10_gram333_left_eq : splitChild? row17503Orientation.signs box17503_10_gram307_right 0 0 1 8 (174642295447019) false = box17503_10_gram333_left := by decide +kernel

private def box17503_10_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram307_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram333_right : Option (Grid 11) := box17503_10_gram333_rightRows.map Grid.ofRows
private theorem box17503_10_gram333_right_eq : splitChild? row17503Orientation.signs box17503_10_gram307_right 0 0 1 8 (174642295447019) true = box17503_10_gram333_right := by decide +kernel

private def box17503_10_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram333_left.bind (run row17503Orientation.signs 8 0x9381918390415183408153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_10_gram334_run0 : Option (Grid 11) := box17503_10_gram334_run0Rows.map Grid.ofRows
private theorem box17503_10_gram334_run0_eq : (box17503_10_gram333_left.bind (run row17503Orientation.signs 8 0x9381918390415183408153a8a08384a1a3818031)) = box17503_10_gram334_run0 := by decide +kernel

private def box17503_10_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram334_run0.bind (run row17503Orientation.signs 2 0x93819183))).map Grid.toRows)
private def box17503_10_gram334_run8 : Option (Grid 11) := box17503_10_gram334_run8Rows.map Grid.ofRows
private theorem box17503_10_gram334_run8_eq : (box17503_10_gram334_run0.bind (run row17503Orientation.signs 2 0x93819183)) = box17503_10_gram334_run8 := by decide +kernel

private theorem box17503_10_gram334_run : box17503_10_gram333_left.bind (run row17503Orientation.signs 10 0x9381918390415183408153a8a08384a1a3818031) = box17503_10_gram334_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9381918390415183408153a8a08384a1a3818031 box17503_10_gram334_run0_eq (box17503_10_gram334_run8_eq)

private def box17503_10_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram334_run8 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram334_left : Option (Grid 11) := box17503_10_gram334_leftRows.map Grid.ofRows
private theorem box17503_10_gram334_left_eq : splitChild? row17503Orientation.signs box17503_10_gram334_run8 0 0 8 10 (-111268983051704) false = box17503_10_gram334_left := by decide +kernel

private def box17503_10_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram334_run8 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram334_right : Option (Grid 11) := box17503_10_gram334_rightRows.map Grid.ofRows
private theorem box17503_10_gram334_right_eq : splitChild? row17503Orientation.signs box17503_10_gram334_run8 0 0 8 10 (-111268983051704) true = box17503_10_gram334_right := by decide +kernel

private def box17503_10_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram334_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a087708387a187a575a1a25151a8518353a8a081))).map Grid.toRows)
private def box17503_10_gram335_run0 : Option (Grid 11) := box17503_10_gram335_run0Rows.map Grid.ofRows
private theorem box17503_10_gram335_run0_eq : (box17503_10_gram334_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a087708387a187a575a1a25151a8518353a8a081)) = box17503_10_gram335_run0 := by decide +kernel

private def box17503_10_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram335_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a0877083))).map Grid.toRows)
private def box17503_10_gram335_run8 : Option (Grid 11) := box17503_10_gram335_run8Rows.map Grid.ofRows
private theorem box17503_10_gram335_run8_eq : (box17503_10_gram335_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a0877083)) = box17503_10_gram335_run8 := by decide +kernel

private def box17503_10_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram335_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a0))).map Grid.toRows)
private def box17503_10_gram335_run16 : Option (Grid 11) := box17503_10_gram335_run16Rows.map Grid.ofRows
private theorem box17503_10_gram335_run16_eq : (box17503_10_gram335_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a0)) = box17503_10_gram335_run16 := by decide +kernel

private def box17503_10_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram335_run16.bind (run row17503Orientation.signs 7 0x9276976292a172a19781a94121a0))).map Grid.toRows)
private def box17503_10_gram335_run24 : Option (Grid 11) := box17503_10_gram335_run24Rows.map Grid.ofRows
private theorem box17503_10_gram335_run24_eq : (box17503_10_gram335_run16.bind (run row17503Orientation.signs 7 0x9276976292a172a19781a94121a0)) = box17503_10_gram335_run24 := by decide +kernel

private theorem box17503_10_gram335_run : box17503_10_gram334_left.bind (run row17503Orientation.signs 31 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a087708387a187a575a1a25151a8518353a8a081) = box17503_10_gram335_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a087708387a187a575a1a25151a8518353a8a081 box17503_10_gram335_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a0877083 box17503_10_gram335_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a0 box17503_10_gram335_run16_eq (box17503_10_gram335_run24_eq)))

def box17503_10_gram335 : Tree 11 := .close 31 0x9276976292a172a19781a94121a0a28591a282a021a09276a28572a182a021a0a28582a0a28582a0a980a087708387a187a575a1a25151a8518353a8a081
private theorem box17503_10_gram335_checked : box17503_10_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram334_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram335_run (by decide +kernel)

private def box17503_10_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram334_right.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a175a14081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram336_run0 : Option (Grid 11) := box17503_10_gram336_run0Rows.map Grid.ofRows
private theorem box17503_10_gram336_run0_eq : (box17503_10_gram334_right.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a175a14081a25151a887a384a1a381a081)) = box17503_10_gram336_run0 := by decide +kernel

private def box17503_10_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram336_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a1))).map Grid.toRows)
private def box17503_10_gram336_run8 : Option (Grid 11) := box17503_10_gram336_run8Rows.map Grid.ofRows
private theorem box17503_10_gram336_run8_eq : (box17503_10_gram336_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a1)) = box17503_10_gram336_run8 := by decide +kernel

private def box17503_10_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram336_run8.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a19781))).map Grid.toRows)
private def box17503_10_gram336_run16 : Option (Grid 11) := box17503_10_gram336_run16Rows.map Grid.ofRows
private theorem box17503_10_gram336_run16_eq : (box17503_10_gram336_run8.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a19781)) = box17503_10_gram336_run16 := by decide +kernel

private def box17503_10_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram336_run16.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0))).map Grid.toRows)
private def box17503_10_gram336_run24 : Option (Grid 11) := box17503_10_gram336_run24Rows.map Grid.ofRows
private theorem box17503_10_gram336_run24_eq : (box17503_10_gram336_run16.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2976292a1a251725182a021a0)) = box17503_10_gram336_run24 := by decide +kernel

private def box17503_10_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram336_run24.bind (run row17503Orientation.signs 4 0xa941a92121a09276))).map Grid.toRows)
private def box17503_10_gram336_run32 : Option (Grid 11) := box17503_10_gram336_run32Rows.map Grid.ofRows
private theorem box17503_10_gram336_run32_eq : (box17503_10_gram336_run24.bind (run row17503Orientation.signs 4 0xa941a92121a09276)) = box17503_10_gram336_run32 := by decide +kernel

private theorem box17503_10_gram336_run : box17503_10_gram334_right.bind (run row17503Orientation.signs 36 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a175a14081a25151a887a384a1a381a081) = box17503_10_gram336_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a175a14081a25151a887a384a1a381a081 box17503_10_gram336_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a1 box17503_10_gram336_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a19781 box17503_10_gram336_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a92121a09276a28591a2976292a1a251725182a021a0 box17503_10_gram336_run24_eq (box17503_10_gram336_run32_eq))))

def box17503_10_gram336 : Tree 11 := .close 36 0xa941a92121a09276a28591a2976292a1a251725182a021a0a98051879276a2857285904375a197814381904182a05187a0879183708387a175a14081a25151a887a384a1a381a081
private theorem box17503_10_gram336_checked : box17503_10_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram334_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram336_run (by decide +kernel)

def box17503_10_gram334 : Tree 11 := .split 10 0x9381918390415183408153a8a08384a1a3818031 8 10 (-111268983051704) box17503_10_gram335 box17503_10_gram336
private theorem box17503_10_gram334_checked : box17503_10_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram333_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram334_run box17503_10_gram334_left_eq box17503_10_gram334_right_eq box17503_10_gram335_checked box17503_10_gram336_checked

private def box17503_10_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram333_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram337_run0 : Option (Grid 11) := box17503_10_gram337_run0Rows.map Grid.ofRows
private theorem box17503_10_gram337_run0_eq : (box17503_10_gram333_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram337_run0 := by decide +kernel

private theorem box17503_10_gram337_run : box17503_10_gram333_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram337_run0 :=
  box17503_10_gram337_run0_eq

private def box17503_10_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram337_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram337_left : Option (Grid 11) := box17503_10_gram337_leftRows.map Grid.ofRows
private theorem box17503_10_gram337_left_eq : splitChild? row17503Orientation.signs box17503_10_gram337_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram337_left := by decide +kernel

private def box17503_10_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram337_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram337_right : Option (Grid 11) := box17503_10_gram337_rightRows.map Grid.ofRows
private theorem box17503_10_gram337_right_eq : splitChild? row17503Orientation.signs box17503_10_gram337_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram337_right := by decide +kernel

private theorem box17503_10_gram338_run : box17503_10_gram337_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram337_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram337_left

private def box17503_10_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram337_left 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram338_left : Option (Grid 11) := box17503_10_gram338_leftRows.map Grid.ofRows
private theorem box17503_10_gram338_left_eq : splitChild? row17503Orientation.signs box17503_10_gram337_left 0 0 1 10 (61167687849076) false = box17503_10_gram338_left := by decide +kernel

private def box17503_10_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram337_left 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram338_right : Option (Grid 11) := box17503_10_gram338_rightRows.map Grid.ofRows
private theorem box17503_10_gram338_right_eq : splitChild? row17503Orientation.signs box17503_10_gram337_left 0 0 1 10 (61167687849076) true = box17503_10_gram338_right := by decide +kernel

private def box17503_10_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram338_left.bind (run row17503Orientation.signs 6 0xa0414031438153a884a1a381))).map Grid.toRows)
private def box17503_10_gram339_run0 : Option (Grid 11) := box17503_10_gram339_run0Rows.map Grid.ofRows
private theorem box17503_10_gram339_run0_eq : (box17503_10_gram338_left.bind (run row17503Orientation.signs 6 0xa0414031438153a884a1a381)) = box17503_10_gram339_run0 := by decide +kernel

private theorem box17503_10_gram339_run : box17503_10_gram338_left.bind (run row17503Orientation.signs 6 0xa0414031438153a884a1a381) = box17503_10_gram339_run0 :=
  box17503_10_gram339_run0_eq

private def box17503_10_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram339_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram339_left : Option (Grid 11) := box17503_10_gram339_leftRows.map Grid.ofRows
private theorem box17503_10_gram339_left_eq : splitChild? row17503Orientation.signs box17503_10_gram339_run0 0 0 1 8 (186794272551659) false = box17503_10_gram339_left := by decide +kernel

private def box17503_10_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram339_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram339_right : Option (Grid 11) := box17503_10_gram339_rightRows.map Grid.ofRows
private theorem box17503_10_gram339_right_eq : splitChild? row17503Orientation.signs box17503_10_gram339_run0 0 0 1 8 (186794272551659) true = box17503_10_gram339_right := by decide +kernel

private def box17503_10_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram339_left.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381a251a94151a89184518384a1a0818031))).map Grid.toRows)
private def box17503_10_gram340_run0 : Option (Grid 11) := box17503_10_gram340_run0Rows.map Grid.ofRows
private theorem box17503_10_gram340_run0_eq : (box17503_10_gram339_left.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381a251a94151a89184518384a1a0818031)) = box17503_10_gram340_run0 := by decide +kernel

private def box17503_10_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram340_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381))).map Grid.toRows)
private def box17503_10_gram340_run8 : Option (Grid 11) := box17503_10_gram340_run8Rows.map Grid.ofRows
private theorem box17503_10_gram340_run8_eq : (box17503_10_gram340_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381)) = box17503_10_gram340_run8 := by decide +kernel

private def box17503_10_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram340_run8.bind (run row17503Orientation.signs 6 0x934242a1a25142a021a03210))).map Grid.toRows)
private def box17503_10_gram340_run16 : Option (Grid 11) := box17503_10_gram340_run16Rows.map Grid.ofRows
private theorem box17503_10_gram340_run16_eq : (box17503_10_gram340_run8.bind (run row17503Orientation.signs 6 0x934242a1a25142a021a03210)) = box17503_10_gram340_run16 := by decide +kernel

private theorem box17503_10_gram340_run : box17503_10_gram339_left.bind (run row17503Orientation.signs 22 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381a251a94151a89184518384a1a0818031) = box17503_10_gram340_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381a251a94151a89184518384a1a0818031 box17503_10_gram340_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381 box17503_10_gram340_run8_eq (box17503_10_gram340_run16_eq))

def box17503_10_gram340 : Tree 11 := .close 22 0x934242a1a25142a021a0321021a94298927682a5938497a172a14381a251a94151a89184518384a1a0818031
private theorem box17503_10_gram340_checked : box17503_10_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram339_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram340_run (by decide +kernel)

private def box17503_10_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram339_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a89184904384a140a14381a08184318031))).map Grid.toRows)
private def box17503_10_gram341_run0 : Option (Grid 11) := box17503_10_gram341_run0Rows.map Grid.ofRows
private theorem box17503_10_gram341_run0_eq : (box17503_10_gram339_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a89184904384a140a14381a08184318031)) = box17503_10_gram341_run0 := by decide +kernel

private def box17503_10_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram341_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a8))).map Grid.toRows)
private def box17503_10_gram341_run8 : Option (Grid 11) := box17503_10_gram341_run8Rows.map Grid.ofRows
private theorem box17503_10_gram341_run8_eq : (box17503_10_gram341_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a8)) = box17503_10_gram341_run8 := by decide +kernel

private def box17503_10_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram341_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a89384))).map Grid.toRows)
private def box17503_10_gram341_run16 : Option (Grid 11) := box17503_10_gram341_run16Rows.map Grid.ofRows
private theorem box17503_10_gram341_run16_eq : (box17503_10_gram341_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a89384)) = box17503_10_gram341_run16 := by decide +kernel

private def box17503_10_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram341_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084))).map Grid.toRows)
private def box17503_10_gram341_run24 : Option (Grid 11) := box17503_10_gram341_run24Rows.map Grid.ofRows
private theorem box17503_10_gram341_run24_eq : (box17503_10_gram341_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a98092769084)) = box17503_10_gram341_run24 := by decide +kernel

private def box17503_10_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram341_run24.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_10_gram341_run32 : Option (Grid 11) := box17503_10_gram341_run32Rows.map Grid.ofRows
private theorem box17503_10_gram341_run32_eq : (box17503_10_gram341_run24.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_10_gram341_run32 := by decide +kernel

private theorem box17503_10_gram341_run : box17503_10_gram339_right.bind (run row17503Orientation.signs 34 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a89184904384a140a14381a08184318031) = box17503_10_gram341_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a89184904384a140a14381a08184318031 box17503_10_gram341_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a8 box17503_10_gram341_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a89384 box17503_10_gram341_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8094409390a2905292a1a25121a0a98092769084 box17503_10_gram341_run24_eq (box17503_10_gram341_run32_eq))))

def box17503_10_gram341 : Tree 11 := .close 34 0x8094409390a2905292a1a25121a0a98092769084904397a172a1a2514031a98051a8938490844381904140312150512051a850a89184904384a140a14381a08184318031
private theorem box17503_10_gram341_checked : box17503_10_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram339_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram341_run (by decide +kernel)

def box17503_10_gram339 : Tree 11 := .split 6 0xa0414031438153a884a1a381 1 8 (186794272551659) box17503_10_gram340 box17503_10_gram341
private theorem box17503_10_gram339_checked : box17503_10_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram338_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram339_run box17503_10_gram339_left_eq box17503_10_gram339_right_eq box17503_10_gram340_checked box17503_10_gram341_checked

private def box17503_10_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram338_right.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_10_gram342_run0 : Option (Grid 11) := box17503_10_gram342_run0Rows.map Grid.ofRows
private theorem box17503_10_gram342_run0_eq : (box17503_10_gram338_right.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_10_gram342_run0 := by decide +kernel

private theorem box17503_10_gram342_run : box17503_10_gram338_right.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_10_gram342_run0 :=
  box17503_10_gram342_run0_eq

private def box17503_10_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram342_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram342_left : Option (Grid 11) := box17503_10_gram342_leftRows.map Grid.ofRows
private theorem box17503_10_gram342_left_eq : splitChild? row17503Orientation.signs box17503_10_gram342_run0 0 0 1 8 (186794272551659) false = box17503_10_gram342_left := by decide +kernel

private def box17503_10_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram342_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram342_right : Option (Grid 11) := box17503_10_gram342_rightRows.map Grid.ofRows
private theorem box17503_10_gram342_right_eq : splitChild? row17503Orientation.signs box17503_10_gram342_run0 0 0 1 8 (186794272551659) true = box17503_10_gram342_right := by decide +kernel

private def box17503_10_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram342_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150512051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram343_run0 : Option (Grid 11) := box17503_10_gram343_run0Rows.map Grid.ofRows
private theorem box17503_10_gram343_run0_eq : (box17503_10_gram342_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150512051a850a8918484a140a1a0818031)) = box17503_10_gram343_run0 := by decide +kernel

private def box17503_10_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram343_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150))).map Grid.toRows)
private def box17503_10_gram343_run8 : Option (Grid 11) := box17503_10_gram343_run8Rows.map Grid.ofRows
private theorem box17503_10_gram343_run8_eq : (box17503_10_gram343_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150)) = box17503_10_gram343_run8 := by decide +kernel

private def box17503_10_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram343_run8.bind (run row17503Orientation.signs 7 0x729697a192a1a251725121a0a980))).map Grid.toRows)
private def box17503_10_gram343_run16 : Option (Grid 11) := box17503_10_gram343_run16Rows.map Grid.ofRows
private theorem box17503_10_gram343_run16_eq : (box17503_10_gram343_run8.bind (run row17503Orientation.signs 7 0x729697a192a1a251725121a0a980)) = box17503_10_gram343_run16 := by decide +kernel

private theorem box17503_10_gram343_run : box17503_10_gram342_left.bind (run row17503Orientation.signs 23 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150512051a850a8918484a140a1a0818031) = box17503_10_gram343_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150512051a850a8918484a140a1a0818031 box17503_10_gram343_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150 box17503_10_gram343_run8_eq (box17503_10_gram343_run16_eq))

def box17503_10_gram343 : Tree 11 := .close 23 0x729697a192a1a251725121a0a98075a1a25151a8908490a1a94190412150512051a850a8918484a140a1a0818031
private theorem box17503_10_gram343_checked : box17503_10_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram342_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram343_run (by decide +kernel)

private def box17503_10_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram342_right.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8a0818031))).map Grid.toRows)
private def box17503_10_gram344_run0 : Option (Grid 11) := box17503_10_gram344_run0Rows.map Grid.ofRows
private theorem box17503_10_gram344_run0_eq : (box17503_10_gram342_right.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8a0818031)) = box17503_10_gram344_run0 := by decide +kernel

private def box17503_10_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram344_run0.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a075a1a25151a897a1))).map Grid.toRows)
private def box17503_10_gram344_run8 : Option (Grid 11) := box17503_10_gram344_run8Rows.map Grid.ofRows
private theorem box17503_10_gram344_run8_eq : (box17503_10_gram344_run0.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a075a1a25151a897a1)) = box17503_10_gram344_run8 := by decide +kernel

private def box17503_10_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram344_run8.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_10_gram344_run16 : Option (Grid 11) := box17503_10_gram344_run16Rows.map Grid.ofRows
private theorem box17503_10_gram344_run16_eq : (box17503_10_gram344_run8.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_10_gram344_run16 := by decide +kernel

private theorem box17503_10_gram344_run : box17503_10_gram342_right.bind (run row17503Orientation.signs 18 0x512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8a0818031) = box17503_10_gram344_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8a0818031 box17503_10_gram344_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a99276a251725121a075a1a25151a897a1 box17503_10_gram344_run8_eq (box17503_10_gram344_run16_eq))

def box17503_10_gram344 : Tree 11 := .close 18 0x512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8a0818031
private theorem box17503_10_gram344_checked : box17503_10_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram342_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram344_run (by decide +kernel)

def box17503_10_gram342 : Tree 11 := .split 3 0xa04140314381 1 8 (186794272551659) box17503_10_gram343 box17503_10_gram344
private theorem box17503_10_gram342_checked : box17503_10_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram338_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram342_run box17503_10_gram342_left_eq box17503_10_gram342_right_eq box17503_10_gram343_checked box17503_10_gram344_checked

def box17503_10_gram338 : Tree 11 := .split 0 0x0 1 10 (61167687849076) box17503_10_gram339 box17503_10_gram342
private theorem box17503_10_gram338_checked : box17503_10_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram337_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram338_run box17503_10_gram338_left_eq box17503_10_gram338_right_eq box17503_10_gram339_checked box17503_10_gram342_checked

private theorem box17503_10_gram345_run : box17503_10_gram337_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram337_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram337_right

private def box17503_10_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram337_right 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram345_left : Option (Grid 11) := box17503_10_gram345_leftRows.map Grid.ofRows
private theorem box17503_10_gram345_left_eq : splitChild? row17503Orientation.signs box17503_10_gram337_right 0 0 1 10 (61167687849076) false = box17503_10_gram345_left := by decide +kernel

private def box17503_10_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram337_right 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram345_right : Option (Grid 11) := box17503_10_gram345_rightRows.map Grid.ofRows
private theorem box17503_10_gram345_right_eq : splitChild? row17503Orientation.signs box17503_10_gram337_right 0 0 1 10 (61167687849076) true = box17503_10_gram345_right := by decide +kernel

private def box17503_10_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram345_left.bind (run row17503Orientation.signs 8 0xa251a087708387a1875375a151a8518353a8a381))).map Grid.toRows)
private def box17503_10_gram346_run0 : Option (Grid 11) := box17503_10_gram346_run0Rows.map Grid.ofRows
private theorem box17503_10_gram346_run0_eq : (box17503_10_gram345_left.bind (run row17503Orientation.signs 8 0xa251a087708387a1875375a151a8518353a8a381)) = box17503_10_gram346_run0 := by decide +kernel

private def box17503_10_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram346_run0.bind (run row17503Orientation.signs 2 0xa251a087))).map Grid.toRows)
private def box17503_10_gram346_run8 : Option (Grid 11) := box17503_10_gram346_run8Rows.map Grid.ofRows
private theorem box17503_10_gram346_run8_eq : (box17503_10_gram346_run0.bind (run row17503Orientation.signs 2 0xa251a087)) = box17503_10_gram346_run8 := by decide +kernel

private theorem box17503_10_gram346_run : box17503_10_gram345_left.bind (run row17503Orientation.signs 10 0xa251a087708387a1875375a151a8518353a8a381) = box17503_10_gram346_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa251a087708387a1875375a151a8518353a8a381 box17503_10_gram346_run0_eq (box17503_10_gram346_run8_eq)

private def box17503_10_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram346_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram346_left : Option (Grid 11) := box17503_10_gram346_leftRows.map Grid.ofRows
private theorem box17503_10_gram346_left_eq : splitChild? row17503Orientation.signs box17503_10_gram346_run8 0 0 1 8 (186794272551659) false = box17503_10_gram346_left := by decide +kernel

private def box17503_10_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram346_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram346_right : Option (Grid 11) := box17503_10_gram346_rightRows.map Grid.ofRows
private theorem box17503_10_gram346_right_eq : splitChild? row17503Orientation.signs box17503_10_gram346_run8 0 0 1 8 (186794272551659) true = box17503_10_gram346_right := by decide +kernel

private def box17503_10_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram346_left.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a981a25182a021a051a8a087918487a184a1a0818031))).map Grid.toRows)
private def box17503_10_gram347_run0 : Option (Grid 11) := box17503_10_gram347_run0Rows.map Grid.ofRows
private theorem box17503_10_gram347_run0_eq : (box17503_10_gram346_left.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a981a25182a021a051a8a087918487a184a1a0818031)) = box17503_10_gram347_run0 := by decide +kernel

private def box17503_10_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram347_run0.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a981a25182a0))).map Grid.toRows)
private def box17503_10_gram347_run8 : Option (Grid 11) := box17503_10_gram347_run8Rows.map Grid.ofRows
private theorem box17503_10_gram347_run8_eq : (box17503_10_gram347_run0.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a981a25182a0)) = box17503_10_gram347_run8 := by decide +kernel

private theorem box17503_10_gram347_run : box17503_10_gram346_left.bind (run row17503Orientation.signs 16 0x7296728597a175a192a1a981a25182a021a051a8a087918487a184a1a0818031) = box17503_10_gram347_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x7296728597a175a192a1a981a25182a021a051a8a087918487a184a1a0818031 box17503_10_gram347_run0_eq (box17503_10_gram347_run8_eq)

def box17503_10_gram347 : Tree 11 := .close 16 0x7296728597a175a192a1a981a25182a021a051a8a087918487a184a1a0818031
private theorem box17503_10_gram347_checked : box17503_10_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram347_run (by decide +kernel)

private def box17503_10_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram346_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a197817251a94182a021a0918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram348_run0 : Option (Grid 11) := box17503_10_gram348_run0Rows.map Grid.ofRows
private theorem box17503_10_gram348_run0_eq : (box17503_10_gram346_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a197817251a94182a021a0918484a1a0818031)) = box17503_10_gram348_run0 := by decide +kernel

private def box17503_10_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram348_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a19781))).map Grid.toRows)
private def box17503_10_gram348_run8 : Option (Grid 11) := box17503_10_gram348_run8Rows.map Grid.ofRows
private theorem box17503_10_gram348_run8_eq : (box17503_10_gram348_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a19781)) = box17503_10_gram348_run8 := by decide +kernel

private theorem box17503_10_gram348_run : box17503_10_gram346_right.bind (run row17503Orientation.signs 14 0xa21021a99276a28597a197817251a94182a021a0918484a1a0818031) = box17503_10_gram348_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a197817251a94182a021a0918484a1a0818031 box17503_10_gram348_run0_eq (box17503_10_gram348_run8_eq)

def box17503_10_gram348 : Tree 11 := .close 14 0xa21021a99276a28597a197817251a94182a021a0918484a1a0818031
private theorem box17503_10_gram348_checked : box17503_10_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram346_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram348_run (by decide +kernel)

def box17503_10_gram346 : Tree 11 := .split 10 0xa251a087708387a1875375a151a8518353a8a381 1 8 (186794272551659) box17503_10_gram347 box17503_10_gram348
private theorem box17503_10_gram346_checked : box17503_10_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram346_run box17503_10_gram346_left_eq box17503_10_gram346_right_eq box17503_10_gram347_checked box17503_10_gram348_checked

private def box17503_10_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram345_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381))).map Grid.toRows)
private def box17503_10_gram349_run0 : Option (Grid 11) := box17503_10_gram349_run0Rows.map Grid.ofRows
private theorem box17503_10_gram349_run0_eq : (box17503_10_gram345_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381)) = box17503_10_gram349_run0 := by decide +kernel

private theorem box17503_10_gram349_run : box17503_10_gram345_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381) = box17503_10_gram349_run0 :=
  box17503_10_gram349_run0_eq

private def box17503_10_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram349_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram349_left : Option (Grid 11) := box17503_10_gram349_leftRows.map Grid.ofRows
private theorem box17503_10_gram349_left_eq : splitChild? row17503Orientation.signs box17503_10_gram349_run0 0 0 1 8 (186794272551659) false = box17503_10_gram349_left := by decide +kernel

private def box17503_10_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram349_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram349_right : Option (Grid 11) := box17503_10_gram349_rightRows.map Grid.ofRows
private theorem box17503_10_gram349_right_eq : splitChild? row17503Orientation.signs box17503_10_gram349_run0 0 0 1 8 (186794272551659) true = box17503_10_gram349_right := by decide +kernel

private def box17503_10_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram349_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251215051a850a89184518384a1a0818031))).map Grid.toRows)
private def box17503_10_gram350_run0 : Option (Grid 11) := box17503_10_gram350_run0Rows.map Grid.ofRows
private theorem box17503_10_gram350_run0_eq : (box17503_10_gram349_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251215051a850a89184518384a1a0818031)) = box17503_10_gram350_run0 := by decide +kernel

private def box17503_10_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram350_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251))).map Grid.toRows)
private def box17503_10_gram350_run8 : Option (Grid 11) := box17503_10_gram350_run8Rows.map Grid.ofRows
private theorem box17503_10_gram350_run8_eq : (box17503_10_gram350_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251)) = box17503_10_gram350_run8 := by decide +kernel

private def box17503_10_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram350_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94296))).map Grid.toRows)
private def box17503_10_gram350_run16 : Option (Grid 11) := box17503_10_gram350_run16Rows.map Grid.ofRows
private theorem box17503_10_gram350_run16_eq : (box17503_10_gram350_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94296)) = box17503_10_gram350_run16 := by decide +kernel

private def box17503_10_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram350_run16.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_10_gram350_run24 : Option (Grid 11) := box17503_10_gram350_run24Rows.map Grid.ofRows
private theorem box17503_10_gram350_run24_eq : (box17503_10_gram350_run16.bind (run row17503Orientation.signs 1 0x4392)) = box17503_10_gram350_run24 := by decide +kernel

private theorem box17503_10_gram350_run : box17503_10_gram349_left.bind (run row17503Orientation.signs 25 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251215051a850a89184518384a1a0818031) = box17503_10_gram350_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251215051a850a89184518384a1a0818031 box17503_10_gram350_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251 box17503_10_gram350_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x439292a142a1a251425121a0321021a94296 box17503_10_gram350_run16_eq (box17503_10_gram350_run24_eq)))

def box17503_10_gram350 : Tree 11 := .close 25 0x439292a142a1a251425121a0321021a942969276938497a154a172a1a9814381a251215051a850a89184518384a1a0818031
private theorem box17503_10_gram350_checked : box17503_10_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram349_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram350_run (by decide +kernel)

private def box17503_10_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram349_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a25151a89041512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram351_run0 : Option (Grid 11) := box17503_10_gram351_run0Rows.map Grid.ofRows
private theorem box17503_10_gram351_run0_eq : (box17503_10_gram349_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a25151a89041512050a8918484a140a1a0818031)) = box17503_10_gram351_run0 := by decide +kernel

private def box17503_10_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram351_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a25151a8))).map Grid.toRows)
private def box17503_10_gram351_run8 : Option (Grid 11) := box17503_10_gram351_run8Rows.map Grid.ofRows
private theorem box17503_10_gram351_run8_eq : (box17503_10_gram351_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a25151a8)) = box17503_10_gram351_run8 := by decide +kernel

private def box17503_10_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram351_run8.bind (run row17503Orientation.signs 4 0x512021a9927697a1))).map Grid.toRows)
private def box17503_10_gram351_run16 : Option (Grid 11) := box17503_10_gram351_run16Rows.map Grid.ofRows
private theorem box17503_10_gram351_run16_eq : (box17503_10_gram351_run8.bind (run row17503Orientation.signs 4 0x512021a9927697a1)) = box17503_10_gram351_run16 := by decide +kernel

private theorem box17503_10_gram351_run : box17503_10_gram349_right.bind (run row17503Orientation.signs 20 0x512021a9927697a1a251725121a0a980908475a1a25151a89041512050a8918484a140a1a0818031) = box17503_10_gram351_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x512021a9927697a1a251725121a0a980908475a1a25151a89041512050a8918484a140a1a0818031 box17503_10_gram351_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x512021a9927697a1a251725121a0a980908475a1a25151a8 box17503_10_gram351_run8_eq (box17503_10_gram351_run16_eq))

def box17503_10_gram351 : Tree 11 := .close 20 0x512021a9927697a1a251725121a0a980908475a1a25151a89041512050a8918484a140a1a0818031
private theorem box17503_10_gram351_checked : box17503_10_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram349_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram351_run (by decide +kernel)

def box17503_10_gram349 : Tree 11 := .split 5 0xa0414031438153a8a381 1 8 (186794272551659) box17503_10_gram350 box17503_10_gram351
private theorem box17503_10_gram349_checked : box17503_10_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram345_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram349_run box17503_10_gram349_left_eq box17503_10_gram349_right_eq box17503_10_gram350_checked box17503_10_gram351_checked

def box17503_10_gram345 : Tree 11 := .split 0 0x0 1 10 (61167687849076) box17503_10_gram346 box17503_10_gram349
private theorem box17503_10_gram345_checked : box17503_10_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram345_run box17503_10_gram345_left_eq box17503_10_gram345_right_eq box17503_10_gram346_checked box17503_10_gram349_checked

def box17503_10_gram337 : Tree 11 := .split 1 0x8431 8 10 (-111268983051704) box17503_10_gram338 box17503_10_gram345
private theorem box17503_10_gram337_checked : box17503_10_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram333_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram337_run box17503_10_gram337_left_eq box17503_10_gram337_right_eq box17503_10_gram338_checked box17503_10_gram345_checked

def box17503_10_gram333 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram334 box17503_10_gram337
private theorem box17503_10_gram333_checked : box17503_10_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram307_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram333_run box17503_10_gram333_left_eq box17503_10_gram333_right_eq box17503_10_gram334_checked box17503_10_gram337_checked

def box17503_10_gram307 : Tree 11 := .split 0 0x0 8 10 (-123794306852361) box17503_10_gram308 box17503_10_gram333
theorem box17503_10_gram307_checked : box17503_10_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram306_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram307_run box17503_10_gram307_left_eq box17503_10_gram307_right_eq box17503_10_gram308_checked box17503_10_gram333_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
