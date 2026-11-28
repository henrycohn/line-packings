module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram1006_run : box17503_12_gram1005_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1005_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1005_left

private def box17503_12_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1005_left 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1006_left : Option (Grid 11) := box17503_12_gram1006_leftRows.map Grid.ofRows
private theorem box17503_12_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1005_left 0 0 1 10 (112815980040712) false = box17503_12_gram1006_left := by decide +kernel

private def box17503_12_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1005_left 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1006_right : Option (Grid 11) := box17503_12_gram1006_rightRows.map Grid.ofRows
private theorem box17503_12_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1005_left 0 0 1 10 (112815980040712) true = box17503_12_gram1006_right := by decide +kernel

private theorem box17503_12_gram1007_run : box17503_12_gram1006_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1006_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1006_left

private def box17503_12_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1006_left 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1007_left : Option (Grid 11) := box17503_12_gram1007_leftRows.map Grid.ofRows
private theorem box17503_12_gram1007_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1006_left 0 0 8 10 (-112815980040714) false = box17503_12_gram1007_left := by decide +kernel

private def box17503_12_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1006_left 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1007_right : Option (Grid 11) := box17503_12_gram1007_rightRows.map Grid.ofRows
private theorem box17503_12_gram1007_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1006_left 0 0 8 10 (-112815980040714) true = box17503_12_gram1007_right := by decide +kernel

private def box17503_12_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1007_left.bind (run row17503Orientation.signs 2 0x75a891a8))).map Grid.toRows)
private def box17503_12_gram1008_run0 : Option (Grid 11) := box17503_12_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1008_run0_eq : (box17503_12_gram1007_left.bind (run row17503Orientation.signs 2 0x75a891a8)) = box17503_12_gram1008_run0 := by decide +kernel

private theorem box17503_12_gram1008_run : box17503_12_gram1007_left.bind (run row17503Orientation.signs 2 0x75a891a8) = box17503_12_gram1008_run0 :=
  box17503_12_gram1008_run0_eq

private def box17503_12_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1008_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1008_left : Option (Grid 11) := box17503_12_gram1008_leftRows.map Grid.ofRows
private theorem box17503_12_gram1008_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1008_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1008_left := by decide +kernel

private def box17503_12_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1008_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1008_right : Option (Grid 11) := box17503_12_gram1008_rightRows.map Grid.ofRows
private theorem box17503_12_gram1008_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1008_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1008_right := by decide +kernel

private def box17503_12_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1008_left.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a082a5a081a25151a887a3a0839083a38193818031))).map Grid.toRows)
private def box17503_12_gram1009_run0 : Option (Grid 11) := box17503_12_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1009_run0_eq : (box17503_12_gram1008_left.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a082a5a081a25151a887a3a0839083a38193818031)) = box17503_12_gram1009_run0 := by decide +kernel

private def box17503_12_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1009_run0.bind (run row17503Orientation.signs 7 0xa28582a042a0a28582a082a5a081))).map Grid.toRows)
private def box17503_12_gram1009_run8 : Option (Grid 11) := box17503_12_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1009_run8_eq : (box17503_12_gram1009_run0.bind (run row17503Orientation.signs 7 0xa28582a042a0a28582a082a5a081)) = box17503_12_gram1009_run8 := by decide +kernel

private theorem box17503_12_gram1009_run : box17503_12_gram1008_left.bind (run row17503Orientation.signs 15 0xa28582a042a0a28582a082a5a081a25151a887a3a0839083a38193818031) = box17503_12_gram1009_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a042a0a28582a082a5a081a25151a887a3a0839083a38193818031 box17503_12_gram1009_run0_eq (box17503_12_gram1009_run8_eq)

private def box17503_12_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1009_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1009_left : Option (Grid 11) := box17503_12_gram1009_leftRows.map Grid.ofRows
private theorem box17503_12_gram1009_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1009_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1009_left := by decide +kernel

private def box17503_12_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1009_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1009_right : Option (Grid 11) := box17503_12_gram1009_rightRows.map Grid.ofRows
private theorem box17503_12_gram1009_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1009_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1009_right := by decide +kernel

private def box17503_12_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1009_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a9809184908475a184a140a1a081))).map Grid.toRows)
private def box17503_12_gram1010_run0 : Option (Grid 11) := box17503_12_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1010_run0_eq : (box17503_12_gram1009_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a9809184908475a184a140a1a081)) = box17503_12_gram1010_run0 := by decide +kernel

private def box17503_12_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1010_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251))).map Grid.toRows)
private def box17503_12_gram1010_run8 : Option (Grid 11) := box17503_12_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1010_run8_eq : (box17503_12_gram1010_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251)) = box17503_12_gram1010_run8 := by decide +kernel

private theorem box17503_12_gram1010_run : box17503_12_gram1009_left.bind (run row17503Orientation.signs 12 0x927697a192a1725121a0a9809184908475a184a140a1a081) = box17503_12_gram1010_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1725121a0a9809184908475a184a140a1a081 box17503_12_gram1010_run0_eq (box17503_12_gram1010_run8_eq)

def box17503_12_gram1010 : Tree 11 := .close 12 0x927697a192a1725121a0a9809184908475a184a140a1a081
private theorem box17503_12_gram1010_checked : box17503_12_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1009_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1010_run (by decide +kernel)

private def box17503_12_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1009_right.bind (run row17503Orientation.signs 8 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a091a851a891a4718387a175a184a1a081))).map Grid.toRows)
private def box17503_12_gram1011_run0 : Option (Grid 11) := box17503_12_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1011_run0_eq : (box17503_12_gram1009_right.bind (run row17503Orientation.signs 8 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a091a851a891a4718387a175a184a1a081)) = box17503_12_gram1011_run0 := by decide +kernel

private def box17503_12_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1011_run0.bind (run row17503Orientation.signs 8 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a0))).map Grid.toRows)
private def box17503_12_gram1011_run8 : Option (Grid 11) := box17503_12_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1011_run8_eq : (box17503_12_gram1011_run0.bind (run row17503Orientation.signs 8 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a0)) = box17503_12_gram1011_run8 := by decide +kernel

private def box17503_12_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1011_run8.bind (run row17503Orientation.signs 7 0xa42121a9429882a721a772969276))).map Grid.toRows)
private def box17503_12_gram1011_run16 : Option (Grid 11) := box17503_12_gram1011_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1011_run16_eq : (box17503_12_gram1011_run8.bind (run row17503Orientation.signs 7 0xa42121a9429882a721a772969276)) = box17503_12_gram1011_run16 := by decide +kernel

private theorem box17503_12_gram1011_run : box17503_12_gram1009_right.bind (run row17503Orientation.signs 23 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a091a851a891a4718387a175a184a1a081) = box17503_12_gram1011_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a091a851a891a4718387a175a184a1a081 box17503_12_gram1011_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a0 box17503_12_gram1011_run8_eq (box17503_12_gram1011_run16_eq))

def box17503_12_gram1011 : Tree 11 := .close 23 0xa42121a9429882a721a772969276a28597a187a192a17251a94182a021a091a851a891a4718387a175a184a1a081
private theorem box17503_12_gram1011_checked : box17503_12_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1009_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1011_run (by decide +kernel)

def box17503_12_gram1009 : Tree 11 := .split 15 0xa28582a042a0a28582a082a5a081a25151a887a3a0839083a38193818031 1 10 (106602408630171) box17503_12_gram1010 box17503_12_gram1011
private theorem box17503_12_gram1009_checked : box17503_12_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1008_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1009_run box17503_12_gram1009_left_eq box17503_12_gram1009_right_eq box17503_12_gram1010_checked box17503_12_gram1011_checked

private def box17503_12_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1008_right.bind (run row17503Orientation.signs 8 0x51a851987453954375a154a140315198954354a19381438153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_12_gram1012_run0 : Option (Grid 11) := box17503_12_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1012_run0_eq : (box17503_12_gram1008_right.bind (run row17503Orientation.signs 8 0x51a851987453954375a154a140315198954354a19381438153a891a851a884a1a38184318031)) = box17503_12_gram1012_run0 := by decide +kernel

private def box17503_12_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1012_run0.bind (run row17503Orientation.signs 8 0x51a851987453954375a154a140315198954354a19381))).map Grid.toRows)
private def box17503_12_gram1012_run8 : Option (Grid 11) := box17503_12_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1012_run8_eq : (box17503_12_gram1012_run0.bind (run row17503Orientation.signs 8 0x51a851987453954375a154a140315198954354a19381)) = box17503_12_gram1012_run8 := by decide +kernel

private def box17503_12_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1012_run8.bind (run row17503Orientation.signs 3 0x51a851987453))).map Grid.toRows)
private def box17503_12_gram1012_run16 : Option (Grid 11) := box17503_12_gram1012_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1012_run16_eq : (box17503_12_gram1012_run8.bind (run row17503Orientation.signs 3 0x51a851987453)) = box17503_12_gram1012_run16 := by decide +kernel

private theorem box17503_12_gram1012_run : box17503_12_gram1008_right.bind (run row17503Orientation.signs 19 0x51a851987453954375a154a140315198954354a19381438153a891a851a884a1a38184318031) = box17503_12_gram1012_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x51a851987453954375a154a140315198954354a19381438153a891a851a884a1a38184318031 box17503_12_gram1012_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x51a851987453954375a154a140315198954354a19381 box17503_12_gram1012_run8_eq (box17503_12_gram1012_run16_eq))

private def box17503_12_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1012_run16 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1012_left : Option (Grid 11) := box17503_12_gram1012_leftRows.map Grid.ofRows
private theorem box17503_12_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1012_run16 0 0 1 10 (106602408630171) false = box17503_12_gram1012_left := by decide +kernel

private def box17503_12_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1012_run16 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1012_right : Option (Grid 11) := box17503_12_gram1012_rightRows.map Grid.ofRows
private theorem box17503_12_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1012_run16 0 0 1 10 (106602408630171) true = box17503_12_gram1012_right := by decide +kernel

private def box17503_12_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1012_left.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a184a174a140a1a381a081a251a941a041))).map Grid.toRows)
private def box17503_12_gram1013_run0 : Option (Grid 11) := box17503_12_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1013_run0_eq : (box17503_12_gram1012_left.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a184a174a140a1a381a081a251a941a041)) = box17503_12_gram1013_run0 := by decide +kernel

private def box17503_12_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1013_run0.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a1))).map Grid.toRows)
private def box17503_12_gram1013_run8 : Option (Grid 11) := box17503_12_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1013_run8_eq : (box17503_12_gram1013_run0.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a1)) = box17503_12_gram1013_run8 := by decide +kernel

private def box17503_12_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1013_run8.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a0))).map Grid.toRows)
private def box17503_12_gram1013_run16 : Option (Grid 11) := box17503_12_gram1013_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1013_run16_eq : (box17503_12_gram1013_run8.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a0)) = box17503_12_gram1013_run16 := by decide +kernel

private def box17503_12_gram1013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1013_run16.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a2517251))).map Grid.toRows)
private def box17503_12_gram1013_run24 : Option (Grid 11) := box17503_12_gram1013_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1013_run24_eq : (box17503_12_gram1013_run16.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a2517251)) = box17503_12_gram1013_run24 := by decide +kernel

private def box17503_12_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1013_run24.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0))).map Grid.toRows)
private def box17503_12_gram1013_run32 : Option (Grid 11) := box17503_12_gram1013_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1013_run32_eq : (box17503_12_gram1013_run24.bind (run row17503Orientation.signs 8 0xa142213032104276a2853254824064974276976292a121a0)) = box17503_12_gram1013_run32 := by decide +kernel

private def box17503_12_gram1013_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1013_run32.bind (run row17503Orientation.signs 4 0xa142213032104276))).map Grid.toRows)
private def box17503_12_gram1013_run40 : Option (Grid 11) := box17503_12_gram1013_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1013_run40_eq : (box17503_12_gram1013_run32.bind (run row17503Orientation.signs 4 0xa142213032104276)) = box17503_12_gram1013_run40 := by decide +kernel

private theorem box17503_12_gram1013_run : box17503_12_gram1012_left.bind (run row17503Orientation.signs 44 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a184a174a140a1a381a081a251a941a041) = box17503_12_gram1013_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a184a174a140a1a381a081a251a941a041 box17503_12_gram1013_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a1 box17503_12_gram1013_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a0 box17503_12_gram1013_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a2517251 box17503_12_gram1013_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa142213032104276a2853254824064974276976292a121a0 box17503_12_gram1013_run32_eq (box17503_12_gram1013_run40_eq)))))

def box17503_12_gram1013 : Tree 11 := .close 44 0xa142213032104276a2853254824064974276976292a121a0649772969276976292a142a1a251725121a07296927692a1a2517251425121a075a154a14381a25121a053a851a897a184a174a140a1a381a081a251a941a041
private theorem box17503_12_gram1013_checked : box17503_12_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1012_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1013_run (by decide +kernel)

private def box17503_12_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1012_right.bind (run row17503Orientation.signs 8 0xa251a041403121a087a575a14381a25151a891a4718387a184a1a081a031))).map Grid.toRows)
private def box17503_12_gram1014_run0 : Option (Grid 11) := box17503_12_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1014_run0_eq : (box17503_12_gram1012_right.bind (run row17503Orientation.signs 8 0xa251a041403121a087a575a14381a25151a891a4718387a184a1a081a031)) = box17503_12_gram1014_run0 := by decide +kernel

private def box17503_12_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1014_run0.bind (run row17503Orientation.signs 7 0xa251a041403121a087a575a14381))).map Grid.toRows)
private def box17503_12_gram1014_run8 : Option (Grid 11) := box17503_12_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1014_run8_eq : (box17503_12_gram1014_run0.bind (run row17503Orientation.signs 7 0xa251a041403121a087a575a14381)) = box17503_12_gram1014_run8 := by decide +kernel

private theorem box17503_12_gram1014_run : box17503_12_gram1012_right.bind (run row17503Orientation.signs 15 0xa251a041403121a087a575a14381a25151a891a4718387a184a1a081a031) = box17503_12_gram1014_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa251a041403121a087a575a14381a25151a891a4718387a184a1a081a031 box17503_12_gram1014_run0_eq (box17503_12_gram1014_run8_eq)

private def box17503_12_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1014_run8 0 0 8 10 (-119029551451255) false).map Grid.toRows)
private def box17503_12_gram1014_left : Option (Grid 11) := box17503_12_gram1014_leftRows.map Grid.ofRows
private theorem box17503_12_gram1014_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1014_run8 0 0 8 10 (-119029551451255) false = box17503_12_gram1014_left := by decide +kernel

private def box17503_12_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1014_run8 0 0 8 10 (-119029551451255) true).map Grid.toRows)
private def box17503_12_gram1014_right : Option (Grid 11) := box17503_12_gram1014_rightRows.map Grid.ofRows
private theorem box17503_12_gram1014_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1014_run8 0 0 8 10 (-119029551451255) true = box17503_12_gram1014_right := by decide +kernel

private def box17503_12_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1014_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1015_run0 : Option (Grid 11) := box17503_12_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1015_run0_eq : (box17503_12_gram1014_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0)) = box17503_12_gram1015_run0 := by decide +kernel

private def box17503_12_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1015_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_12_gram1015_run8 : Option (Grid 11) := box17503_12_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1015_run8_eq : (box17503_12_gram1015_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94121a0)) = box17503_12_gram1015_run8 := by decide +kernel

private def box17503_12_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1015_run8.bind (run row17503Orientation.signs 4 0xa9212130321032a9))).map Grid.toRows)
private def box17503_12_gram1015_run16 : Option (Grid 11) := box17503_12_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1015_run16_eq : (box17503_12_gram1015_run8.bind (run row17503Orientation.signs 4 0xa9212130321032a9)) = box17503_12_gram1015_run16 := by decide +kernel

private theorem box17503_12_gram1015_run : box17503_12_gram1014_left.bind (run row17503Orientation.signs 20 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0) = box17503_12_gram1015_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0 box17503_12_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa9212130321032a921a9927697a19381a2517251a94121a0 box17503_12_gram1015_run8_eq (box17503_12_gram1015_run16_eq))

def box17503_12_gram1015 : Tree 11 := .close 20 0xa9212130321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0
private theorem box17503_12_gram1015_checked : box17503_12_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1014_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1015_run (by decide +kernel)

private def box17503_12_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1014_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a172513251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_12_gram1016_run0 : Option (Grid 11) := box17503_12_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1016_run0_eq : (box17503_12_gram1014_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a172513251a94121a053a891a851a8a381a081)) = box17503_12_gram1016_run0 := by decide +kernel

private def box17503_12_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1016_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a17251))).map Grid.toRows)
private def box17503_12_gram1016_run8 : Option (Grid 11) := box17503_12_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1016_run8_eq : (box17503_12_gram1016_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a17251)) = box17503_12_gram1016_run8 := by decide +kernel

private def box17503_12_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1016_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120))).map Grid.toRows)
private def box17503_12_gram1016_run16 : Option (Grid 11) := box17503_12_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1016_run16_eq : (box17503_12_gram1016_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120)) = box17503_12_gram1016_run16 := by decide +kernel

private def box17503_12_gram1016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1016_run16.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_12_gram1016_run24 : Option (Grid 11) := box17503_12_gram1016_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1016_run24_eq : (box17503_12_gram1016_run16.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_12_gram1016_run24 := by decide +kernel

private theorem box17503_12_gram1016_run : box17503_12_gram1014_right.bind (run row17503Orientation.signs 27 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a172513251a94121a053a891a851a8a381a081) = box17503_12_gram1016_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a172513251a94121a053a891a851a8a381a081 box17503_12_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a17251 box17503_12_gram1016_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619464536592637292a1a2517251325121306120 box17503_12_gram1016_run16_eq (box17503_12_gram1016_run24_eq)))

def box17503_12_gram1016 : Tree 11 := .close 27 0x2176619464536592637292a1a251725132512130612032107296927697a175a154a192a172513251a94121a053a891a851a8a381a081
private theorem box17503_12_gram1016_checked : box17503_12_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1014_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1016_run (by decide +kernel)

def box17503_12_gram1014 : Tree 11 := .split 15 0xa251a041403121a087a575a14381a25151a891a4718387a184a1a081a031 8 10 (-119029551451255) box17503_12_gram1015 box17503_12_gram1016
private theorem box17503_12_gram1014_checked : box17503_12_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1012_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1014_run box17503_12_gram1014_left_eq box17503_12_gram1014_right_eq box17503_12_gram1015_checked box17503_12_gram1016_checked

def box17503_12_gram1012 : Tree 11 := .split 19 0x51a851987453954375a154a140315198954354a19381438153a891a851a884a1a38184318031 1 10 (106602408630171) box17503_12_gram1013 box17503_12_gram1014
private theorem box17503_12_gram1012_checked : box17503_12_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1008_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1012_run box17503_12_gram1012_left_eq box17503_12_gram1012_right_eq box17503_12_gram1013_checked box17503_12_gram1014_checked

def box17503_12_gram1008 : Tree 11 := .split 2 0x75a891a8 1 8 (163608991697155) box17503_12_gram1009 box17503_12_gram1012
private theorem box17503_12_gram1008_checked : box17503_12_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1007_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1008_run box17503_12_gram1008_left_eq box17503_12_gram1008_right_eq box17503_12_gram1009_checked box17503_12_gram1012_checked

private def box17503_12_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1007_right.bind (run row17503Orientation.signs 5 0x90319381a03191a8a381))).map Grid.toRows)
private def box17503_12_gram1017_run0 : Option (Grid 11) := box17503_12_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1017_run0_eq : (box17503_12_gram1007_right.bind (run row17503Orientation.signs 5 0x90319381a03191a8a381)) = box17503_12_gram1017_run0 := by decide +kernel

private theorem box17503_12_gram1017_run : box17503_12_gram1007_right.bind (run row17503Orientation.signs 5 0x90319381a03191a8a381) = box17503_12_gram1017_run0 :=
  box17503_12_gram1017_run0_eq

private def box17503_12_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1017_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1017_left : Option (Grid 11) := box17503_12_gram1017_leftRows.map Grid.ofRows
private theorem box17503_12_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1017_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1017_left := by decide +kernel

private def box17503_12_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1017_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1017_right : Option (Grid 11) := box17503_12_gram1017_rightRows.map Grid.ofRows
private theorem box17503_12_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1017_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1017_right := by decide +kernel

private def box17503_12_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1017_left.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram1018_run0 : Option (Grid 11) := box17503_12_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1018_run0_eq : (box17503_12_gram1017_left.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081a251215051a850a8918484a1a0818031)) = box17503_12_gram1018_run0 := by decide +kernel

private def box17503_12_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1018_run0.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081))).map Grid.toRows)
private def box17503_12_gram1018_run8 : Option (Grid 11) := box17503_12_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1018_run8_eq : (box17503_12_gram1018_run0.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081)) = box17503_12_gram1018_run8 := by decide +kernel

private def box17503_12_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1018_run8.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084))).map Grid.toRows)
private def box17503_12_gram1018_run16 : Option (Grid 11) := box17503_12_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1018_run16_eq : (box17503_12_gram1018_run8.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084)) = box17503_12_gram1018_run16 := by decide +kernel

private def box17503_12_gram1018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1018_run16.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a0))).map Grid.toRows)
private def box17503_12_gram1018_run24 : Option (Grid 11) := box17503_12_gram1018_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1018_run24_eq : (box17503_12_gram1018_run16.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a0)) = box17503_12_gram1018_run24 := by decide +kernel

private def box17503_12_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1018_run24.bind (run row17503Orientation.signs 3 0xa940a9204098))).map Grid.toRows)
private def box17503_12_gram1018_run32 : Option (Grid 11) := box17503_12_gram1018_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1018_run32_eq : (box17503_12_gram1018_run24.bind (run row17503Orientation.signs 3 0xa940a9204098)) = box17503_12_gram1018_run32 := by decide +kernel

private theorem box17503_12_gram1018_run : box17503_12_gram1017_left.bind (run row17503Orientation.signs 35 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081a251215051a850a8918484a1a0818031) = box17503_12_gram1018_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081a251215051a850a8918484a1a0818031 box17503_12_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081 box17503_12_gram1018_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084 box17503_12_gram1018_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a92040989276a28590a2905292a1725182a021a0 box17503_12_gram1018_run24_eq (box17503_12_gram1018_run32_eq))))

def box17503_12_gram1018 : Tree 11 := .close 35 0xa940a92040989276a28590a2905292a1725182a021a09276a28597a1725182a021a0a9809084954375a154a190a1a981938143814081a251215051a850a8918484a1a0818031
private theorem box17503_12_gram1018_checked : box17503_12_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1017_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1018_run (by decide +kernel)

private def box17503_12_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1017_right.bind (run row17503Orientation.signs 7 0xa25154a151a890a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram1019_run0 : Option (Grid 11) := box17503_12_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1019_run0_eq : (box17503_12_gram1017_right.bind (run row17503Orientation.signs 7 0xa25154a151a890a1a981a0818031)) = box17503_12_gram1019_run0 := by decide +kernel

private theorem box17503_12_gram1019_run : box17503_12_gram1017_right.bind (run row17503Orientation.signs 7 0xa25154a151a890a1a981a0818031) = box17503_12_gram1019_run0 :=
  box17503_12_gram1019_run0_eq

private def box17503_12_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1019_run0 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram1019_left : Option (Grid 11) := box17503_12_gram1019_leftRows.map Grid.ofRows
private theorem box17503_12_gram1019_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1019_run0 0 0 8 10 (-106602408630173) false = box17503_12_gram1019_left := by decide +kernel

private def box17503_12_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1019_run0 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram1019_right : Option (Grid 11) := box17503_12_gram1019_rightRows.map Grid.ofRows
private theorem box17503_12_gram1019_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1019_run0 0 0 8 10 (-106602408630173) true = box17503_12_gram1019_right := by decide +kernel

private def box17503_12_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1019_left.bind (run row17503Orientation.signs 8 0xa25121a075a193814381a25121a053a891a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1020_run0 : Option (Grid 11) := box17503_12_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1020_run0_eq : (box17503_12_gram1019_left.bind (run row17503Orientation.signs 8 0xa25121a075a193814381a25121a053a891a851a887a384a1a381a081)) = box17503_12_gram1020_run0 := by decide +kernel

private def box17503_12_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1020_run0.bind (run row17503Orientation.signs 6 0xa25121a075a193814381a251))).map Grid.toRows)
private def box17503_12_gram1020_run8 : Option (Grid 11) := box17503_12_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1020_run8_eq : (box17503_12_gram1020_run0.bind (run row17503Orientation.signs 6 0xa25121a075a193814381a251)) = box17503_12_gram1020_run8 := by decide +kernel

private theorem box17503_12_gram1020_run : box17503_12_gram1019_left.bind (run row17503Orientation.signs 14 0xa25121a075a193814381a25121a053a891a851a887a384a1a381a081) = box17503_12_gram1020_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a075a193814381a25121a053a891a851a887a384a1a381a081 box17503_12_gram1020_run0_eq (box17503_12_gram1020_run8_eq)

private def box17503_12_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1020_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1020_left : Option (Grid 11) := box17503_12_gram1020_leftRows.map Grid.ofRows
private theorem box17503_12_gram1020_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1020_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1020_left := by decide +kernel

private def box17503_12_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1020_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1020_right : Option (Grid 11) := box17503_12_gram1020_rightRows.map Grid.ofRows
private theorem box17503_12_gram1020_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1020_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1020_right := by decide +kernel

private def box17503_12_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1020_left.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a184a154a1a381a081a2517251a94121a0))).map Grid.toRows)
private def box17503_12_gram1021_run0 : Option (Grid 11) := box17503_12_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1021_run0_eq : (box17503_12_gram1020_left.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a184a154a1a381a081a2517251a94121a0)) = box17503_12_gram1021_run0 := by decide +kernel

private def box17503_12_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1021_run0.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a1))).map Grid.toRows)
private def box17503_12_gram1021_run8 : Option (Grid 11) := box17503_12_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1021_run8_eq : (box17503_12_gram1021_run0.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a1)) = box17503_12_gram1021_run8 := by decide +kernel

private def box17503_12_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1021_run8.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a941532121a0))).map Grid.toRows)
private def box17503_12_gram1021_run16 : Option (Grid 11) := box17503_12_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1021_run16_eq : (box17503_12_gram1021_run8.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a941532121a0)) = box17503_12_gram1021_run16 := by decide +kernel

private theorem box17503_12_gram1021_run : box17503_12_gram1020_left.bind (run row17503Orientation.signs 24 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a184a154a1a381a081a2517251a94121a0) = box17503_12_gram1021_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a184a154a1a381a081a2517251a94121a0 box17503_12_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a1 box17503_12_gram1021_run8_eq (box17503_12_gram1021_run16_eq))

def box17503_12_gram1021 : Tree 11 := .close 24 0x953292a19381a2513251a941532121a0a210321021a953a892769184954397a184a154a1a381a081a2517251a94121a0
private theorem box17503_12_gram1021_checked : box17503_12_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1020_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1021_run (by decide +kernel)

private def box17503_12_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1020_right.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a89184718387a184a1a081))).map Grid.toRows)
private def box17503_12_gram1022_run0 : Option (Grid 11) := box17503_12_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1022_run0_eq : (box17503_12_gram1020_right.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a89184718387a184a1a081)) = box17503_12_gram1022_run0 := by decide +kernel

private def box17503_12_gram1022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1022_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a941))).map Grid.toRows)
private def box17503_12_gram1022_run8 : Option (Grid 11) := box17503_12_gram1022_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1022_run8_eq : (box17503_12_gram1022_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a941)) = box17503_12_gram1022_run8 := by decide +kernel

private def box17503_12_gram1022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1022_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_12_gram1022_run16 : Option (Grid 11) := box17503_12_gram1022_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1022_run16_eq : (box17503_12_gram1022_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_12_gram1022_run16 := by decide +kernel

private theorem box17503_12_gram1022_run : box17503_12_gram1020_right.bind (run row17503Orientation.signs 20 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a89184718387a184a1a081) = box17503_12_gram1022_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a89184718387a184a1a081 box17503_12_gram1022_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72197729692767183976297a187a192a1a2517251a941 box17503_12_gram1022_run8_eq (box17503_12_gram1022_run16_eq))

def box17503_12_gram1022 : Tree 11 := .close 20 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a89184718387a184a1a081
private theorem box17503_12_gram1022_checked : box17503_12_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1020_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1022_run (by decide +kernel)

def box17503_12_gram1020 : Tree 11 := .split 14 0xa25121a075a193814381a25121a053a891a851a887a384a1a381a081 1 10 (106602408630171) box17503_12_gram1021 box17503_12_gram1022
private theorem box17503_12_gram1020_checked : box17503_12_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1019_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1020_run box17503_12_gram1020_left_eq box17503_12_gram1020_right_eq box17503_12_gram1021_checked box17503_12_gram1022_checked

private def box17503_12_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1019_right.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1023_run0 : Option (Grid 11) := box17503_12_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1023_run0_eq : (box17503_12_gram1019_right.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_12_gram1023_run0 := by decide +kernel

private def box17503_12_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1023_run0.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8))).map Grid.toRows)
private def box17503_12_gram1023_run8 : Option (Grid 11) := box17503_12_gram1023_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1023_run8_eq : (box17503_12_gram1023_run0.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8)) = box17503_12_gram1023_run8 := by decide +kernel

private def box17503_12_gram1023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1023_run8.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a251))).map Grid.toRows)
private def box17503_12_gram1023_run16 : Option (Grid 11) := box17503_12_gram1023_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1023_run16_eq : (box17503_12_gram1023_run8.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a251)) = box17503_12_gram1023_run16 := by decide +kernel

private def box17503_12_gram1023_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1023_run16.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296))).map Grid.toRows)
private def box17503_12_gram1023_run24 : Option (Grid 11) := box17503_12_gram1023_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1023_run24_eq : (box17503_12_gram1023_run16.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296)) = box17503_12_gram1023_run24 := by decide +kernel

private def box17503_12_gram1023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1023_run24.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a29052))).map Grid.toRows)
private def box17503_12_gram1023_run32 : Option (Grid 11) := box17503_12_gram1023_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1023_run32_eq : (box17503_12_gram1023_run24.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a29052)) = box17503_12_gram1023_run32 := by decide +kernel

private def box17503_12_gram1023_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1023_run32.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a980))).map Grid.toRows)
private def box17503_12_gram1023_run40 : Option (Grid 11) := box17503_12_gram1023_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1023_run40_eq : (box17503_12_gram1023_run32.bind (run row17503Orientation.signs 8 0x8064869260926072905292a170a1a941a041904150218490a980)) = box17503_12_gram1023_run40 := by decide +kernel

private def box17503_12_gram1023_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1023_run40.bind (run row17503Orientation.signs 5 0x80648692609260729052))).map Grid.toRows)
private def box17503_12_gram1023_run48 : Option (Grid 11) := box17503_12_gram1023_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1023_run48_eq : (box17503_12_gram1023_run40.bind (run row17503Orientation.signs 5 0x80648692609260729052)) = box17503_12_gram1023_run48 := by decide +kernel

private theorem box17503_12_gram1023_run : box17503_12_gram1019_right.bind (run row17503Orientation.signs 53 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8a2859184908484a140a1a381a08182a0) = box17503_12_gram1023_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8a2859184908484a140a1a381a08182a0 box17503_12_gram1023_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8 box17503_12_gram1023_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a251 box17503_12_gram1023_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296 box17503_12_gram1023_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a29052 box17503_12_gram1023_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x8064869260926072905292a170a1a941a041904150218490a980 box17503_12_gram1023_run40_eq (box17503_12_gram1023_run48_eq))))))

def box17503_12_gram1023 : Tree 11 := .close 53 0x8064869260926072905292a170a1a941a041904150218490a98091808240214084104210409890a290527296927697a192a142a1725121a07296a285a943954375a192a193814381a2514251a94182a021a053a891a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_12_gram1023_checked : box17503_12_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1019_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1023_run (by decide +kernel)

def box17503_12_gram1019 : Tree 11 := .split 7 0xa25154a151a890a1a981a0818031 8 10 (-106602408630173) box17503_12_gram1020 box17503_12_gram1023
private theorem box17503_12_gram1019_checked : box17503_12_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1017_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1019_run box17503_12_gram1019_left_eq box17503_12_gram1019_right_eq box17503_12_gram1020_checked box17503_12_gram1023_checked

def box17503_12_gram1017 : Tree 11 := .split 5 0x90319381a03191a8a381 1 8 (163608991697155) box17503_12_gram1018 box17503_12_gram1019
private theorem box17503_12_gram1017_checked : box17503_12_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1007_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1017_run box17503_12_gram1017_left_eq box17503_12_gram1017_right_eq box17503_12_gram1018_checked box17503_12_gram1019_checked

def box17503_12_gram1007 : Tree 11 := .split 0 0x0 8 10 (-112815980040714) box17503_12_gram1008 box17503_12_gram1017
private theorem box17503_12_gram1007_checked : box17503_12_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1006_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1007_run box17503_12_gram1007_left_eq box17503_12_gram1007_right_eq box17503_12_gram1008_checked box17503_12_gram1017_checked

private def box17503_12_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1006_right.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_12_gram1024_run0 : Option (Grid 11) := box17503_12_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1024_run0_eq : (box17503_12_gram1006_right.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_12_gram1024_run0 := by decide +kernel

private theorem box17503_12_gram1024_run : box17503_12_gram1006_right.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_12_gram1024_run0 :=
  box17503_12_gram1024_run0_eq

private def box17503_12_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1024_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1024_left : Option (Grid 11) := box17503_12_gram1024_leftRows.map Grid.ofRows
private theorem box17503_12_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1024_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram1024_left := by decide +kernel

private def box17503_12_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1024_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1024_right : Option (Grid 11) := box17503_12_gram1024_rightRows.map Grid.ofRows
private theorem box17503_12_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1024_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram1024_right := by decide +kernel

private def box17503_12_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1024_left.bind (run row17503Orientation.signs 6 0x90a1a941903191a887a1a081))).map Grid.toRows)
private def box17503_12_gram1025_run0 : Option (Grid 11) := box17503_12_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1025_run0_eq : (box17503_12_gram1024_left.bind (run row17503Orientation.signs 6 0x90a1a941903191a887a1a081)) = box17503_12_gram1025_run0 := by decide +kernel

private theorem box17503_12_gram1025_run : box17503_12_gram1024_left.bind (run row17503Orientation.signs 6 0x90a1a941903191a887a1a081) = box17503_12_gram1025_run0 :=
  box17503_12_gram1025_run0_eq

private def box17503_12_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1025_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1025_left : Option (Grid 11) := box17503_12_gram1025_leftRows.map Grid.ofRows
private theorem box17503_12_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1025_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1025_left := by decide +kernel

private def box17503_12_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1025_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1025_right : Option (Grid 11) := box17503_12_gram1025_rightRows.map Grid.ofRows
private theorem box17503_12_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1025_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1025_right := by decide +kernel

private def box17503_12_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1025_left.bind (run row17503Orientation.signs 8 0xa25151a85198954354a17481438153a851a87483718384a1a381938143818031))).map Grid.toRows)
private def box17503_12_gram1026_run0 : Option (Grid 11) := box17503_12_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1026_run0_eq : (box17503_12_gram1025_left.bind (run row17503Orientation.signs 8 0xa25151a85198954354a17481438153a851a87483718384a1a381938143818031)) = box17503_12_gram1026_run0 := by decide +kernel

private def box17503_12_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1026_run0.bind (run row17503Orientation.signs 8 0xa25151a85198954354a17481438153a8))).map Grid.toRows)
private def box17503_12_gram1026_run8 : Option (Grid 11) := box17503_12_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1026_run8_eq : (box17503_12_gram1026_run0.bind (run row17503Orientation.signs 8 0xa25151a85198954354a17481438153a8)) = box17503_12_gram1026_run8 := by decide +kernel

private theorem box17503_12_gram1026_run : box17503_12_gram1025_left.bind (run row17503Orientation.signs 16 0xa25151a85198954354a17481438153a851a87483718384a1a381938143818031) = box17503_12_gram1026_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25151a85198954354a17481438153a851a87483718384a1a381938143818031 box17503_12_gram1026_run0_eq (box17503_12_gram1026_run8_eq)

private def box17503_12_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1026_run8 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1026_left : Option (Grid 11) := box17503_12_gram1026_leftRows.map Grid.ofRows
private theorem box17503_12_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1026_run8 0 0 1 10 (119029551451253) false = box17503_12_gram1026_left := by decide +kernel

private def box17503_12_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1026_run8 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1026_right : Option (Grid 11) := box17503_12_gram1026_rightRows.map Grid.ofRows
private theorem box17503_12_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1026_run8 0 0 1 10 (119029551451253) true = box17503_12_gram1026_right := by decide +kernel

private def box17503_12_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1026_left.bind (run row17503Orientation.signs 8 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a053a851a887a3a381a081a251a941a031))).map Grid.toRows)
private def box17503_12_gram1027_run0 : Option (Grid 11) := box17503_12_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1027_run0_eq : (box17503_12_gram1026_left.bind (run row17503Orientation.signs 8 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a053a851a887a3a381a081a251a941a031)) = box17503_12_gram1027_run0 := by decide +kernel

private def box17503_12_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1027_run0.bind (run row17503Orientation.signs 8 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a0))).map Grid.toRows)
private def box17503_12_gram1027_run8 : Option (Grid 11) := box17503_12_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1027_run8_eq : (box17503_12_gram1027_run0.bind (run row17503Orientation.signs 8 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a0)) = box17503_12_gram1027_run8 := by decide +kernel

private def box17503_12_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1027_run8.bind (run row17503Orientation.signs 8 0x93529532321021a99276a28597a1725182a0))).map Grid.toRows)
private def box17503_12_gram1027_run16 : Option (Grid 11) := box17503_12_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1027_run16_eq : (box17503_12_gram1027_run8.bind (run row17503Orientation.signs 8 0x93529532321021a99276a28597a1725182a0)) = box17503_12_gram1027_run16 := by decide +kernel

private def box17503_12_gram1027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1027_run16.bind (run row17503Orientation.signs 1 0x9352))).map Grid.toRows)
private def box17503_12_gram1027_run24 : Option (Grid 11) := box17503_12_gram1027_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1027_run24_eq : (box17503_12_gram1027_run16.bind (run row17503Orientation.signs 1 0x9352)) = box17503_12_gram1027_run24 := by decide +kernel

private theorem box17503_12_gram1027_run : box17503_12_gram1026_left.bind (run row17503Orientation.signs 25 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a053a851a887a3a381a081a251a941a031) = box17503_12_gram1027_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a053a851a887a3a381a081a251a941a031 box17503_12_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a0 box17503_12_gram1027_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93529532321021a99276a28597a1725182a0 box17503_12_gram1027_run16_eq (box17503_12_gram1027_run24_eq)))

def box17503_12_gram1027 : Tree 11 := .close 25 0x93529532321021a99276a28597a1725182a021a07183954375a154a192a1a25121a053a851a887a3a381a081a251a941a031
private theorem box17503_12_gram1027_checked : box17503_12_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1026_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1027_run (by decide +kernel)

private def box17503_12_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1026_right.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a891a4718387a175a184a140a1a081a031))).map Grid.toRows)
private def box17503_12_gram1028_run0 : Option (Grid 11) := box17503_12_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1028_run0_eq : (box17503_12_gram1026_right.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a891a4718387a175a184a140a1a081a031)) = box17503_12_gram1028_run0 := by decide +kernel

private def box17503_12_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1028_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a8))).map Grid.toRows)
private def box17503_12_gram1028_run8 : Option (Grid 11) := box17503_12_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1028_run8_eq : (box17503_12_gram1028_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a8)) = box17503_12_gram1028_run8 := by decide +kernel

private def box17503_12_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1028_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a1))).map Grid.toRows)
private def box17503_12_gram1028_run16 : Option (Grid 11) := box17503_12_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1028_run16_eq : (box17503_12_gram1028_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a1)) = box17503_12_gram1028_run16 := by decide +kernel

private def box17503_12_gram1028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1028_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a0))).map Grid.toRows)
private def box17503_12_gram1028_run24 : Option (Grid 11) := box17503_12_gram1028_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1028_run24_eq : (box17503_12_gram1028_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a0)) = box17503_12_gram1028_run24 := by decide +kernel

private def box17503_12_gram1028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1028_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a99276))).map Grid.toRows)
private def box17503_12_gram1028_run32 : Option (Grid 11) := box17503_12_gram1028_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1028_run32_eq : (box17503_12_gram1028_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592858240952021a99276)) = box17503_12_gram1028_run32 := by decide +kernel

private theorem box17503_12_gram1028_run : box17503_12_gram1026_right.bind (run row17503Orientation.signs 40 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a891a4718387a175a184a140a1a081a031) = box17503_12_gram1028_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a891a4718387a175a184a140a1a081a031 box17503_12_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a8 box17503_12_gram1028_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a1 box17503_12_gram1028_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a0 box17503_12_gram1028_run24_eq (box17503_12_gram1028_run32_eq))))

def box17503_12_gram1028 : Tree 11 := .close 40 0x21a77296a28592858240952021a992764276905292a142a1a2517251425121a064a995a87296927697a175a174a192a19081a2517251a94121a091a851a850a891a4718387a175a184a140a1a081a031
private theorem box17503_12_gram1028_checked : box17503_12_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1026_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1028_run (by decide +kernel)

def box17503_12_gram1026 : Tree 11 := .split 16 0xa25151a85198954354a17481438153a851a87483718384a1a381938143818031 1 10 (119029551451253) box17503_12_gram1027 box17503_12_gram1028
private theorem box17503_12_gram1026_checked : box17503_12_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1025_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1026_run box17503_12_gram1026_left_eq box17503_12_gram1026_right_eq box17503_12_gram1027_checked box17503_12_gram1028_checked

private def box17503_12_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1025_right.bind (run row17503Orientation.signs 8 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8718387a184a1a381a081908184318031))).map Grid.toRows)
private def box17503_12_gram1029_run0 : Option (Grid 11) := box17503_12_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1029_run0_eq : (box17503_12_gram1025_right.bind (run row17503Orientation.signs 8 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8718387a184a1a381a081908184318031)) = box17503_12_gram1029_run0 := by decide +kernel

private def box17503_12_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1029_run0.bind (run row17503Orientation.signs 8 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8))).map Grid.toRows)
private def box17503_12_gram1029_run8 : Option (Grid 11) := box17503_12_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1029_run8_eq : (box17503_12_gram1029_run0.bind (run row17503Orientation.signs 8 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8)) = box17503_12_gram1029_run8 := by decide +kernel

private def box17503_12_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1029_run8.bind (run row17503Orientation.signs 7 0x867151986194403164a995a89543))).map Grid.toRows)
private def box17503_12_gram1029_run16 : Option (Grid 11) := box17503_12_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1029_run16_eq : (box17503_12_gram1029_run8.bind (run row17503Orientation.signs 7 0x867151986194403164a995a89543)) = box17503_12_gram1029_run16 := by decide +kernel

private theorem box17503_12_gram1029_run : box17503_12_gram1025_right.bind (run row17503Orientation.signs 23 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8718387a184a1a381a081908184318031) = box17503_12_gram1029_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8718387a184a1a381a081908184318031 box17503_12_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8 box17503_12_gram1029_run8_eq (box17503_12_gram1029_run16_eq))

private def box17503_12_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1029_run16 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1029_left : Option (Grid 11) := box17503_12_gram1029_leftRows.map Grid.ofRows
private theorem box17503_12_gram1029_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1029_run16 0 0 1 10 (119029551451253) false = box17503_12_gram1029_left := by decide +kernel

private def box17503_12_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1029_run16 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1029_right : Option (Grid 11) := box17503_12_gram1029_rightRows.map Grid.ofRows
private theorem box17503_12_gram1029_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1029_run16 0 0 1 10 (119029551451253) true = box17503_12_gram1029_right := by decide +kernel

private def box17503_12_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1029_left.bind (run row17503Orientation.signs 8 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9504397a175a154a170a140a1a941a041))).map Grid.toRows)
private def box17503_12_gram1030_run0 : Option (Grid 11) := box17503_12_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1030_run0_eq : (box17503_12_gram1029_left.bind (run row17503Orientation.signs 8 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9504397a175a154a170a140a1a941a041)) = box17503_12_gram1030_run0 := by decide +kernel

private def box17503_12_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1030_run0.bind (run row17503Orientation.signs 8 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9))).map Grid.toRows)
private def box17503_12_gram1030_run8 : Option (Grid 11) := box17503_12_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1030_run8_eq : (box17503_12_gram1030_run0.bind (run row17503Orientation.signs 8 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9)) = box17503_12_gram1030_run8 := by decide +kernel

private def box17503_12_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1030_run8.bind (run row17503Orientation.signs 8 0x605265a160816571a69086906120509890766194605265716480619460528671))).map Grid.toRows)
private def box17503_12_gram1030_run16 : Option (Grid 11) := box17503_12_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1030_run16_eq : (box17503_12_gram1030_run8.bind (run row17503Orientation.signs 8 0x605265a160816571a69086906120509890766194605265716480619460528671)) = box17503_12_gram1030_run16 := by decide +kernel

private def box17503_12_gram1030_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1030_run16.bind (run row17503Orientation.signs 8 0x605265a160816571a690869061205098))).map Grid.toRows)
private def box17503_12_gram1030_run24 : Option (Grid 11) := box17503_12_gram1030_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1030_run24_eq : (box17503_12_gram1030_run16.bind (run row17503Orientation.signs 8 0x605265a160816571a690869061205098)) = box17503_12_gram1030_run24 := by decide +kernel

private theorem box17503_12_gram1030_run : box17503_12_gram1029_left.bind (run row17503Orientation.signs 32 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9504397a175a154a170a140a1a941a041) = box17503_12_gram1030_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9504397a175a154a170a140a1a941a041 box17503_12_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9 box17503_12_gram1030_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x605265a160816571a69086906120509890766194605265716480619460528671 box17503_12_gram1030_run16_eq (box17503_12_gram1030_run24_eq)))

def box17503_12_gram1030 : Tree 11 := .close 32 0x605265a160816571a69086906120509890766194605265716480619460528671657164806120619460526571215064a9504397a175a154a170a140a1a941a041
private theorem box17503_12_gram1030_checked : box17503_12_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1029_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1030_run (by decide +kernel)

private def box17503_12_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1029_right.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a891a891a4718387a140a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1031_run0 : Option (Grid 11) := box17503_12_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1031_run0_eq : (box17503_12_gram1029_right.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a891a891a4718387a140a1a381a081a941)) = box17503_12_gram1031_run0 := by decide +kernel

private def box17503_12_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1031_run0.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a8))).map Grid.toRows)
private def box17503_12_gram1031_run8 : Option (Grid 11) := box17503_12_gram1031_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1031_run8_eq : (box17503_12_gram1031_run0.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a8)) = box17503_12_gram1031_run8 := by decide +kernel

private def box17503_12_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1031_run8.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a1657164a961a995a8519861945043))).map Grid.toRows)
private def box17503_12_gram1031_run16 : Option (Grid 11) := box17503_12_gram1031_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1031_run16_eq : (box17503_12_gram1031_run8.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a1657164a961a995a8519861945043)) = box17503_12_gram1031_run16 := by decide +kernel

private def box17503_12_gram1031_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1031_run16.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052))).map Grid.toRows)
private def box17503_12_gram1031_run24 : Option (Grid 11) := box17503_12_gram1031_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1031_run24_eq : (box17503_12_gram1031_run16.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052)) = box17503_12_gram1031_run24 := by decide +kernel

private def box17503_12_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1031_run24.bind (run row17503Orientation.signs 1 0x5062))).map Grid.toRows)
private def box17503_12_gram1031_run32 : Option (Grid 11) := box17503_12_gram1031_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1031_run32_eq : (box17503_12_gram1031_run24.bind (run row17503Orientation.signs 1 0x5062)) = box17503_12_gram1031_run32 := by decide +kernel

private theorem box17503_12_gram1031_run : box17503_12_gram1029_right.bind (run row17503Orientation.signs 33 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a891a891a4718387a140a1a381a081a941) = box17503_12_gram1031_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a891a891a4718387a140a1a381a081a941 box17503_12_gram1031_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a8 box17503_12_gram1031_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x50626081657186906120509890766194605275a1657164a961a995a8519861945043 box17503_12_gram1031_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x506260816571869061205098907661946052 box17503_12_gram1031_run24_eq (box17503_12_gram1031_run32_eq))))

def box17503_12_gram1031 : Tree 11 := .close 33 0x50626081657186906120509890766194605275a1657164a961a995a851986194504397a175a154a170a1a94164a995a853a891a891a4718387a140a1a381a081a941
private theorem box17503_12_gram1031_checked : box17503_12_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1029_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1031_run (by decide +kernel)

def box17503_12_gram1029 : Tree 11 := .split 23 0x867151986194403164a995a8954354a193814381a94153a891a861a851a8718387a184a1a381a081908184318031 1 10 (119029551451253) box17503_12_gram1030 box17503_12_gram1031
private theorem box17503_12_gram1029_checked : box17503_12_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1025_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1029_run box17503_12_gram1029_left_eq box17503_12_gram1029_right_eq box17503_12_gram1030_checked box17503_12_gram1031_checked

def box17503_12_gram1025 : Tree 11 := .split 6 0x90a1a941903191a887a1a081 1 8 (163608991697155) box17503_12_gram1026 box17503_12_gram1029
private theorem box17503_12_gram1025_checked : box17503_12_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1024_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1025_run box17503_12_gram1025_left_eq box17503_12_gram1025_right_eq box17503_12_gram1026_checked box17503_12_gram1029_checked

private def box17503_12_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1024_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_12_gram1032_run0 : Option (Grid 11) := box17503_12_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1032_run0_eq : (box17503_12_gram1024_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_12_gram1032_run0 := by decide +kernel

private theorem box17503_12_gram1032_run : box17503_12_gram1024_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_12_gram1032_run0 :=
  box17503_12_gram1032_run0_eq

private def box17503_12_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1032_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1032_left : Option (Grid 11) := box17503_12_gram1032_leftRows.map Grid.ofRows
private theorem box17503_12_gram1032_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1032_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1032_left := by decide +kernel

private def box17503_12_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1032_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1032_right : Option (Grid 11) := box17503_12_gram1032_rightRows.map Grid.ofRows
private theorem box17503_12_gram1032_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1032_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1032_right := by decide +kernel

private def box17503_12_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1032_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a9439543504354a140a14381a081a25153a851a8a083908384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram1033_run0 : Option (Grid 11) := box17503_12_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1033_run0_eq : (box17503_12_gram1032_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a9439543504354a140a14381a081a25153a851a8a083908384a1a38193818031)) = box17503_12_gram1033_run0 := by decide +kernel

private def box17503_12_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1033_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a9439543504354a140a14381a081a251))).map Grid.toRows)
private def box17503_12_gram1033_run8 : Option (Grid 11) := box17503_12_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1033_run8_eq : (box17503_12_gram1033_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a9439543504354a140a14381a081a251)) = box17503_12_gram1033_run8 := by decide +kernel

private def box17503_12_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1033_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1033_run16 : Option (Grid 11) := box17503_12_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1033_run16_eq : (box17503_12_gram1033_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_12_gram1033_run16 := by decide +kernel

private theorem box17503_12_gram1033_run : box17503_12_gram1032_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a9439543504354a140a14381a081a25153a851a8a083908384a1a38193818031) = box17503_12_gram1033_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a9439543504354a140a14381a081a25153a851a8a083908384a1a38193818031 box17503_12_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a9439543504354a140a14381a081a251 box17503_12_gram1033_run8_eq (box17503_12_gram1033_run16_eq))

private def box17503_12_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1033_run16 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1033_left : Option (Grid 11) := box17503_12_gram1033_leftRows.map Grid.ofRows
private theorem box17503_12_gram1033_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1033_run16 0 0 1 10 (119029551451253) false = box17503_12_gram1033_left := by decide +kernel

private def box17503_12_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1033_run16 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1033_right : Option (Grid 11) := box17503_12_gram1033_rightRows.map Grid.ofRows
private theorem box17503_12_gram1033_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1033_run16 0 0 1 10 (119029551451253) true = box17503_12_gram1033_right := by decide +kernel

private def box17503_12_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1033_left.bind (run row17503Orientation.signs 8 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a891849084905275a184a192a1a381a08121a0))).map Grid.toRows)
private def box17503_12_gram1034_run0 : Option (Grid 11) := box17503_12_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1034_run0_eq : (box17503_12_gram1033_left.bind (run row17503Orientation.signs 8 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a891849084905275a184a192a1a381a08121a0)) = box17503_12_gram1034_run0 := by decide +kernel

private def box17503_12_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1034_run0.bind (run row17503Orientation.signs 8 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a89184))).map Grid.toRows)
private def box17503_12_gram1034_run8 : Option (Grid 11) := box17503_12_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1034_run8_eq : (box17503_12_gram1034_run0.bind (run row17503Orientation.signs 8 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a89184)) = box17503_12_gram1034_run8 := by decide +kernel

private def box17503_12_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1034_run8.bind (run row17503Orientation.signs 8 0xa921918021a921a772969276a285a9439762905297a192a19381))).map Grid.toRows)
private def box17503_12_gram1034_run16 : Option (Grid 11) := box17503_12_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1034_run16_eq : (box17503_12_gram1034_run8.bind (run row17503Orientation.signs 8 0xa921918021a921a772969276a285a9439762905297a192a19381)) = box17503_12_gram1034_run16 := by decide +kernel

private def box17503_12_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1034_run16.bind (run row17503Orientation.signs 5 0xa921918021a921a77296))).map Grid.toRows)
private def box17503_12_gram1034_run24 : Option (Grid 11) := box17503_12_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1034_run24_eq : (box17503_12_gram1034_run16.bind (run row17503Orientation.signs 5 0xa921918021a921a77296)) = box17503_12_gram1034_run24 := by decide +kernel

private theorem box17503_12_gram1034_run : box17503_12_gram1033_left.bind (run row17503Orientation.signs 29 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a891849084905275a184a192a1a381a08121a0) = box17503_12_gram1034_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a891849084905275a184a192a1a381a08121a0 box17503_12_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a89184 box17503_12_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa921918021a921a772969276a285a9439762905297a192a19381 box17503_12_gram1034_run16_eq (box17503_12_gram1034_run24_eq)))

def box17503_12_gram1034 : Tree 11 := .close 29 0xa921918021a921a772969276a285a9439762905297a192a1938143817251a94182a021a0918051a891849084905275a184a192a1a381a08121a0
private theorem box17503_12_gram1034_checked : box17503_12_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1033_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1034_run (by decide +kernel)

private def box17503_12_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1033_right.bind (run row17503Orientation.signs 8 0x809490a2a941a041a9809180409890a2905292a1a9419180905292a121a091a891a4908484a140a1a081))).map Grid.toRows)
private def box17503_12_gram1035_run0 : Option (Grid 11) := box17503_12_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1035_run0_eq : (box17503_12_gram1033_right.bind (run row17503Orientation.signs 8 0x809490a2a941a041a9809180409890a2905292a1a9419180905292a121a091a891a4908484a140a1a081)) = box17503_12_gram1035_run0 := by decide +kernel

private def box17503_12_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1035_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a041a9809180409890a2905292a1a94191809052))).map Grid.toRows)
private def box17503_12_gram1035_run8 : Option (Grid 11) := box17503_12_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1035_run8_eq : (box17503_12_gram1035_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a041a9809180409890a2905292a1a94191809052)) = box17503_12_gram1035_run8 := by decide +kernel

private def box17503_12_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1035_run8.bind (run row17503Orientation.signs 5 0x809490a2a941a041a980))).map Grid.toRows)
private def box17503_12_gram1035_run16 : Option (Grid 11) := box17503_12_gram1035_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1035_run16_eq : (box17503_12_gram1035_run8.bind (run row17503Orientation.signs 5 0x809490a2a941a041a980)) = box17503_12_gram1035_run16 := by decide +kernel

private theorem box17503_12_gram1035_run : box17503_12_gram1033_right.bind (run row17503Orientation.signs 21 0x809490a2a941a041a9809180409890a2905292a1a9419180905292a121a091a891a4908484a140a1a081) = box17503_12_gram1035_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2a941a041a9809180409890a2905292a1a9419180905292a121a091a891a4908484a140a1a081 box17503_12_gram1035_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a941a041a9809180409890a2905292a1a94191809052 box17503_12_gram1035_run8_eq (box17503_12_gram1035_run16_eq))

def box17503_12_gram1035 : Tree 11 := .close 21 0x809490a2a941a041a9809180409890a2905292a1a9419180905292a121a091a891a4908484a140a1a081
private theorem box17503_12_gram1035_checked : box17503_12_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1033_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1035_run (by decide +kernel)

def box17503_12_gram1033 : Tree 11 := .split 20 0xa28582a0a28582a0a9439543504354a140a14381a081a25153a851a8a083908384a1a38193818031 1 10 (119029551451253) box17503_12_gram1034 box17503_12_gram1035
private theorem box17503_12_gram1033_checked : box17503_12_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1032_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1033_run box17503_12_gram1033_left_eq box17503_12_gram1033_right_eq box17503_12_gram1034_checked box17503_12_gram1035_checked

private def box17503_12_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1032_right.bind (run row17503Orientation.signs 4 0x87a1a38184318031))).map Grid.toRows)
private def box17503_12_gram1036_run0 : Option (Grid 11) := box17503_12_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1036_run0_eq : (box17503_12_gram1032_right.bind (run row17503Orientation.signs 4 0x87a1a38184318031)) = box17503_12_gram1036_run0 := by decide +kernel

private theorem box17503_12_gram1036_run : box17503_12_gram1032_right.bind (run row17503Orientation.signs 4 0x87a1a38184318031) = box17503_12_gram1036_run0 :=
  box17503_12_gram1036_run0_eq

private def box17503_12_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1036_run0 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1036_left : Option (Grid 11) := box17503_12_gram1036_leftRows.map Grid.ofRows
private theorem box17503_12_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1036_run0 0 0 1 10 (119029551451253) false = box17503_12_gram1036_left := by decide +kernel

private def box17503_12_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1036_run0 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1036_right : Option (Grid 11) := box17503_12_gram1036_rightRows.map Grid.ofRows
private theorem box17503_12_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1036_run0 0 0 1 10 (119029551451253) true = box17503_12_gram1036_right := by decide +kernel

private def box17503_12_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1036_left.bind (run row17503Orientation.signs 8 0xa25121a087a575a1a25151a8a081a031))).map Grid.toRows)
private def box17503_12_gram1037_run0 : Option (Grid 11) := box17503_12_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1037_run0_eq : (box17503_12_gram1036_left.bind (run row17503Orientation.signs 8 0xa25121a087a575a1a25151a8a081a031)) = box17503_12_gram1037_run0 := by decide +kernel

private theorem box17503_12_gram1037_run : box17503_12_gram1036_left.bind (run row17503Orientation.signs 8 0xa25121a087a575a1a25151a8a081a031) = box17503_12_gram1037_run0 :=
  box17503_12_gram1037_run0_eq

private def box17503_12_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1037_run0 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram1037_left : Option (Grid 11) := box17503_12_gram1037_leftRows.map Grid.ofRows
private theorem box17503_12_gram1037_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1037_run0 0 0 8 10 (-106602408630173) false = box17503_12_gram1037_left := by decide +kernel

private def box17503_12_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1037_run0 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram1037_right : Option (Grid 11) := box17503_12_gram1037_rightRows.map Grid.ofRows
private theorem box17503_12_gram1037_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1037_run0 0 0 8 10 (-106602408630173) true = box17503_12_gram1037_right := by decide +kernel

private def box17503_12_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1037_left.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a891a851a887a3718387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1038_run0 : Option (Grid 11) := box17503_12_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1038_run0_eq : (box17503_12_gram1037_left.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a891a851a887a3718387a184a1a381a081)) = box17503_12_gram1038_run0 := by decide +kernel

private def box17503_12_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1038_run0.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a8))).map Grid.toRows)
private def box17503_12_gram1038_run8 : Option (Grid 11) := box17503_12_gram1038_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1038_run8_eq : (box17503_12_gram1038_run0.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a8)) = box17503_12_gram1038_run8 := by decide +kernel

private def box17503_12_gram1038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1038_run8.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a1))).map Grid.toRows)
private def box17503_12_gram1038_run16 : Option (Grid 11) := box17503_12_gram1038_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1038_run16_eq : (box17503_12_gram1038_run8.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a1)) = box17503_12_gram1038_run16 := by decide +kernel

private def box17503_12_gram1038_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1038_run16.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210))).map Grid.toRows)
private def box17503_12_gram1038_run24 : Option (Grid 11) := box17503_12_gram1038_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1038_run24_eq : (box17503_12_gram1038_run16.bind (run row17503Orientation.signs 8 0x6194645365926372917261729762615292a1a251725121303210)) = box17503_12_gram1038_run24 := by decide +kernel

private def box17503_12_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1038_run24.bind (run row17503Orientation.signs 5 0x61946453659263729172))).map Grid.toRows)
private def box17503_12_gram1038_run32 : Option (Grid 11) := box17503_12_gram1038_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1038_run32_eq : (box17503_12_gram1038_run24.bind (run row17503Orientation.signs 5 0x61946453659263729172)) = box17503_12_gram1038_run32 := by decide +kernel

private theorem box17503_12_gram1038_run : box17503_12_gram1037_left.bind (run row17503Orientation.signs 37 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a891a851a887a3718387a184a1a381a081) = box17503_12_gram1038_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a891a851a887a3718387a184a1a381a081 box17503_12_gram1038_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a8 box17503_12_gram1038_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a1 box17503_12_gram1038_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x6194645365926372917261729762615292a1a251725121303210 box17503_12_gram1038_run24_eq (box17503_12_gram1038_run32_eq))))

def box17503_12_gram1038 : Tree 11 := .close 37 0x6194645365926372917261729762615292a1a251725121303210729692767183954397a187a175a154a192a14381a25172513251a94121a053a891a851a887a3718387a184a1a381a081
private theorem box17503_12_gram1038_checked : box17503_12_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1037_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1038_run (by decide +kernel)

private def box17503_12_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1037_right.bind (run row17503Orientation.signs 8 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a851a8918487a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1039_run0 : Option (Grid 11) := box17503_12_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1039_run0_eq : (box17503_12_gram1037_right.bind (run row17503Orientation.signs 8 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a851a8918487a384a1a381a081a25121a0)) = box17503_12_gram1039_run0 := by decide +kernel

private def box17503_12_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1039_run0.bind (run row17503Orientation.signs 8 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a8))).map Grid.toRows)
private def box17503_12_gram1039_run8 : Option (Grid 11) := box17503_12_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1039_run8_eq : (box17503_12_gram1039_run0.bind (run row17503Orientation.signs 8 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a8)) = box17503_12_gram1039_run8 := by decide +kernel

private def box17503_12_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1039_run8.bind (run row17503Orientation.signs 8 0x429882a772969276976297a187a192a142a1a2517251425121303210))).map Grid.toRows)
private def box17503_12_gram1039_run16 : Option (Grid 11) := box17503_12_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1039_run16_eq : (box17503_12_gram1039_run8.bind (run row17503Orientation.signs 8 0x429882a772969276976297a187a192a142a1a2517251425121303210)) = box17503_12_gram1039_run16 := by decide +kernel

private def box17503_12_gram1039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1039_run16.bind (run row17503Orientation.signs 6 0x429882a772969276976297a1))).map Grid.toRows)
private def box17503_12_gram1039_run24 : Option (Grid 11) := box17503_12_gram1039_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1039_run24_eq : (box17503_12_gram1039_run16.bind (run row17503Orientation.signs 6 0x429882a772969276976297a1)) = box17503_12_gram1039_run24 := by decide +kernel

private theorem box17503_12_gram1039_run : box17503_12_gram1037_right.bind (run row17503Orientation.signs 30 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a851a8918487a384a1a381a081a25121a0) = box17503_12_gram1039_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a851a8918487a384a1a381a081a25121a0 box17503_12_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a8 box17503_12_gram1039_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a772969276976297a187a192a142a1a2517251425121303210 box17503_12_gram1039_run16_eq (box17503_12_gram1039_run24_eq)))

def box17503_12_gram1039 : Tree 11 := .close 30 0x429882a772969276976297a187a192a142a1a2517251425121303210718375a154a13251a94121a053a891a851a8918487a384a1a381a081a25121a0
private theorem box17503_12_gram1039_checked : box17503_12_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1037_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1039_run (by decide +kernel)

def box17503_12_gram1037 : Tree 11 := .split 8 0xa25121a087a575a1a25151a8a081a031 8 10 (-106602408630173) box17503_12_gram1038 box17503_12_gram1039
private theorem box17503_12_gram1037_checked : box17503_12_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1036_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1037_run box17503_12_gram1037_left_eq box17503_12_gram1037_right_eq box17503_12_gram1038_checked box17503_12_gram1039_checked

private def box17503_12_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1036_right.bind (run row17503Orientation.signs 8 0xa2515198954354a193814381a03153a891a851a891a4718387a184a1))).map Grid.toRows)
private def box17503_12_gram1040_run0 : Option (Grid 11) := box17503_12_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1040_run0_eq : (box17503_12_gram1036_right.bind (run row17503Orientation.signs 8 0xa2515198954354a193814381a03153a891a851a891a4718387a184a1)) = box17503_12_gram1040_run0 := by decide +kernel

private def box17503_12_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1040_run0.bind (run row17503Orientation.signs 6 0xa2515198954354a193814381))).map Grid.toRows)
private def box17503_12_gram1040_run8 : Option (Grid 11) := box17503_12_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1040_run8_eq : (box17503_12_gram1040_run0.bind (run row17503Orientation.signs 6 0xa2515198954354a193814381)) = box17503_12_gram1040_run8 := by decide +kernel

private theorem box17503_12_gram1040_run : box17503_12_gram1036_right.bind (run row17503Orientation.signs 14 0xa2515198954354a193814381a03153a891a851a891a4718387a184a1) = box17503_12_gram1040_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa2515198954354a193814381a03153a891a851a891a4718387a184a1 box17503_12_gram1040_run0_eq (box17503_12_gram1040_run8_eq)

private def box17503_12_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1040_run8 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram1040_left : Option (Grid 11) := box17503_12_gram1040_leftRows.map Grid.ofRows
private theorem box17503_12_gram1040_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1040_run8 0 0 8 10 (-106602408630173) false = box17503_12_gram1040_left := by decide +kernel

private def box17503_12_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1040_run8 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram1040_right : Option (Grid 11) := box17503_12_gram1040_rightRows.map Grid.ofRows
private theorem box17503_12_gram1040_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1040_run8 0 0 8 10 (-106602408630173) true = box17503_12_gram1040_right := by decide +kernel

private def box17503_12_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1040_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a25172512130325121a075a1a081a251a941a03153a891a851a8718387a1a381))).map Grid.toRows)
private def box17503_12_gram1041_run0 : Option (Grid 11) := box17503_12_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1041_run0_eq : (box17503_12_gram1040_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a25172512130325121a075a1a081a251a941a03153a891a851a8718387a1a381)) = box17503_12_gram1041_run0 := by decide +kernel

private def box17503_12_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1041_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a25172512130325121a075a1a081a251))).map Grid.toRows)
private def box17503_12_gram1041_run8 : Option (Grid 11) := box17503_12_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1041_run8_eq : (box17503_12_gram1041_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a25172512130325121a075a1a081a251)) = box17503_12_gram1041_run8 := by decide +kernel

private def box17503_12_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1041_run8.bind (run row17503Orientation.signs 5 0x321032a921a9927697a1))).map Grid.toRows)
private def box17503_12_gram1041_run16 : Option (Grid 11) := box17503_12_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1041_run16_eq : (box17503_12_gram1041_run8.bind (run row17503Orientation.signs 5 0x321032a921a9927697a1)) = box17503_12_gram1041_run16 := by decide +kernel

private theorem box17503_12_gram1041_run : box17503_12_gram1040_left.bind (run row17503Orientation.signs 21 0x321032a921a9927697a1a25172512130325121a075a1a081a251a941a03153a891a851a8718387a1a381) = box17503_12_gram1041_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a9927697a1a25172512130325121a075a1a081a251a941a03153a891a851a8718387a1a381 box17503_12_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a9927697a1a25172512130325121a075a1a081a251 box17503_12_gram1041_run8_eq (box17503_12_gram1041_run16_eq))

def box17503_12_gram1041 : Tree 11 := .close 21 0x321032a921a9927697a1a25172512130325121a075a1a081a251a941a03153a891a851a8718387a1a381
private theorem box17503_12_gram1041_checked : box17503_12_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1040_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1041_run (by decide +kernel)

private def box17503_12_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1040_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a13251a94121a053a891a851a887a3a381a081))).map Grid.toRows)
private def box17503_12_gram1042_run0 : Option (Grid 11) := box17503_12_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1042_run0_eq : (box17503_12_gram1040_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a13251a94121a053a891a851a887a3a381a081)) = box17503_12_gram1042_run0 := by decide +kernel

private def box17503_12_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1042_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a13251))).map Grid.toRows)
private def box17503_12_gram1042_run8 : Option (Grid 11) := box17503_12_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1042_run8_eq : (box17503_12_gram1042_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a13251)) = box17503_12_gram1042_run8 := by decide +kernel

private def box17503_12_gram1042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1042_run8.bind (run row17503Orientation.signs 4 0x312032a921a99276))).map Grid.toRows)
private def box17503_12_gram1042_run16 : Option (Grid 11) := box17503_12_gram1042_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1042_run16_eq : (box17503_12_gram1042_run8.bind (run row17503Orientation.signs 4 0x312032a921a99276)) = box17503_12_gram1042_run16 := by decide +kernel

private theorem box17503_12_gram1042_run : box17503_12_gram1040_right.bind (run row17503Orientation.signs 20 0x312032a921a9927697a1a251725121303210718375a13251a94121a053a891a851a887a3a381a081) = box17503_12_gram1042_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a9927697a1a251725121303210718375a13251a94121a053a891a851a887a3a381a081 box17503_12_gram1042_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9927697a1a251725121303210718375a13251 box17503_12_gram1042_run8_eq (box17503_12_gram1042_run16_eq))

def box17503_12_gram1042 : Tree 11 := .close 20 0x312032a921a9927697a1a251725121303210718375a13251a94121a053a891a851a887a3a381a081
private theorem box17503_12_gram1042_checked : box17503_12_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1040_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1042_run (by decide +kernel)

def box17503_12_gram1040 : Tree 11 := .split 14 0xa2515198954354a193814381a03153a891a851a891a4718387a184a1 8 10 (-106602408630173) box17503_12_gram1041 box17503_12_gram1042
private theorem box17503_12_gram1040_checked : box17503_12_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1036_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1040_run box17503_12_gram1040_left_eq box17503_12_gram1040_right_eq box17503_12_gram1041_checked box17503_12_gram1042_checked

def box17503_12_gram1036 : Tree 11 := .split 4 0x87a1a38184318031 1 10 (119029551451253) box17503_12_gram1037 box17503_12_gram1040
private theorem box17503_12_gram1036_checked : box17503_12_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1032_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1036_run box17503_12_gram1036_left_eq box17503_12_gram1036_right_eq box17503_12_gram1037_checked box17503_12_gram1040_checked

def box17503_12_gram1032 : Tree 11 := .split 2 0xa94191a8 1 8 (163608991697155) box17503_12_gram1033 box17503_12_gram1036
private theorem box17503_12_gram1032_checked : box17503_12_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1024_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1032_run box17503_12_gram1032_left_eq box17503_12_gram1032_right_eq box17503_12_gram1033_checked box17503_12_gram1036_checked

def box17503_12_gram1024 : Tree 11 := .split 3 0x938191a451a4 8 10 (-112815980040714) box17503_12_gram1025 box17503_12_gram1032
private theorem box17503_12_gram1024_checked : box17503_12_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1006_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1024_run box17503_12_gram1024_left_eq box17503_12_gram1024_right_eq box17503_12_gram1025_checked box17503_12_gram1032_checked

def box17503_12_gram1006 : Tree 11 := .split 0 0x0 1 10 (112815980040712) box17503_12_gram1007 box17503_12_gram1024
theorem box17503_12_gram1006_checked : box17503_12_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1005_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1006_run box17503_12_gram1006_left_eq box17503_12_gram1006_right_eq box17503_12_gram1007_checked box17503_12_gram1024_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
