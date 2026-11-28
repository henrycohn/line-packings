module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1062_left.bind (run row17503Orientation.signs 2 0x938191a8))).map Grid.toRows)
private def box17503_13_gram1063_run0 : Option (Grid 11) := box17503_13_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1063_run0_eq : (box17503_13_gram1062_left.bind (run row17503Orientation.signs 2 0x938191a8)) = box17503_13_gram1063_run0 := by decide +kernel

private theorem box17503_13_gram1063_run : box17503_13_gram1062_left.bind (run row17503Orientation.signs 2 0x938191a8) = box17503_13_gram1063_run0 :=
  box17503_13_gram1063_run0_eq

private def box17503_13_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1063_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1063_left : Option (Grid 11) := box17503_13_gram1063_leftRows.map Grid.ofRows
private theorem box17503_13_gram1063_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1063_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1063_left := by decide +kernel

private def box17503_13_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1063_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1063_right : Option (Grid 11) := box17503_13_gram1063_rightRows.map Grid.ofRows
private theorem box17503_13_gram1063_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1063_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1063_right := by decide +kernel

private theorem box17503_13_gram1064_run : box17503_13_gram1063_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1063_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1063_left

private def box17503_13_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1063_left 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1064_left : Option (Grid 11) := box17503_13_gram1064_leftRows.map Grid.ofRows
private theorem box17503_13_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1063_left 0 0 1 8 (164169362333132) false = box17503_13_gram1064_left := by decide +kernel

private def box17503_13_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1063_left 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1064_right : Option (Grid 11) := box17503_13_gram1064_rightRows.map Grid.ofRows
private theorem box17503_13_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1063_left 0 0 1 8 (164169362333132) true = box17503_13_gram1064_right := by decide +kernel

private def box17503_13_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1064_left.bind (run row17503Orientation.signs 8 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381a081a03153a8908384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram1065_run0 : Option (Grid 11) := box17503_13_gram1065_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1065_run0_eq : (box17503_13_gram1064_left.bind (run row17503Orientation.signs 8 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381a081a03153a8908384a1a38193818031)) = box17503_13_gram1065_run0 := by decide +kernel

private def box17503_13_gram1065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1065_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381))).map Grid.toRows)
private def box17503_13_gram1065_run8 : Option (Grid 11) := box17503_13_gram1065_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1065_run8_eq : (box17503_13_gram1065_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381)) = box17503_13_gram1065_run8 := by decide +kernel

private def box17503_13_gram1065_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1065_run8.bind (run row17503Orientation.signs 6 0xa285425182a0a25121a087a5))).map Grid.toRows)
private def box17503_13_gram1065_run16 : Option (Grid 11) := box17503_13_gram1065_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1065_run16_eq : (box17503_13_gram1065_run8.bind (run row17503Orientation.signs 6 0xa285425182a0a25121a087a5)) = box17503_13_gram1065_run16 := by decide +kernel

private theorem box17503_13_gram1065_run : box17503_13_gram1064_left.bind (run row17503Orientation.signs 22 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381a081a03153a8908384a1a38193818031) = box17503_13_gram1065_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381a081a03153a8908384a1a38193818031 box17503_13_gram1065_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381 box17503_13_gram1065_run8_eq (box17503_13_gram1065_run16_eq))

private def box17503_13_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1065_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1065_left : Option (Grid 11) := box17503_13_gram1065_leftRows.map Grid.ofRows
private theorem box17503_13_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1065_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1065_left := by decide +kernel

private def box17503_13_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1065_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1065_right : Option (Grid 11) := box17503_13_gram1065_rightRows.map Grid.ofRows
private theorem box17503_13_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1065_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1065_right := by decide +kernel

private def box17503_13_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1065_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a89184908487a175a184a174a140a1a081))).map Grid.toRows)
private def box17503_13_gram1066_run0 : Option (Grid 11) := box17503_13_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1066_run0_eq : (box17503_13_gram1065_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a89184908487a175a184a174a140a1a081)) = box17503_13_gram1066_run0 := by decide +kernel

private def box17503_13_gram1066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1066_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a8))).map Grid.toRows)
private def box17503_13_gram1066_run8 : Option (Grid 11) := box17503_13_gram1066_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1066_run8_eq : (box17503_13_gram1066_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a8)) = box17503_13_gram1066_run8 := by decide +kernel

private def box17503_13_gram1066_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1066_run8.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_13_gram1066_run16 : Option (Grid 11) := box17503_13_gram1066_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1066_run16_eq : (box17503_13_gram1066_run8.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_13_gram1066_run16 := by decide +kernel

private theorem box17503_13_gram1066_run : box17503_13_gram1065_left.bind (run row17503Orientation.signs 22 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a89184908487a175a184a174a140a1a081) = box17503_13_gram1066_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a89184908487a175a184a174a140a1a081 box17503_13_gram1066_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a8 box17503_13_gram1066_run8_eq (box17503_13_gram1066_run16_eq))

def box17503_13_gram1066 : Tree 11 := .close 22 0x429882a742a772969276a28597a192a1a251725182a021a0a98051a89184908487a175a184a174a140a1a081
private theorem box17503_13_gram1066_checked : box17503_13_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1065_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1066_run (by decide +kernel)

private def box17503_13_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1065_right.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4908487a3718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1067_run0 : Option (Grid 11) := box17503_13_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1067_run0_eq : (box17503_13_gram1065_right.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4908487a3718387a184a140a1a381a081)) = box17503_13_gram1067_run0 := by decide +kernel

private def box17503_13_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1067_run0.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4))).map Grid.toRows)
private def box17503_13_gram1067_run8 : Option (Grid 11) := box17503_13_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1067_run8_eq : (box17503_13_gram1067_run0.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4)) = box17503_13_gram1067_run8 := by decide +kernel

private def box17503_13_gram1067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1067_run8.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a1))).map Grid.toRows)
private def box17503_13_gram1067_run16 : Option (Grid 11) := box17503_13_gram1067_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1067_run16_eq : (box17503_13_gram1067_run8.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a1)) = box17503_13_gram1067_run16 := by decide +kernel

private def box17503_13_gram1067_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1067_run16.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a1725182313210))).map Grid.toRows)
private def box17503_13_gram1067_run24 : Option (Grid 11) := box17503_13_gram1067_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1067_run24_eq : (box17503_13_gram1067_run16.bind (run row17503Orientation.signs 8 0xa940a920a2104098219772969276a28590a29762905297a1725182313210)) = box17503_13_gram1067_run24 := by decide +kernel

private def box17503_13_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1067_run24.bind (run row17503Orientation.signs 7 0xa940a920a2104098219772969276))).map Grid.toRows)
private def box17503_13_gram1067_run32 : Option (Grid 11) := box17503_13_gram1067_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1067_run32_eq : (box17503_13_gram1067_run24.bind (run row17503Orientation.signs 7 0xa940a920a2104098219772969276)) = box17503_13_gram1067_run32 := by decide +kernel

private theorem box17503_13_gram1067_run : box17503_13_gram1065_right.bind (run row17503Orientation.signs 39 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4908487a3718387a184a140a1a381a081) = box17503_13_gram1067_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4908487a3718387a184a140a1a381a081 box17503_13_gram1067_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4 box17503_13_gram1067_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a1 box17503_13_gram1067_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a2104098219772969276a28590a29762905297a1725182313210 box17503_13_gram1067_run24_eq (box17503_13_gram1067_run32_eq))))

def box17503_13_gram1067 : Tree 11 := .close 39 0xa940a920a2104098219772969276a28590a29762905297a172518231321072969276a2857183954397a187a175a192a17251a94182a021a091a851a891a4908487a3718387a184a140a1a381a081
private theorem box17503_13_gram1067_checked : box17503_13_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1065_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1067_run (by decide +kernel)

def box17503_13_gram1065 : Tree 11 := .split 22 0xa285425182a0a25121a087a5745375a154a1a25151a8512050a84381a081a03153a8908384a1a38193818031 1 10 (107402298732381) box17503_13_gram1066 box17503_13_gram1067
private theorem box17503_13_gram1065_checked : box17503_13_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1064_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1065_run box17503_13_gram1065_left_eq box17503_13_gram1065_right_eq box17503_13_gram1066_checked box17503_13_gram1067_checked

private def box17503_13_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1064_right.bind (run row17503Orientation.signs 8 0x403151987483954354a19381438153a891a851a887a184a1a38184318031))).map Grid.toRows)
private def box17503_13_gram1068_run0 : Option (Grid 11) := box17503_13_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1068_run0_eq : (box17503_13_gram1064_right.bind (run row17503Orientation.signs 8 0x403151987483954354a19381438153a891a851a887a184a1a38184318031)) = box17503_13_gram1068_run0 := by decide +kernel

private def box17503_13_gram1068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1068_run0.bind (run row17503Orientation.signs 7 0x403151987483954354a193814381))).map Grid.toRows)
private def box17503_13_gram1068_run8 : Option (Grid 11) := box17503_13_gram1068_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1068_run8_eq : (box17503_13_gram1068_run0.bind (run row17503Orientation.signs 7 0x403151987483954354a193814381)) = box17503_13_gram1068_run8 := by decide +kernel

private theorem box17503_13_gram1068_run : box17503_13_gram1064_right.bind (run row17503Orientation.signs 15 0x403151987483954354a19381438153a891a851a887a184a1a38184318031) = box17503_13_gram1068_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x403151987483954354a19381438153a891a851a887a184a1a38184318031 box17503_13_gram1068_run0_eq (box17503_13_gram1068_run8_eq)

private def box17503_13_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1068_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1068_left : Option (Grid 11) := box17503_13_gram1068_leftRows.map Grid.ofRows
private theorem box17503_13_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1068_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1068_left := by decide +kernel

private def box17503_13_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1068_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1068_right : Option (Grid 11) := box17503_13_gram1068_rightRows.map Grid.ofRows
private theorem box17503_13_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1068_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1068_right := by decide +kernel

private def box17503_13_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1068_left.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25151a8a081a041))).map Grid.toRows)
private def box17503_13_gram1069_run0 : Option (Grid 11) := box17503_13_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1069_run0_eq : (box17503_13_gram1068_left.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25151a8a081a041)) = box17503_13_gram1069_run0 := by decide +kernel

private def box17503_13_gram1069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1069_run0.bind (run row17503Orientation.signs 5 0x87a575a1a25121a07183))).map Grid.toRows)
private def box17503_13_gram1069_run8 : Option (Grid 11) := box17503_13_gram1069_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1069_run8_eq : (box17503_13_gram1069_run0.bind (run row17503Orientation.signs 5 0x87a575a1a25121a07183)) = box17503_13_gram1069_run8 := by decide +kernel

private theorem box17503_13_gram1069_run : box17503_13_gram1068_left.bind (run row17503Orientation.signs 13 0x87a575a1a25121a07183a25121a087a575a1a25151a8a081a041) = box17503_13_gram1069_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x87a575a1a25121a07183a25121a087a575a1a25151a8a081a041 box17503_13_gram1069_run0_eq (box17503_13_gram1069_run8_eq)

private def box17503_13_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1069_run8 0 0 8 10 (-119780104881971) false).map Grid.toRows)
private def box17503_13_gram1069_left : Option (Grid 11) := box17503_13_gram1069_leftRows.map Grid.ofRows
private theorem box17503_13_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1069_run8 0 0 8 10 (-119780104881971) false = box17503_13_gram1069_left := by decide +kernel

private def box17503_13_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1069_run8 0 0 8 10 (-119780104881971) true).map Grid.toRows)
private def box17503_13_gram1069_right : Option (Grid 11) := box17503_13_gram1069_rightRows.map Grid.ofRows
private theorem box17503_13_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1069_run8 0 0 8 10 (-119780104881971) true = box17503_13_gram1069_right := by decide +kernel

private def box17503_13_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1069_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1070_run0 : Option (Grid 11) := box17503_13_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1070_run0_eq : (box17503_13_gram1069_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0)) = box17503_13_gram1070_run0 := by decide +kernel

private def box17503_13_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1070_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram1070_run8 : Option (Grid 11) := box17503_13_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1070_run8_eq : (box17503_13_gram1070_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0)) = box17503_13_gram1070_run8 := by decide +kernel

private def box17503_13_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1070_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_13_gram1070_run16 : Option (Grid 11) := box17503_13_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1070_run16_eq : (box17503_13_gram1070_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_13_gram1070_run16 := by decide +kernel

private theorem box17503_13_gram1070_run : box17503_13_gram1069_left.bind (run row17503Orientation.signs 18 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0) = box17503_13_gram1070_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0 box17503_13_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927697a19381a2517251a94121a0 box17503_13_gram1070_run8_eq (box17503_13_gram1070_run16_eq))

def box17503_13_gram1070 : Tree 11 := .close 18 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a25121a0
private theorem box17503_13_gram1070_checked : box17503_13_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1069_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1070_run (by decide +kernel)

private def box17503_13_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1069_right.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a94121a095a853a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_13_gram1071_run0 : Option (Grid 11) := box17503_13_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1071_run0_eq : (box17503_13_gram1069_right.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a94121a095a853a851a850a887a3a381a081)) = box17503_13_gram1071_run0 := by decide +kernel

private def box17503_13_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1071_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a941))).map Grid.toRows)
private def box17503_13_gram1071_run8 : Option (Grid 11) := box17503_13_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1071_run8_eq : (box17503_13_gram1071_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a941)) = box17503_13_gram1071_run8 := by decide +kernel

private def box17503_13_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1071_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a1a251725132512130612032107296))).map Grid.toRows)
private def box17503_13_gram1071_run16 : Option (Grid 11) := box17503_13_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1071_run16_eq : (box17503_13_gram1071_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a1a251725132512130612032107296)) = box17503_13_gram1071_run16 := by decide +kernel

private def box17503_13_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1071_run16.bind (run row17503Orientation.signs 7 0x217661947183645391a265926372))).map Grid.toRows)
private def box17503_13_gram1071_run24 : Option (Grid 11) := box17503_13_gram1071_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1071_run24_eq : (box17503_13_gram1071_run16.bind (run row17503Orientation.signs 7 0x217661947183645391a265926372)) = box17503_13_gram1071_run24 := by decide +kernel

private theorem box17503_13_gram1071_run : box17503_13_gram1069_right.bind (run row17503Orientation.signs 31 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a94121a095a853a851a850a887a3a381a081) = box17503_13_gram1071_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a94121a095a853a851a850a887a3a381a081 box17503_13_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a941 box17503_13_gram1071_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x217661947183645391a26592637292a1a251725132512130612032107296 box17503_13_gram1071_run16_eq (box17503_13_gram1071_run24_eq)))

def box17503_13_gram1071 : Tree 11 := .close 31 0x217661947183645391a26592637292a1a251725132512130612032107296605297a187a175a154a192a13251a94121a095a853a851a850a887a3a381a081
private theorem box17503_13_gram1071_checked : box17503_13_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1069_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1071_run (by decide +kernel)

def box17503_13_gram1069 : Tree 11 := .split 13 0x87a575a1a25121a07183a25121a087a575a1a25151a8a081a041 8 10 (-119780104881971) box17503_13_gram1070 box17503_13_gram1071
private theorem box17503_13_gram1069_checked : box17503_13_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1068_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1069_run box17503_13_gram1069_left_eq box17503_13_gram1069_right_eq box17503_13_gram1070_checked box17503_13_gram1071_checked

private def box17503_13_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1068_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a2515198a041403195a897a154a14381a94191a8519891a4718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram1072_run0 : Option (Grid 11) := box17503_13_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1072_run0_eq : (box17503_13_gram1068_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a2515198a041403195a897a154a14381a94191a8519891a4718387a184a1a081)) = box17503_13_gram1072_run0 := by decide +kernel

private def box17503_13_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1072_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a2515198a041403195a897a154a14381))).map Grid.toRows)
private def box17503_13_gram1072_run8 : Option (Grid 11) := box17503_13_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1072_run8_eq : (box17503_13_gram1072_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a2515198a041403195a897a154a14381)) = box17503_13_gram1072_run8 := by decide +kernel

private def box17503_13_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1072_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_13_gram1072_run16 : Option (Grid 11) := box17503_13_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1072_run16_eq : (box17503_13_gram1072_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_13_gram1072_run16 := by decide +kernel

private theorem box17503_13_gram1072_run : box17503_13_gram1068_right.bind (run row17503Orientation.signs 20 0xa25121a0a25121a0a2515198a041403195a897a154a14381a94191a8519891a4718387a184a1a081) = box17503_13_gram1072_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a2515198a041403195a897a154a14381a94191a8519891a4718387a184a1a081 box17503_13_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a2515198a041403195a897a154a14381 box17503_13_gram1072_run8_eq (box17503_13_gram1072_run16_eq))

private def box17503_13_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1072_run16 0 0 8 10 (-119780104881971) false).map Grid.toRows)
private def box17503_13_gram1072_left : Option (Grid 11) := box17503_13_gram1072_leftRows.map Grid.ofRows
private theorem box17503_13_gram1072_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1072_run16 0 0 8 10 (-119780104881971) false = box17503_13_gram1072_left := by decide +kernel

private def box17503_13_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1072_run16 0 0 8 10 (-119780104881971) true).map Grid.toRows)
private def box17503_13_gram1072_right : Option (Grid 11) := box17503_13_gram1072_rightRows.map Grid.ofRows
private theorem box17503_13_gram1072_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1072_run16 0 0 8 10 (-119780104881971) true = box17503_13_gram1072_right := by decide +kernel

private def box17503_13_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1072_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a0321053a891a851a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram1073_run0 : Option (Grid 11) := box17503_13_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1073_run0_eq : (box17503_13_gram1072_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a0321053a891a851a8718387a184a1a381a081)) = box17503_13_gram1073_run0 := by decide +kernel

private def box17503_13_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1073_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a03210))).map Grid.toRows)
private def box17503_13_gram1073_run8 : Option (Grid 11) := box17503_13_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1073_run8_eq : (box17503_13_gram1073_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a03210)) = box17503_13_gram1073_run8 := by decide +kernel

private def box17503_13_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1073_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a1))).map Grid.toRows)
private def box17503_13_gram1073_run16 : Option (Grid 11) := box17503_13_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1073_run16_eq : (box17503_13_gram1073_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a1)) = box17503_13_gram1073_run16 := by decide +kernel

private def box17503_13_gram1073_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1073_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351))).map Grid.toRows)
private def box17503_13_gram1073_run24 : Option (Grid 11) := box17503_13_gram1073_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1073_run24_eq : (box17503_13_gram1073_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824397a1725121a032104276718342534351)) = box17503_13_gram1073_run24 := by decide +kernel

private def box17503_13_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1073_run24.bind (run row17503Orientation.signs 6 0x312032a921a99276a2858243))).map Grid.toRows)
private def box17503_13_gram1073_run32 : Option (Grid 11) := box17503_13_gram1073_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1073_run32_eq : (box17503_13_gram1073_run24.bind (run row17503Orientation.signs 6 0x312032a921a99276a2858243)) = box17503_13_gram1073_run32 := by decide +kernel

private theorem box17503_13_gram1073_run : box17503_13_gram1072_left.bind (run row17503Orientation.signs 38 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a0321053a891a851a8718387a184a1a381a081) = box17503_13_gram1073_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a0321053a891a851a8718387a184a1a381a081 box17503_13_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a03210 box17503_13_gram1073_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a1 box17503_13_gram1073_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a99276a285824397a1725121a032104276718342534351 box17503_13_gram1073_run24_eq (box17503_13_gram1073_run32_eq))))

def box17503_13_gram1073 : Tree 11 := .close 38 0x312032a921a99276a285824397a1725121a032104276718342534351725164a9729687a597a175a174a154a192a142a19381a2514251a94121a0321053a891a851a8718387a184a1a381a081
private theorem box17503_13_gram1073_checked : box17503_13_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1072_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1073_run (by decide +kernel)

private def box17503_13_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1072_right.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a053a851a887a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1074_run0 : Option (Grid 11) := box17503_13_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1074_run0_eq : (box17503_13_gram1072_right.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a053a851a887a384a1a381a081a25121a0)) = box17503_13_gram1074_run0 := by decide +kernel

private def box17503_13_gram1074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1074_run0.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a0))).map Grid.toRows)
private def box17503_13_gram1074_run8 : Option (Grid 11) := box17503_13_gram1074_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1074_run8_eq : (box17503_13_gram1074_run0.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a0)) = box17503_13_gram1074_run8 := by decide +kernel

private def box17503_13_gram1074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1074_run8.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5))).map Grid.toRows)
private def box17503_13_gram1074_run16 : Option (Grid 11) := box17503_13_gram1074_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1074_run16_eq : (box17503_13_gram1074_run8.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5)) = box17503_13_gram1074_run16 := by decide +kernel

private def box17503_13_gram1074_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1074_run16.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1))).map Grid.toRows)
private def box17503_13_gram1074_run24 : Option (Grid 11) := box17503_13_gram1074_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1074_run24_eq : (box17503_13_gram1074_run16.bind (run row17503Orientation.signs 8 0x217661947183645365926372615287a192a1)) = box17503_13_gram1074_run24 := by decide +kernel

private def box17503_13_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1074_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_13_gram1074_run32 : Option (Grid 11) := box17503_13_gram1074_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1074_run32_eq : (box17503_13_gram1074_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_13_gram1074_run32 := by decide +kernel

private theorem box17503_13_gram1074_run : box17503_13_gram1072_right.bind (run row17503Orientation.signs 33 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a053a851a887a384a1a381a081a25121a0) = box17503_13_gram1074_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a053a851a887a384a1a381a081a25121a0 box17503_13_gram1074_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a0 box17503_13_gram1074_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5 box17503_13_gram1074_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x217661947183645365926372615287a192a1 box17503_13_gram1074_run24_eq (box17503_13_gram1074_run32_eq))))

def box17503_13_gram1074 : Tree 11 := .close 33 0x217661947183645365926372615287a192a1a251725132512130321095a8729687a5718375a154a192a14381a251325121a053a851a887a384a1a381a081a25121a0
private theorem box17503_13_gram1074_checked : box17503_13_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1072_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1074_run (by decide +kernel)

def box17503_13_gram1072 : Tree 11 := .split 20 0xa25121a0a25121a0a2515198a041403195a897a154a14381a94191a8519891a4718387a184a1a081 8 10 (-119780104881971) box17503_13_gram1073 box17503_13_gram1074
private theorem box17503_13_gram1072_checked : box17503_13_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1068_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1072_run box17503_13_gram1072_left_eq box17503_13_gram1072_right_eq box17503_13_gram1073_checked box17503_13_gram1074_checked

def box17503_13_gram1068 : Tree 11 := .split 15 0x403151987483954354a19381438153a891a851a887a184a1a38184318031 1 10 (107402298732381) box17503_13_gram1069 box17503_13_gram1072
private theorem box17503_13_gram1068_checked : box17503_13_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1064_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1068_run box17503_13_gram1068_left_eq box17503_13_gram1068_right_eq box17503_13_gram1069_checked box17503_13_gram1072_checked

def box17503_13_gram1064 : Tree 11 := .split 0 0x0 1 8 (164169362333132) box17503_13_gram1065 box17503_13_gram1068
private theorem box17503_13_gram1064_checked : box17503_13_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1063_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1064_run box17503_13_gram1064_left_eq box17503_13_gram1064_right_eq box17503_13_gram1065_checked box17503_13_gram1068_checked

private def box17503_13_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1063_right.bind (run row17503Orientation.signs 5 0x903191a891a451a487a1))).map Grid.toRows)
private def box17503_13_gram1075_run0 : Option (Grid 11) := box17503_13_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1075_run0_eq : (box17503_13_gram1063_right.bind (run row17503Orientation.signs 5 0x903191a891a451a487a1)) = box17503_13_gram1075_run0 := by decide +kernel

private theorem box17503_13_gram1075_run : box17503_13_gram1063_right.bind (run row17503Orientation.signs 5 0x903191a891a451a487a1) = box17503_13_gram1075_run0 :=
  box17503_13_gram1075_run0_eq

private def box17503_13_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1075_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1075_left : Option (Grid 11) := box17503_13_gram1075_leftRows.map Grid.ofRows
private theorem box17503_13_gram1075_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1075_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1075_left := by decide +kernel

private def box17503_13_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1075_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1075_right : Option (Grid 11) := box17503_13_gram1075_rightRows.map Grid.ofRows
private theorem box17503_13_gram1075_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1075_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1075_right := by decide +kernel

private def box17503_13_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1075_left.bind (run row17503Orientation.signs 8 0x51a85198954354a1438153a851a8718384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram1076_run0 : Option (Grid 11) := box17503_13_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1076_run0_eq : (box17503_13_gram1075_left.bind (run row17503Orientation.signs 8 0x51a85198954354a1438153a851a8718384a1a38193818031)) = box17503_13_gram1076_run0 := by decide +kernel

private def box17503_13_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1076_run0.bind (run row17503Orientation.signs 4 0x51a85198954354a1))).map Grid.toRows)
private def box17503_13_gram1076_run8 : Option (Grid 11) := box17503_13_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1076_run8_eq : (box17503_13_gram1076_run0.bind (run row17503Orientation.signs 4 0x51a85198954354a1)) = box17503_13_gram1076_run8 := by decide +kernel

private theorem box17503_13_gram1076_run : box17503_13_gram1075_left.bind (run row17503Orientation.signs 12 0x51a85198954354a1438153a851a8718384a1a38193818031) = box17503_13_gram1076_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a85198954354a1438153a851a8718384a1a38193818031 box17503_13_gram1076_run0_eq (box17503_13_gram1076_run8_eq)

private def box17503_13_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1076_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1076_left : Option (Grid 11) := box17503_13_gram1076_leftRows.map Grid.ofRows
private theorem box17503_13_gram1076_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1076_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1076_left := by decide +kernel

private def box17503_13_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1076_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1076_right : Option (Grid 11) := box17503_13_gram1076_rightRows.map Grid.ofRows
private theorem box17503_13_gram1076_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1076_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1076_right := by decide +kernel

private def box17503_13_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1076_left.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a25121a053a851a8a381a081a251a941a031))).map Grid.toRows)
private def box17503_13_gram1077_run0 : Option (Grid 11) := box17503_13_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1077_run0_eq : (box17503_13_gram1076_left.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a25121a053a851a8a381a081a251a941a031)) = box17503_13_gram1077_run0 := by decide +kernel

private def box17503_13_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1077_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a251))).map Grid.toRows)
private def box17503_13_gram1077_run8 : Option (Grid 11) := box17503_13_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1077_run8_eq : (box17503_13_gram1077_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a251)) = box17503_13_gram1077_run8 := by decide +kernel

private def box17503_13_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1077_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1))).map Grid.toRows)
private def box17503_13_gram1077_run16 : Option (Grid 11) := box17503_13_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1077_run16_eq : (box17503_13_gram1077_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1)) = box17503_13_gram1077_run16 := by decide +kernel

private def box17503_13_gram1077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1077_run16.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271))).map Grid.toRows)
private def box17503_13_gram1077_run24 : Option (Grid 11) := box17503_13_gram1077_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1077_run24_eq : (box17503_13_gram1077_run16.bind (run row17503Orientation.signs 8 0x9352953292a19381321032a921a992769172976297a1a271)) = box17503_13_gram1077_run24 := by decide +kernel

private def box17503_13_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1077_run24.bind (run row17503Orientation.signs 4 0x9352953292a19381))).map Grid.toRows)
private def box17503_13_gram1077_run32 : Option (Grid 11) := box17503_13_gram1077_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1077_run32_eq : (box17503_13_gram1077_run24.bind (run row17503Orientation.signs 4 0x9352953292a19381)) = box17503_13_gram1077_run32 := by decide +kernel

private theorem box17503_13_gram1077_run : box17503_13_gram1076_left.bind (run row17503Orientation.signs 36 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a25121a053a851a8a381a081a251a941a031) = box17503_13_gram1077_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a25121a053a851a8a381a081a251a941a031 box17503_13_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a251 box17503_13_gram1077_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1 box17503_13_gram1077_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9352953292a19381321032a921a992769172976297a1a271 box17503_13_gram1077_run24_eq (box17503_13_gram1077_run32_eq))))

def box17503_13_gram1077 : Tree 11 := .close 36 0x9352953292a19381321032a921a992769172976297a1a271a251725121a072969276718397a192a1a251725121a087a5954375a154a1a25121a053a851a8a381a081a251a941a031
private theorem box17503_13_gram1077_checked : box17503_13_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1076_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1077_run (by decide +kernel)

private def box17503_13_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1076_right.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a47183954387a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1078_run0 : Option (Grid 11) := box17503_13_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run0_eq : (box17503_13_gram1076_right.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a47183954387a184a154a140a1a381a081)) = box17503_13_gram1078_run0 := by decide +kernel

private def box17503_13_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1078_run0.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a4))).map Grid.toRows)
private def box17503_13_gram1078_run8 : Option (Grid 11) := box17503_13_gram1078_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run8_eq : (box17503_13_gram1078_run0.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a4)) = box17503_13_gram1078_run8 := by decide +kernel

private def box17503_13_gram1078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1078_run8.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a143819081))).map Grid.toRows)
private def box17503_13_gram1078_run16 : Option (Grid 11) := box17503_13_gram1078_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run16_eq : (box17503_13_gram1078_run8.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a143819081)) = box17503_13_gram1078_run16 := by decide +kernel

private def box17503_13_gram1078_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1078_run16.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a251))).map Grid.toRows)
private def box17503_13_gram1078_run24 : Option (Grid 11) := box17503_13_gram1078_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run24_eq : (box17503_13_gram1078_run16.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a251)) = box17503_13_gram1078_run24 := by decide +kernel

private def box17503_13_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1078_run24.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571))).map Grid.toRows)
private def box17503_13_gram1078_run32 : Option (Grid 11) := box17503_13_gram1078_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run32_eq : (box17503_13_gram1078_run24.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571)) = box17503_13_gram1078_run32 := by decide +kernel

private def box17503_13_gram1078_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1078_run32.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a064806120))).map Grid.toRows)
private def box17503_13_gram1078_run40 : Option (Grid 11) := box17503_13_gram1078_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run40_eq : (box17503_13_gram1078_run32.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a1657164806120619460528671657121a064806120)) = box17503_13_gram1078_run40 := by decide +kernel

private def box17503_13_gram1078_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1078_run40.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a165716480))).map Grid.toRows)
private def box17503_13_gram1078_run48 : Option (Grid 11) := box17503_13_gram1078_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run48_eq : (box17503_13_gram1078_run40.bind (run row17503Orientation.signs 8 0x864086306310409690766194605297a165716480)) = box17503_13_gram1078_run48 := by decide +kernel

private def box17503_13_gram1078_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1078_run48.bind (run row17503Orientation.signs 2 0x86408630))).map Grid.toRows)
private def box17503_13_gram1078_run56 : Option (Grid 11) := box17503_13_gram1078_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1078_run56_eq : (box17503_13_gram1078_run48.bind (run row17503Orientation.signs 2 0x86408630)) = box17503_13_gram1078_run56 := by decide +kernel

private theorem box17503_13_gram1078_run : box17503_13_gram1076_right.bind (run row17503Orientation.signs 58 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a47183954387a184a154a140a1a381a081) = box17503_13_gram1078_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a47183954387a184a154a140a1a381a081 box17503_13_gram1078_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a4 box17503_13_gram1078_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a143819081 box17503_13_gram1078_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a251 box17503_13_gram1078_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571 box17503_13_gram1078_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x864086306310409690766194605297a1657164806120619460528671657121a064806120 box17503_13_gram1078_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x864086306310409690766194605297a165716480 box17503_13_gram1078_run48_eq (box17503_13_gram1078_run56_eq)))))))

def box17503_13_gram1078 : Tree 11 := .close 58 0x864086306310409690766194605297a1657164806120619460528671657121a0648061205043605275a154a170a1978186716571a25121a061205198619471836052a25164a995a887a5504375a154a1438190814081a941a03153a891a851a8519891a47183954387a184a154a140a1a381a081
private theorem box17503_13_gram1078_checked : box17503_13_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1076_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1078_run (by decide +kernel)

def box17503_13_gram1076 : Tree 11 := .split 12 0x51a85198954354a1438153a851a8718384a1a38193818031 1 10 (119780104881968) box17503_13_gram1077 box17503_13_gram1078
private theorem box17503_13_gram1076_checked : box17503_13_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1075_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1076_run box17503_13_gram1076_left_eq box17503_13_gram1076_right_eq box17503_13_gram1077_checked box17503_13_gram1078_checked

private def box17503_13_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1075_right.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a8718387a184a140a1a381a081908184318031))).map Grid.toRows)
private def box17503_13_gram1079_run0 : Option (Grid 11) := box17503_13_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run0_eq : (box17503_13_gram1075_right.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a8718387a184a140a1a381a081908184318031)) = box17503_13_gram1079_run0 := by decide +kernel

private def box17503_13_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run0.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a87183))).map Grid.toRows)
private def box17503_13_gram1079_run8 : Option (Grid 11) := box17503_13_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run8_eq : (box17503_13_gram1079_run0.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a87183)) = box17503_13_gram1079_run8 := by decide +kernel

private def box17503_13_gram1079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run8.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a1))).map Grid.toRows)
private def box17503_13_gram1079_run16 : Option (Grid 11) := box17503_13_gram1079_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run16_eq : (box17503_13_gram1079_run8.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a1)) = box17503_13_gram1079_run16 := by decide +kernel

private def box17503_13_gram1079_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run16.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1))).map Grid.toRows)
private def box17503_13_gram1079_run24 : Option (Grid 11) := box17503_13_gram1079_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run24_eq : (box17503_13_gram1079_run16.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1)) = box17503_13_gram1079_run24 := by decide +kernel

private def box17503_13_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run24.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a1))).map Grid.toRows)
private def box17503_13_gram1079_run32 : Option (Grid 11) := box17503_13_gram1079_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run32_eq : (box17503_13_gram1079_run24.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a1)) = box17503_13_gram1079_run32 := by decide +kernel

private def box17503_13_gram1079_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run32.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571))).map Grid.toRows)
private def box17503_13_gram1079_run40 : Option (Grid 11) := box17503_13_gram1079_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run40_eq : (box17503_13_gram1079_run32.bind (run row17503Orientation.signs 8 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571)) = box17503_13_gram1079_run40 := by decide +kernel

private def box17503_13_gram1079_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run40.bind (run row17503Orientation.signs 8 0x504350624381608140816571869084608630613063109076619460846052867165716480638061206194))).map Grid.toRows)
private def box17503_13_gram1079_run48 : Option (Grid 11) := box17503_13_gram1079_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run48_eq : (box17503_13_gram1079_run40.bind (run row17503Orientation.signs 8 0x504350624381608140816571869084608630613063109076619460846052867165716480638061206194)) = box17503_13_gram1079_run48 := by decide +kernel

private def box17503_13_gram1079_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run48.bind (run row17503Orientation.signs 8 0x5043506243816081408165718690846086306130631090766194))).map Grid.toRows)
private def box17503_13_gram1079_run56 : Option (Grid 11) := box17503_13_gram1079_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run56_eq : (box17503_13_gram1079_run48.bind (run row17503Orientation.signs 8 0x5043506243816081408165718690846086306130631090766194)) = box17503_13_gram1079_run56 := by decide +kernel

private def box17503_13_gram1079_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1079_run56.bind (run row17503Orientation.signs 5 0x50435062438160814081))).map Grid.toRows)
private def box17503_13_gram1079_run64 : Option (Grid 11) := box17503_13_gram1079_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1079_run64_eq : (box17503_13_gram1079_run56.bind (run row17503Orientation.signs 5 0x50435062438160814081)) = box17503_13_gram1079_run64 := by decide +kernel

private theorem box17503_13_gram1079_run : box17503_13_gram1075_right.bind (run row17503Orientation.signs 69 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a8718387a184a140a1a381a081908184318031) = box17503_13_gram1079_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a8718387a184a140a1a381a081908184318031 box17503_13_gram1079_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a87183 box17503_13_gram1079_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a1 box17503_13_gram1079_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1 box17503_13_gram1079_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a1 box17503_13_gram1079_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571 box17503_13_gram1079_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x504350624381608140816571869084608630613063109076619460846052867165716480638061206194 box17503_13_gram1079_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x5043506243816081408165718690846086306130631090766194 box17503_13_gram1079_run56_eq (box17503_13_gram1079_run64_eq))))))))

def box17503_13_gram1079 : Tree 11 := .close 69 0x50435062438160814081657186908460863061306310907661946084605286716571648063806120619460526571648061206194605286716571648061946052657164805043605275a154a18671657151986194504375a154a1403164a995a85198954397a154a170a193814381a94153a891a861a851a8718387a184a140a1a381a081908184318031
private theorem box17503_13_gram1079_checked : box17503_13_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1075_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1079_run (by decide +kernel)

def box17503_13_gram1075 : Tree 11 := .split 5 0x903191a891a451a487a1 1 8 (164169362333132) box17503_13_gram1076 box17503_13_gram1079
private theorem box17503_13_gram1075_checked : box17503_13_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1063_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1075_run box17503_13_gram1075_left_eq box17503_13_gram1075_right_eq box17503_13_gram1076_checked box17503_13_gram1079_checked

def box17503_13_gram1063 : Tree 11 := .split 2 0x938191a8 1 10 (113591201807175) box17503_13_gram1064 box17503_13_gram1075
theorem box17503_13_gram1063_checked : box17503_13_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1062_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1063_run box17503_13_gram1063_left_eq box17503_13_gram1063_right_eq box17503_13_gram1064_checked box17503_13_gram1075_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
