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
private theorem box17503_13_gram398_run : box17503_13_gram397_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram397_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram397_left

private def box17503_13_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram397_left 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram398_left : Option (Grid 11) := box17503_13_gram398_leftRows.map Grid.ofRows
private theorem box17503_13_gram398_left_eq : splitChild? row17503Orientation.signs box17503_13_gram397_left 0 0 1 10 (88835589508000) false = box17503_13_gram398_left := by decide +kernel

private def box17503_13_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram397_left 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram398_right : Option (Grid 11) := box17503_13_gram398_rightRows.map Grid.ofRows
private theorem box17503_13_gram398_right_eq : splitChild? row17503Orientation.signs box17503_13_gram397_left 0 0 1 10 (88835589508000) true = box17503_13_gram398_right := by decide +kernel

private def box17503_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram398_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_13_gram399_run0 : Option (Grid 11) := box17503_13_gram399_run0Rows.map Grid.ofRows
private theorem box17503_13_gram399_run0_eq : (box17503_13_gram398_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_13_gram399_run0 := by decide +kernel

private theorem box17503_13_gram399_run : box17503_13_gram398_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_13_gram399_run0 :=
  box17503_13_gram399_run0_eq

private def box17503_13_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram399_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram399_left : Option (Grid 11) := box17503_13_gram399_leftRows.map Grid.ofRows
private theorem box17503_13_gram399_left_eq : splitChild? row17503Orientation.signs box17503_13_gram399_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram399_left := by decide +kernel

private def box17503_13_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram399_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram399_right : Option (Grid 11) := box17503_13_gram399_rightRows.map Grid.ofRows
private theorem box17503_13_gram399_right_eq : splitChild? row17503Orientation.signs box17503_13_gram399_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram399_right := by decide +kernel

private def box17503_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram399_left.bind (run row17503Orientation.signs 8 0xa04140314381a941904195a891a882a5a28584a1))).map Grid.toRows)
private def box17503_13_gram400_run0 : Option (Grid 11) := box17503_13_gram400_run0Rows.map Grid.ofRows
private theorem box17503_13_gram400_run0_eq : (box17503_13_gram399_left.bind (run row17503Orientation.signs 8 0xa04140314381a941904195a891a882a5a28584a1)) = box17503_13_gram400_run0 := by decide +kernel

private def box17503_13_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram400_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_13_gram400_run8 : Option (Grid 11) := box17503_13_gram400_run8Rows.map Grid.ofRows
private theorem box17503_13_gram400_run8_eq : (box17503_13_gram400_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_13_gram400_run8 := by decide +kernel

private theorem box17503_13_gram400_run : box17503_13_gram399_left.bind (run row17503Orientation.signs 10 0xa04140314381a941904195a891a882a5a28584a1) = box17503_13_gram400_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140314381a941904195a891a882a5a28584a1 box17503_13_gram400_run0_eq (box17503_13_gram400_run8_eq)

private def box17503_13_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram400_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram400_left : Option (Grid 11) := box17503_13_gram400_leftRows.map Grid.ofRows
private theorem box17503_13_gram400_left_eq : splitChild? row17503Orientation.signs box17503_13_gram400_run8 0 0 1 8 (164169362333132) false = box17503_13_gram400_left := by decide +kernel

private def box17503_13_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram400_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram400_right : Option (Grid 11) := box17503_13_gram400_rightRows.map Grid.ofRows
private theorem box17503_13_gram400_right_eq : splitChild? row17503Orientation.signs box17503_13_gram400_run8 0 0 1 8 (164169362333132) true = box17503_13_gram400_right := by decide +kernel

private def box17503_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram400_left.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031))).map Grid.toRows)
private def box17503_13_gram401_run0 : Option (Grid 11) := box17503_13_gram401_run0Rows.map Grid.ofRows
private theorem box17503_13_gram401_run0_eq : (box17503_13_gram400_left.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031)) = box17503_13_gram401_run0 := by decide +kernel

private def box17503_13_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram401_run0.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8))).map Grid.toRows)
private def box17503_13_gram401_run8 : Option (Grid 11) := box17503_13_gram401_run8Rows.map Grid.ofRows
private theorem box17503_13_gram401_run8_eq : (box17503_13_gram401_run0.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8)) = box17503_13_gram401_run8 := by decide +kernel

private def box17503_13_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram401_run8.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a1))).map Grid.toRows)
private def box17503_13_gram401_run16 : Option (Grid 11) := box17503_13_gram401_run16Rows.map Grid.ofRows
private theorem box17503_13_gram401_run16_eq : (box17503_13_gram401_run8.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a1)) = box17503_13_gram401_run16 := by decide +kernel

private def box17503_13_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram401_run16.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231))).map Grid.toRows)
private def box17503_13_gram401_run24 : Option (Grid 11) := box17503_13_gram401_run24Rows.map Grid.ofRows
private theorem box17503_13_gram401_run24_eq : (box17503_13_gram401_run16.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231)) = box17503_13_gram401_run24 := by decide +kernel

private def box17503_13_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram401_run24.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5))).map Grid.toRows)
private def box17503_13_gram401_run32 : Option (Grid 11) := box17503_13_gram401_run32Rows.map Grid.ofRows
private theorem box17503_13_gram401_run32_eq : (box17503_13_gram401_run24.bind (run row17503Orientation.signs 8 0x9280821021a982a721a77296927687a5)) = box17503_13_gram401_run32 := by decide +kernel

private theorem box17503_13_gram401_run : box17503_13_gram400_left.bind (run row17503Orientation.signs 40 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031) = box17503_13_gram401_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031 box17503_13_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8 box17503_13_gram401_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a1 box17503_13_gram401_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231 box17503_13_gram401_run24_eq (box17503_13_gram401_run32_eq))))

def box17503_13_gram401 : Tree 11 := .close 40 0x9280821021a982a721a77296927687a5a28590a2905287a192a1a25172518231752121a032107296927687a5a28597a175a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031
private theorem box17503_13_gram401_checked : box17503_13_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram400_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram401_run (by decide +kernel)

private def box17503_13_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram400_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a851a8718387a184a14381a08184318031))).map Grid.toRows)
private def box17503_13_gram402_run0 : Option (Grid 11) := box17503_13_gram402_run0Rows.map Grid.ofRows
private theorem box17503_13_gram402_run0_eq : (box17503_13_gram400_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a851a8718387a184a14381a08184318031)) = box17503_13_gram402_run0 := by decide +kernel

private def box17503_13_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram402_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a8))).map Grid.toRows)
private def box17503_13_gram402_run8 : Option (Grid 11) := box17503_13_gram402_run8Rows.map Grid.ofRows
private theorem box17503_13_gram402_run8_eq : (box17503_13_gram402_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a8)) = box17503_13_gram402_run8 := by decide +kernel

private def box17503_13_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram402_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a8))).map Grid.toRows)
private def box17503_13_gram402_run16 : Option (Grid 11) := box17503_13_gram402_run16Rows.map Grid.ofRows
private theorem box17503_13_gram402_run16_eq : (box17503_13_gram402_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a8)) = box17503_13_gram402_run16 := by decide +kernel

private def box17503_13_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram402_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_13_gram402_run24 : Option (Grid 11) := box17503_13_gram402_run24Rows.map Grid.ofRows
private theorem box17503_13_gram402_run24_eq : (box17503_13_gram402_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198)) = box17503_13_gram402_run24 := by decide +kernel

private def box17503_13_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram402_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_13_gram402_run32 : Option (Grid 11) := box17503_13_gram402_run32Rows.map Grid.ofRows
private theorem box17503_13_gram402_run32_eq : (box17503_13_gram402_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151989543)) = box17503_13_gram402_run32 := by decide +kernel

private def box17503_13_gram402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram402_run32.bind (run row17503Orientation.signs 3 0x5198954354a1))).map Grid.toRows)
private def box17503_13_gram402_run40 : Option (Grid 11) := box17503_13_gram402_run40Rows.map Grid.ofRows
private theorem box17503_13_gram402_run40_eq : (box17503_13_gram402_run32.bind (run row17503Orientation.signs 3 0x5198954354a1)) = box17503_13_gram402_run40 := by decide +kernel

private theorem box17503_13_gram402_run : box17503_13_gram400_right.bind (run row17503Orientation.signs 43 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a851a8718387a184a14381a08184318031) = box17503_13_gram402_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a851a8718387a184a14381a08184318031 box17503_13_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a8 box17503_13_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a8 box17503_13_gram402_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198 box17503_13_gram402_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x5198954354a15198954354a15198954354a151989543 box17503_13_gram402_run32_eq (box17503_13_gram402_run40_eq)))))

private def box17503_13_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram402_run40 0 0 1 10 (82646686433206) false).map Grid.toRows)
private def box17503_13_gram402_left : Option (Grid 11) := box17503_13_gram402_leftRows.map Grid.ofRows
private theorem box17503_13_gram402_left_eq : splitChild? row17503Orientation.signs box17503_13_gram402_run40 0 0 1 10 (82646686433206) false = box17503_13_gram402_left := by decide +kernel

private def box17503_13_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram402_run40 0 0 1 10 (82646686433206) true).map Grid.toRows)
private def box17503_13_gram402_right : Option (Grid 11) := box17503_13_gram402_rightRows.map Grid.ofRows
private theorem box17503_13_gram402_right_eq : splitChild? row17503Orientation.signs box17503_13_gram402_run40 0 0 1 10 (82646686433206) true = box17503_13_gram402_right := by decide +kernel

private def box17503_13_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram402_left.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a184a154a140a1a381a251a941a04121a0))).map Grid.toRows)
private def box17503_13_gram403_run0 : Option (Grid 11) := box17503_13_gram403_run0Rows.map Grid.ofRows
private theorem box17503_13_gram403_run0_eq : (box17503_13_gram402_left.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a184a154a140a1a381a251a941a04121a0)) = box17503_13_gram403_run0 := by decide +kernel

private def box17503_13_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram403_run0.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a1))).map Grid.toRows)
private def box17503_13_gram403_run8 : Option (Grid 11) := box17503_13_gram403_run8Rows.map Grid.ofRows
private theorem box17503_13_gram403_run8_eq : (box17503_13_gram403_run0.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a1)) = box17503_13_gram403_run8 := by decide +kernel

private def box17503_13_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram403_run8.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a251))).map Grid.toRows)
private def box17503_13_gram403_run16 : Option (Grid 11) := box17503_13_gram403_run16Rows.map Grid.ofRows
private theorem box17503_13_gram403_run16_eq : (box17503_13_gram403_run8.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a251)) = box17503_13_gram403_run16 := by decide +kernel

private def box17503_13_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram403_run16.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243))).map Grid.toRows)
private def box17503_13_gram403_run24 : Option (Grid 11) := box17503_13_gram403_run24Rows.map Grid.ofRows
private theorem box17503_13_gram403_run24_eq : (box17503_13_gram403_run16.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243)) = box17503_13_gram403_run24 := by decide +kernel

private def box17503_13_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram403_run24.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210))).map Grid.toRows)
private def box17503_13_gram403_run32 : Option (Grid 11) := box17503_13_gram403_run32Rows.map Grid.ofRows
private theorem box17503_13_gram403_run32_eq : (box17503_13_gram403_run24.bind (run row17503Orientation.signs 8 0x7152513275a172a1a25121a05120a210)) = box17503_13_gram403_run32 := by decide +kernel

private theorem box17503_13_gram403_run : box17503_13_gram402_left.bind (run row17503Orientation.signs 40 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a184a154a140a1a381a251a941a04121a0) = box17503_13_gram403_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a184a154a140a1a381a251a941a04121a0 box17503_13_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a1 box17503_13_gram403_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a251 box17503_13_gram403_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243 box17503_13_gram403_run24_eq (box17503_13_gram403_run32_eq))))

def box17503_13_gram403 : Tree 11 := .close 40 0x7152513275a172a1a25121a05120a210321021a972969276a285718387538243504375a154a192a172a142a14381a25142a021a0321053a851a85198954397a184a154a140a1a381a251a941a04121a0
private theorem box17503_13_gram403_checked : box17503_13_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram403_run (by decide +kernel)

private def box17503_13_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram402_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851a851987183954387a184a154a1a081))).map Grid.toRows)
private def box17503_13_gram404_run0 : Option (Grid 11) := box17503_13_gram404_run0Rows.map Grid.ofRows
private theorem box17503_13_gram404_run0_eq : (box17503_13_gram402_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851a851987183954387a184a154a1a081)) = box17503_13_gram404_run0 := by decide +kernel

private def box17503_13_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram404_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a8))).map Grid.toRows)
private def box17503_13_gram404_run8 : Option (Grid 11) := box17503_13_gram404_run8Rows.map Grid.ofRows
private theorem box17503_13_gram404_run8_eq : (box17503_13_gram404_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a8)) = box17503_13_gram404_run8 := by decide +kernel

private def box17503_13_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram404_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a1))).map Grid.toRows)
private def box17503_13_gram404_run16 : Option (Grid 11) := box17503_13_gram404_run16Rows.map Grid.ofRows
private theorem box17503_13_gram404_run16_eq : (box17503_13_gram404_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a1)) = box17503_13_gram404_run16 := by decide +kernel

private def box17503_13_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram404_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1))).map Grid.toRows)
private def box17503_13_gram404_run24 : Option (Grid 11) := box17503_13_gram404_run24Rows.map Grid.ofRows
private theorem box17503_13_gram404_run24_eq : (box17503_13_gram404_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1)) = box17503_13_gram404_run24 := by decide +kernel

private theorem box17503_13_gram404_run : box17503_13_gram402_right.bind (run row17503Orientation.signs 32 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851a851987183954387a184a154a1a081) = box17503_13_gram404_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851a851987183954387a184a154a1a081 box17503_13_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a8 box17503_13_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a1 box17503_13_gram404_run16_eq (box17503_13_gram404_run24_eq)))

def box17503_13_gram404 : Tree 11 := .close 32 0x219821a77296927682a5a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851a851987183954387a184a154a1a081
private theorem box17503_13_gram404_checked : box17503_13_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram404_run (by decide +kernel)

def box17503_13_gram402 : Tree 11 := .split 43 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543321054a1a041403121a0512053a850a8a38193814381a341a041403191a851a8718387a184a14381a08184318031 1 10 (82646686433206) box17503_13_gram403 box17503_13_gram404
private theorem box17503_13_gram402_checked : box17503_13_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram400_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram402_run box17503_13_gram402_left_eq box17503_13_gram402_right_eq box17503_13_gram403_checked box17503_13_gram404_checked

def box17503_13_gram400 : Tree 11 := .split 10 0xa04140314381a941904195a891a882a5a28584a1 1 8 (164169362333132) box17503_13_gram401 box17503_13_gram402
private theorem box17503_13_gram400_checked : box17503_13_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram399_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram400_run box17503_13_gram400_left_eq box17503_13_gram400_right_eq box17503_13_gram401_checked box17503_13_gram402_checked

private def box17503_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram399_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_13_gram405_run0 : Option (Grid 11) := box17503_13_gram405_run0Rows.map Grid.ofRows
private theorem box17503_13_gram405_run0_eq : (box17503_13_gram399_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_13_gram405_run0 := by decide +kernel

private theorem box17503_13_gram405_run : box17503_13_gram399_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_13_gram405_run0 :=
  box17503_13_gram405_run0_eq

private def box17503_13_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram405_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram405_left : Option (Grid 11) := box17503_13_gram405_leftRows.map Grid.ofRows
private theorem box17503_13_gram405_left_eq : splitChild? row17503Orientation.signs box17503_13_gram405_run0 0 0 1 8 (164169362333132) false = box17503_13_gram405_left := by decide +kernel

private def box17503_13_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram405_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram405_right : Option (Grid 11) := box17503_13_gram405_rightRows.map Grid.ofRows
private theorem box17503_13_gram405_right_eq : splitChild? row17503Orientation.signs box17503_13_gram405_run0 0 0 1 8 (164169362333132) true = box17503_13_gram405_right := by decide +kernel

private def box17503_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram405_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a9419041512050a8918484a1a08140818031))).map Grid.toRows)
private def box17503_13_gram406_run0 : Option (Grid 11) := box17503_13_gram406_run0Rows.map Grid.ofRows
private theorem box17503_13_gram406_run0_eq : (box17503_13_gram405_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a9419041512050a8918484a1a08140818031)) = box17503_13_gram406_run0 := by decide +kernel

private def box17503_13_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram406_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a941))).map Grid.toRows)
private def box17503_13_gram406_run8 : Option (Grid 11) := box17503_13_gram406_run8Rows.map Grid.ofRows
private theorem box17503_13_gram406_run8_eq : (box17503_13_gram406_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a941)) = box17503_13_gram406_run8 := by decide +kernel

private def box17503_13_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram406_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a1))).map Grid.toRows)
private def box17503_13_gram406_run16 : Option (Grid 11) := box17503_13_gram406_run16Rows.map Grid.ofRows
private theorem box17503_13_gram406_run16_eq : (box17503_13_gram406_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a1)) = box17503_13_gram406_run16 := by decide +kernel

private theorem box17503_13_gram406_run : box17503_13_gram405_left.bind (run row17503Orientation.signs 24 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a9419041512050a8918484a1a08140818031) = box17503_13_gram406_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a9419041512050a8918484a1a08140818031 box17503_13_gram406_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a941 box17503_13_gram406_run8_eq (box17503_13_gram406_run16_eq))

def box17503_13_gram406 : Tree 11 := .close 24 0xa21021a99276a285725182a021a097a175a1a251a980215051a8908490a1a9419041512050a8918484a1a08140818031
private theorem box17503_13_gram406_checked : box17503_13_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram405_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram406_run (by decide +kernel)

private def box17503_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram405_right.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941904121a0512091a850a884a1a0818031))).map Grid.toRows)
private def box17503_13_gram407_run0 : Option (Grid 11) := box17503_13_gram407_run0Rows.map Grid.ofRows
private theorem box17503_13_gram407_run0_eq : (box17503_13_gram405_right.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941904121a0512091a850a884a1a0818031)) = box17503_13_gram407_run0 := by decide +kernel

private def box17503_13_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram407_run0.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941))).map Grid.toRows)
private def box17503_13_gram407_run8 : Option (Grid 11) := box17503_13_gram407_run8Rows.map Grid.ofRows
private theorem box17503_13_gram407_run8_eq : (box17503_13_gram407_run0.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941)) = box17503_13_gram407_run8 := by decide +kernel

private def box17503_13_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram407_run8.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a2517251))).map Grid.toRows)
private def box17503_13_gram407_run16 : Option (Grid 11) := box17503_13_gram407_run16Rows.map Grid.ofRows
private theorem box17503_13_gram407_run16_eq : (box17503_13_gram407_run8.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a2517251)) = box17503_13_gram407_run16 := by decide +kernel

private def box17503_13_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram407_run16.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a251))).map Grid.toRows)
private def box17503_13_gram407_run24 : Option (Grid 11) := box17503_13_gram407_run24Rows.map Grid.ofRows
private theorem box17503_13_gram407_run24_eq : (box17503_13_gram407_run16.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a251)) = box17503_13_gram407_run24 := by decide +kernel

private def box17503_13_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram407_run24.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941))).map Grid.toRows)
private def box17503_13_gram407_run32 : Option (Grid 11) := box17503_13_gram407_run32Rows.map Grid.ofRows
private theorem box17503_13_gram407_run32_eq : (box17503_13_gram407_run24.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941)) = box17503_13_gram407_run32 := by decide +kernel

private def box17503_13_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram407_run32.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276))).map Grid.toRows)
private def box17503_13_gram407_run40 : Option (Grid 11) := box17503_13_gram407_run40Rows.map Grid.ofRows
private theorem box17503_13_gram407_run40_eq : (box17503_13_gram407_run32.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276)) = box17503_13_gram407_run40 := by decide +kernel

private def box17503_13_gram407_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram407_run40.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180))).map Grid.toRows)
private def box17503_13_gram407_run48 : Option (Grid 11) := box17503_13_gram407_run48Rows.map Grid.ofRows
private theorem box17503_13_gram407_run48_eq : (box17503_13_gram407_run40.bind (run row17503Orientation.signs 8 0x943292a142a193814381a251a94121a08490a2909180)) = box17503_13_gram407_run48 := by decide +kernel

private def box17503_13_gram407_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram407_run48.bind (run row17503Orientation.signs 3 0x943292a142a1))).map Grid.toRows)
private def box17503_13_gram407_run56 : Option (Grid 11) := box17503_13_gram407_run56Rows.map Grid.ofRows
private theorem box17503_13_gram407_run56_eq : (box17503_13_gram407_run48.bind (run row17503Orientation.signs 3 0x943292a142a1)) = box17503_13_gram407_run56 := by decide +kernel

private theorem box17503_13_gram407_run : box17503_13_gram405_right.bind (run row17503Orientation.signs 59 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941904121a0512091a850a884a1a0818031) = box17503_13_gram407_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941904121a0512091a850a884a1a0818031 box17503_13_gram407_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941 box17503_13_gram407_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a2517251 box17503_13_gram407_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a251 box17503_13_gram407_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941 box17503_13_gram407_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276 box17503_13_gram407_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x943292a142a193814381a251a94121a08490a2909180 box17503_13_gram407_run48_eq (box17503_13_gram407_run56_eq)))))))

def box17503_13_gram407 : Tree 11 := .close 59 0x943292a142a193814381a251a94121a08490a2909180a9205120a2104210321021a940989276a28590a2905297a192a190817251a941823121a0321072969276a28591a2a2517251823121a03210927692a1a251725142a021a075a1a25151a897a190a1a941904121a0512091a850a884a1a0818031
private theorem box17503_13_gram407_checked : box17503_13_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram405_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram407_run (by decide +kernel)

def box17503_13_gram405 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (164169362333132) box17503_13_gram406 box17503_13_gram407
private theorem box17503_13_gram405_checked : box17503_13_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram399_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram405_run box17503_13_gram405_left_eq box17503_13_gram405_right_eq box17503_13_gram406_checked box17503_13_gram407_checked

def box17503_13_gram399 : Tree 11 := .split 2 0x40314381 8 10 (-138346814106351) box17503_13_gram400 box17503_13_gram405
private theorem box17503_13_gram399_checked : box17503_13_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram398_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram399_run box17503_13_gram399_left_eq box17503_13_gram399_right_eq box17503_13_gram400_checked box17503_13_gram405_checked

private def box17503_13_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram398_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_13_gram408_run0 : Option (Grid 11) := box17503_13_gram408_run0Rows.map Grid.ofRows
private theorem box17503_13_gram408_run0_eq : (box17503_13_gram398_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram408_run0 := by decide +kernel

private theorem box17503_13_gram408_run : box17503_13_gram398_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram408_run0 :=
  box17503_13_gram408_run0_eq

private def box17503_13_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram408_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram408_left : Option (Grid 11) := box17503_13_gram408_leftRows.map Grid.ofRows
private theorem box17503_13_gram408_left_eq : splitChild? row17503Orientation.signs box17503_13_gram408_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram408_left := by decide +kernel

private def box17503_13_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram408_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram408_right : Option (Grid 11) := box17503_13_gram408_rightRows.map Grid.ofRows
private theorem box17503_13_gram408_right_eq : splitChild? row17503Orientation.signs box17503_13_gram408_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram408_right := by decide +kernel

private def box17503_13_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram408_left.bind (run row17503Orientation.signs 5 0x95a891a8a28587a184a1))).map Grid.toRows)
private def box17503_13_gram409_run0 : Option (Grid 11) := box17503_13_gram409_run0Rows.map Grid.ofRows
private theorem box17503_13_gram409_run0_eq : (box17503_13_gram408_left.bind (run row17503Orientation.signs 5 0x95a891a8a28587a184a1)) = box17503_13_gram409_run0 := by decide +kernel

private theorem box17503_13_gram409_run : box17503_13_gram408_left.bind (run row17503Orientation.signs 5 0x95a891a8a28587a184a1) = box17503_13_gram409_run0 :=
  box17503_13_gram409_run0_eq

private def box17503_13_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram409_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram409_left : Option (Grid 11) := box17503_13_gram409_leftRows.map Grid.ofRows
private theorem box17503_13_gram409_left_eq : splitChild? row17503Orientation.signs box17503_13_gram409_run0 0 0 1 8 (164169362333132) false = box17503_13_gram409_left := by decide +kernel

private def box17503_13_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram409_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram409_right : Option (Grid 11) := box17503_13_gram409_rightRows.map Grid.ofRows
private theorem box17503_13_gram409_right_eq : splitChild? row17503Orientation.signs box17503_13_gram409_run0 0 0 1 8 (164169362333132) true = box17503_13_gram409_right := by decide +kernel

private def box17503_13_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram409_left.bind (run row17503Orientation.signs 8 0xa341a04140314381748384a143818031))).map Grid.toRows)
private def box17503_13_gram410_run0 : Option (Grid 11) := box17503_13_gram410_run0Rows.map Grid.ofRows
private theorem box17503_13_gram410_run0_eq : (box17503_13_gram409_left.bind (run row17503Orientation.signs 8 0xa341a04140314381748384a143818031)) = box17503_13_gram410_run0 := by decide +kernel

private theorem box17503_13_gram410_run : box17503_13_gram409_left.bind (run row17503Orientation.signs 8 0xa341a04140314381748384a143818031) = box17503_13_gram410_run0 :=
  box17503_13_gram410_run0_eq

private def box17503_13_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram410_run0 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram410_left : Option (Grid 11) := box17503_13_gram410_leftRows.map Grid.ofRows
private theorem box17503_13_gram410_left_eq : splitChild? row17503Orientation.signs box17503_13_gram410_run0 0 0 1 10 (95024492582794) false = box17503_13_gram410_left := by decide +kernel

private def box17503_13_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram410_run0 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram410_right : Option (Grid 11) := box17503_13_gram410_rightRows.map Grid.ofRows
private theorem box17503_13_gram410_right_eq : splitChild? row17503Orientation.signs box17503_13_gram410_run0 0 0 1 10 (95024492582794) true = box17503_13_gram410_right := by decide +kernel

private def box17503_13_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram410_left.bind (run row17503Orientation.signs 8 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0512053a851a850a887a3a381a081a941))).map Grid.toRows)
private def box17503_13_gram411_run0 : Option (Grid 11) := box17503_13_gram411_run0Rows.map Grid.ofRows
private theorem box17503_13_gram411_run0_eq : (box17503_13_gram410_left.bind (run row17503Orientation.signs 8 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0512053a851a850a887a3a381a081a941)) = box17503_13_gram411_run0 := by decide +kernel

private def box17503_13_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram411_run0.bind (run row17503Orientation.signs 8 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0))).map Grid.toRows)
private def box17503_13_gram411_run8 : Option (Grid 11) := box17503_13_gram411_run8Rows.map Grid.ofRows
private theorem box17503_13_gram411_run8_eq : (box17503_13_gram411_run0.bind (run row17503Orientation.signs 8 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0)) = box17503_13_gram411_run8 := by decide +kernel

private def box17503_13_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram411_run8.bind (run row17503Orientation.signs 8 0x7152513275a1725121a05120a210321021a9729692767183875397a175a1))).map Grid.toRows)
private def box17503_13_gram411_run16 : Option (Grid 11) := box17503_13_gram411_run16Rows.map Grid.ofRows
private theorem box17503_13_gram411_run16_eq : (box17503_13_gram411_run8.bind (run row17503Orientation.signs 8 0x7152513275a1725121a05120a210321021a9729692767183875397a175a1)) = box17503_13_gram411_run16 := by decide +kernel

private def box17503_13_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram411_run16.bind (run row17503Orientation.signs 7 0x7152513275a1725121a05120a210))).map Grid.toRows)
private def box17503_13_gram411_run24 : Option (Grid 11) := box17503_13_gram411_run24Rows.map Grid.ofRows
private theorem box17503_13_gram411_run24_eq : (box17503_13_gram411_run16.bind (run row17503Orientation.signs 7 0x7152513275a1725121a05120a210)) = box17503_13_gram411_run24 := by decide +kernel

private theorem box17503_13_gram411_run : box17503_13_gram410_left.bind (run row17503Orientation.signs 31 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0512053a851a850a887a3a381a081a941) = box17503_13_gram411_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0512053a851a850a887a3a381a081a941 box17503_13_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0 box17503_13_gram411_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7152513275a1725121a05120a210321021a9729692767183875397a175a1 box17503_13_gram411_run16_eq (box17503_13_gram411_run24_eq)))

def box17503_13_gram411 : Tree 11 := .close 31 0x7152513275a1725121a05120a210321021a9729692767183875397a175a192a172a1a25121a051a87183a25121a0512053a851a850a887a3a381a081a941
private theorem box17503_13_gram411_checked : box17503_13_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram411_run (by decide +kernel)

private def box17503_13_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram410_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram412_run0 : Option (Grid 11) := box17503_13_gram412_run0Rows.map Grid.ofRows
private theorem box17503_13_gram412_run0_eq : (box17503_13_gram410_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081)) = box17503_13_gram412_run0 := by decide +kernel

private def box17503_13_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram412_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a8))).map Grid.toRows)
private def box17503_13_gram412_run8 : Option (Grid 11) := box17503_13_gram412_run8Rows.map Grid.ofRows
private theorem box17503_13_gram412_run8_eq : (box17503_13_gram412_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a8)) = box17503_13_gram412_run8 := by decide +kernel

private def box17503_13_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram412_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a1))).map Grid.toRows)
private def box17503_13_gram412_run16 : Option (Grid 11) := box17503_13_gram412_run16Rows.map Grid.ofRows
private theorem box17503_13_gram412_run16_eq : (box17503_13_gram412_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a1)) = box17503_13_gram412_run16 := by decide +kernel

private def box17503_13_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram412_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1))).map Grid.toRows)
private def box17503_13_gram412_run24 : Option (Grid 11) := box17503_13_gram412_run24Rows.map Grid.ofRows
private theorem box17503_13_gram412_run24_eq : (box17503_13_gram412_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1)) = box17503_13_gram412_run24 := by decide +kernel

private def box17503_13_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram412_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a251))).map Grid.toRows)
private def box17503_13_gram412_run32 : Option (Grid 11) := box17503_13_gram412_run32Rows.map Grid.ofRows
private theorem box17503_13_gram412_run32_eq : (box17503_13_gram412_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a251)) = box17503_13_gram412_run32 := by decide +kernel

private def box17503_13_gram412_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram412_run32.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a2517251))).map Grid.toRows)
private def box17503_13_gram412_run40 : Option (Grid 11) := box17503_13_gram412_run40Rows.map Grid.ofRows
private theorem box17503_13_gram412_run40_eq : (box17503_13_gram412_run32.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1a271a2517251)) = box17503_13_gram412_run40 := by decide +kernel

private def box17503_13_gram412_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram412_run40.bind (run row17503Orientation.signs 3 0x219821a77296))).map Grid.toRows)
private def box17503_13_gram412_run48 : Option (Grid 11) := box17503_13_gram412_run48Rows.map Grid.ofRows
private theorem box17503_13_gram412_run48_eq : (box17503_13_gram412_run40.bind (run row17503Orientation.signs 3 0x219821a77296)) = box17503_13_gram412_run48 := by decide +kernel

private theorem box17503_13_gram412_run : box17503_13_gram410_right.bind (run row17503Orientation.signs 51 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081) = box17503_13_gram412_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081 box17503_13_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a8 box17503_13_gram412_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a1 box17503_13_gram412_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1 box17503_13_gram412_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a251 box17503_13_gram412_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x219821a77296927682a5a285824392a1a271a2517251 box17503_13_gram412_run40_eq (box17503_13_gram412_run48_eq))))))

def box17503_13_gram412 : Tree 11 := .close 51 0x219821a77296927682a5a285824392a1a271a251725121a032107296427675a192a142a1a2517251425121a051a85198954375a154a1a0414031519864a77296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081
private theorem box17503_13_gram412_checked : box17503_13_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram410_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram412_run (by decide +kernel)

def box17503_13_gram410 : Tree 11 := .split 8 0xa341a04140314381748384a143818031 1 10 (95024492582794) box17503_13_gram411 box17503_13_gram412
private theorem box17503_13_gram410_checked : box17503_13_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram409_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram410_run box17503_13_gram410_left_eq box17503_13_gram410_right_eq box17503_13_gram411_checked box17503_13_gram412_checked

private def box17503_13_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram409_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram413_run0 : Option (Grid 11) := box17503_13_gram413_run0Rows.map Grid.ofRows
private theorem box17503_13_gram413_run0_eq : (box17503_13_gram409_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031)) = box17503_13_gram413_run0 := by decide +kernel

private def box17503_13_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram413_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483))).map Grid.toRows)
private def box17503_13_gram413_run8 : Option (Grid 11) := box17503_13_gram413_run8Rows.map Grid.ofRows
private theorem box17503_13_gram413_run8_eq : (box17503_13_gram413_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483)) = box17503_13_gram413_run8 := by decide +kernel

private def box17503_13_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram413_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a1))).map Grid.toRows)
private def box17503_13_gram413_run16 : Option (Grid 11) := box17503_13_gram413_run16Rows.map Grid.ofRows
private theorem box17503_13_gram413_run16_eq : (box17503_13_gram413_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a1)) = box17503_13_gram413_run16 := by decide +kernel

private def box17503_13_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram413_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041))).map Grid.toRows)
private def box17503_13_gram413_run24 : Option (Grid 11) := box17503_13_gram413_run24Rows.map Grid.ofRows
private theorem box17503_13_gram413_run24_eq : (box17503_13_gram413_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041)) = box17503_13_gram413_run24 := by decide +kernel

private def box17503_13_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram413_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a1))).map Grid.toRows)
private def box17503_13_gram413_run32 : Option (Grid 11) := box17503_13_gram413_run32Rows.map Grid.ofRows
private theorem box17503_13_gram413_run32_eq : (box17503_13_gram413_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a1)) = box17503_13_gram413_run32 := by decide +kernel

private def box17503_13_gram413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram413_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a251))).map Grid.toRows)
private def box17503_13_gram413_run40 : Option (Grid 11) := box17503_13_gram413_run40Rows.map Grid.ofRows
private theorem box17503_13_gram413_run40_eq : (box17503_13_gram413_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a251)) = box17503_13_gram413_run40 := by decide +kernel

private def box17503_13_gram413_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram413_run40.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a17251))).map Grid.toRows)
private def box17503_13_gram413_run48 : Option (Grid 11) := box17503_13_gram413_run48Rows.map Grid.ofRows
private theorem box17503_13_gram413_run48_eq : (box17503_13_gram413_run40.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a17251)) = box17503_13_gram413_run48 := by decide +kernel

private def box17503_13_gram413_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram413_run48.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1))).map Grid.toRows)
private def box17503_13_gram413_run56 : Option (Grid 11) := box17503_13_gram413_run56Rows.map Grid.ofRows
private theorem box17503_13_gram413_run56_eq : (box17503_13_gram413_run48.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1)) = box17503_13_gram413_run56 := by decide +kernel

private theorem box17503_13_gram413_run : box17503_13_gram409_right.bind (run row17503Orientation.signs 64 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031) = box17503_13_gram413_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031 box17503_13_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483 box17503_13_gram413_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a1 box17503_13_gram413_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041 box17503_13_gram413_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a1 box17503_13_gram413_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a251 box17503_13_gram413_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a17251 box17503_13_gram413_run48_eq (box17503_13_gram413_run56_eq)))))))

def box17503_13_gram413 : Tree 11 := .close 64 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725142a021a072964276a28575a192a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031
private theorem box17503_13_gram413_checked : box17503_13_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram409_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram413_run (by decide +kernel)

def box17503_13_gram409 : Tree 11 := .split 5 0x95a891a8a28587a184a1 1 8 (164169362333132) box17503_13_gram410 box17503_13_gram413
private theorem box17503_13_gram409_checked : box17503_13_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram408_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram409_run box17503_13_gram409_left_eq box17503_13_gram409_right_eq box17503_13_gram410_checked box17503_13_gram413_checked

private def box17503_13_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram408_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_13_gram414_run0 : Option (Grid 11) := box17503_13_gram414_run0Rows.map Grid.ofRows
private theorem box17503_13_gram414_run0_eq : (box17503_13_gram408_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_13_gram414_run0 := by decide +kernel

private theorem box17503_13_gram414_run : box17503_13_gram408_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_13_gram414_run0 :=
  box17503_13_gram414_run0_eq

private def box17503_13_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram414_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram414_left : Option (Grid 11) := box17503_13_gram414_leftRows.map Grid.ofRows
private theorem box17503_13_gram414_left_eq : splitChild? row17503Orientation.signs box17503_13_gram414_run0 0 0 1 8 (164169362333132) false = box17503_13_gram414_left := by decide +kernel

private def box17503_13_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram414_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram414_right : Option (Grid 11) := box17503_13_gram414_rightRows.map Grid.ofRows
private theorem box17503_13_gram414_right_eq : splitChild? row17503Orientation.signs box17503_13_gram414_run0 0 0 1 8 (164169362333132) true = box17503_13_gram414_right := by decide +kernel

private def box17503_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram414_left.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a89081512050a890a1a081a0839083a38193818031))).map Grid.toRows)
private def box17503_13_gram415_run0 : Option (Grid 11) := box17503_13_gram415_run0Rows.map Grid.ofRows
private theorem box17503_13_gram415_run0_eq : (box17503_13_gram414_left.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a89081512050a890a1a081a0839083a38193818031)) = box17503_13_gram415_run0 := by decide +kernel

private def box17503_13_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_run0.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a890815120))).map Grid.toRows)
private def box17503_13_gram415_run8 : Option (Grid 11) := box17503_13_gram415_run8Rows.map Grid.ofRows
private theorem box17503_13_gram415_run8_eq : (box17503_13_gram415_run0.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a890815120)) = box17503_13_gram415_run8 := by decide +kernel

private def box17503_13_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_run8.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a5))).map Grid.toRows)
private def box17503_13_gram415_run16 : Option (Grid 11) := box17503_13_gram415_run16Rows.map Grid.ofRows
private theorem box17503_13_gram415_run16_eq : (box17503_13_gram415_run8.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a5)) = box17503_13_gram415_run16 := by decide +kernel

private def box17503_13_gram415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_run16.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210))).map Grid.toRows)
private def box17503_13_gram415_run24 : Option (Grid 11) := box17503_13_gram415_run24Rows.map Grid.ofRows
private theorem box17503_13_gram415_run24_eq : (box17503_13_gram415_run16.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210)) = box17503_13_gram415_run24 := by decide +kernel

private def box17503_13_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_run24.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285))).map Grid.toRows)
private def box17503_13_gram415_run32 : Option (Grid 11) := box17503_13_gram415_run32Rows.map Grid.ofRows
private theorem box17503_13_gram415_run32_eq : (box17503_13_gram415_run24.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285)) = box17503_13_gram415_run32 := by decide +kernel

private def box17503_13_gram415_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_run32.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285))).map Grid.toRows)
private def box17503_13_gram415_run40 : Option (Grid 11) := box17503_13_gram415_run40Rows.map Grid.ofRows
private theorem box17503_13_gram415_run40_eq : (box17503_13_gram415_run32.bind (run row17503Orientation.signs 8 0x91a272969276a28572a1823121a03210a285)) = box17503_13_gram415_run40 := by decide +kernel

private def box17503_13_gram415_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_run40.bind (run row17503Orientation.signs 1 0x91a2))).map Grid.toRows)
private def box17503_13_gram415_run48 : Option (Grid 11) := box17503_13_gram415_run48Rows.map Grid.ofRows
private theorem box17503_13_gram415_run48_eq : (box17503_13_gram415_run40.bind (run row17503Orientation.signs 1 0x91a2)) = box17503_13_gram415_run48 := by decide +kernel

private theorem box17503_13_gram415_run : box17503_13_gram414_left.bind (run row17503Orientation.signs 49 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a89081512050a890a1a081a0839083a38193818031) = box17503_13_gram415_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a89081512050a890a1a081a0839083a38193818031 box17503_13_gram415_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a890815120 box17503_13_gram415_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a5 box17503_13_gram415_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210 box17503_13_gram415_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285 box17503_13_gram415_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x91a272969276a28572a1823121a03210a285 box17503_13_gram415_run40_eq (box17503_13_gram415_run48_eq))))))

private def box17503_13_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram415_run48 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram415_left : Option (Grid 11) := box17503_13_gram415_leftRows.map Grid.ofRows
private theorem box17503_13_gram415_left_eq : splitChild? row17503Orientation.signs box17503_13_gram415_run48 0 0 1 10 (95024492582794) false = box17503_13_gram415_left := by decide +kernel

private def box17503_13_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram415_run48 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram415_right : Option (Grid 11) := box17503_13_gram415_rightRows.map Grid.ofRows
private theorem box17503_13_gram415_right_eq : splitChild? row17503Orientation.signs box17503_13_gram415_run48 0 0 1 10 (95024492582794) true = box17503_13_gram415_right := by decide +kernel

private def box17503_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_left.bind (run row17503Orientation.signs 8 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a285918497a184a192a172a1a081a941823121a0))).map Grid.toRows)
private def box17503_13_gram416_run0 : Option (Grid 11) := box17503_13_gram416_run0Rows.map Grid.ofRows
private theorem box17503_13_gram416_run0_eq : (box17503_13_gram415_left.bind (run row17503Orientation.signs 8 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a285918497a184a192a172a1a081a941823121a0)) = box17503_13_gram416_run0 := by decide +kernel

private def box17503_13_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram416_run0.bind (run row17503Orientation.signs 8 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a2859184))).map Grid.toRows)
private def box17503_13_gram416_run8 : Option (Grid 11) := box17503_13_gram416_run8Rows.map Grid.ofRows
private theorem box17503_13_gram416_run8_eq : (box17503_13_gram416_run0.bind (run row17503Orientation.signs 8 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a2859184)) = box17503_13_gram416_run8 := by decide +kernel

private def box17503_13_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram416_run8.bind (run row17503Orientation.signs 8 0x934242a193814381a25121a05120a2103210))).map Grid.toRows)
private def box17503_13_gram416_run16 : Option (Grid 11) := box17503_13_gram416_run16Rows.map Grid.ofRows
private theorem box17503_13_gram416_run16_eq : (box17503_13_gram416_run8.bind (run row17503Orientation.signs 8 0x934242a193814381a25121a05120a2103210)) = box17503_13_gram416_run16 := by decide +kernel

private def box17503_13_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram416_run16.bind (run row17503Orientation.signs 1 0x9342))).map Grid.toRows)
private def box17503_13_gram416_run24 : Option (Grid 11) := box17503_13_gram416_run24Rows.map Grid.ofRows
private theorem box17503_13_gram416_run24_eq : (box17503_13_gram416_run16.bind (run row17503Orientation.signs 1 0x9342)) = box17503_13_gram416_run24 := by decide +kernel

private theorem box17503_13_gram416_run : box17503_13_gram415_left.bind (run row17503Orientation.signs 25 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a285918497a184a192a172a1a081a941823121a0) = box17503_13_gram416_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a285918497a184a192a172a1a081a941823121a0 box17503_13_gram416_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a2859184 box17503_13_gram416_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x934242a193814381a25121a05120a2103210 box17503_13_gram416_run16_eq (box17503_13_gram416_run24_eq)))

def box17503_13_gram416 : Tree 11 := .close 25 0x934242a193814381a25121a05120a210321021a932a851a850a842989276a285918497a184a192a172a1a081a941823121a0
private theorem box17503_13_gram416_checked : box17503_13_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram415_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram416_run (by decide +kernel)

private def box17503_13_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram415_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a94121a091a4718387a1a081))).map Grid.toRows)
private def box17503_13_gram417_run0 : Option (Grid 11) := box17503_13_gram417_run0Rows.map Grid.ofRows
private theorem box17503_13_gram417_run0_eq : (box17503_13_gram415_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a94121a091a4718387a1a081)) = box17503_13_gram417_run0 := by decide +kernel

private def box17503_13_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram417_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_13_gram417_run8 : Option (Grid 11) := box17503_13_gram417_run8Rows.map Grid.ofRows
private theorem box17503_13_gram417_run8_eq : (box17503_13_gram417_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_13_gram417_run8 := by decide +kernel

private theorem box17503_13_gram417_run : box17503_13_gram415_right.bind (run row17503Orientation.signs 10 0x927697a192a172a1a94121a091a4718387a1a081) = box17503_13_gram417_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a94121a091a4718387a1a081 box17503_13_gram417_run0_eq (box17503_13_gram417_run8_eq)

def box17503_13_gram417 : Tree 11 := .close 10 0x927697a192a172a1a94121a091a4718387a1a081
private theorem box17503_13_gram417_checked : box17503_13_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram415_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram417_run (by decide +kernel)

def box17503_13_gram415 : Tree 11 := .split 49 0x91a272969276a28572a1823121a03210a285823121a03210a285823121a03210a285823121a03210a28592a1823121a03210a28582a021a0a285425182a087a582a575a154a1a25121a0a98051a89081512050a890a1a081a0839083a38193818031 1 10 (95024492582794) box17503_13_gram416 box17503_13_gram417
private theorem box17503_13_gram415_checked : box17503_13_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram414_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram415_run box17503_13_gram415_left_eq box17503_13_gram415_right_eq box17503_13_gram416_checked box17503_13_gram417_checked

private def box17503_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram414_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a041403174839381438191a851a887a184a184318031))).map Grid.toRows)
private def box17503_13_gram418_run0 : Option (Grid 11) := box17503_13_gram418_run0Rows.map Grid.ofRows
private theorem box17503_13_gram418_run0_eq : (box17503_13_gram414_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a041403174839381438191a851a887a184a184318031)) = box17503_13_gram418_run0 := by decide +kernel

private def box17503_13_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram418_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a04140317483))).map Grid.toRows)
private def box17503_13_gram418_run8 : Option (Grid 11) := box17503_13_gram418_run8Rows.map Grid.ofRows
private theorem box17503_13_gram418_run8_eq : (box17503_13_gram418_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a04140317483)) = box17503_13_gram418_run8 := by decide +kernel

private def box17503_13_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram418_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_13_gram418_run16 : Option (Grid 11) := box17503_13_gram418_run16Rows.map Grid.ofRows
private theorem box17503_13_gram418_run16_eq : (box17503_13_gram418_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198)) = box17503_13_gram418_run16 := by decide +kernel

private def box17503_13_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram418_run16.bind (run row17503Orientation.signs 2 0x51989543))).map Grid.toRows)
private def box17503_13_gram418_run24 : Option (Grid 11) := box17503_13_gram418_run24Rows.map Grid.ofRows
private theorem box17503_13_gram418_run24_eq : (box17503_13_gram418_run16.bind (run row17503Orientation.signs 2 0x51989543)) = box17503_13_gram418_run24 := by decide +kernel

private theorem box17503_13_gram418_run : box17503_13_gram414_right.bind (run row17503Orientation.signs 26 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a041403174839381438191a851a887a184a184318031) = box17503_13_gram418_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a041403174839381438191a851a887a184a184318031 box17503_13_gram418_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a04140317483 box17503_13_gram418_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x5198954354a15198954354a15198954354a15198 box17503_13_gram418_run16_eq (box17503_13_gram418_run24_eq)))

private def box17503_13_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram418_run24 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram418_left : Option (Grid 11) := box17503_13_gram418_leftRows.map Grid.ofRows
private theorem box17503_13_gram418_left_eq : splitChild? row17503Orientation.signs box17503_13_gram418_run24 0 0 1 10 (95024492582794) false = box17503_13_gram418_left := by decide +kernel

private def box17503_13_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram418_run24 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram418_right : Option (Grid 11) := box17503_13_gram418_rightRows.map Grid.ofRows
private theorem box17503_13_gram418_right_eq : splitChild? row17503Orientation.signs box17503_13_gram418_run24 0 0 1 10 (95024492582794) true = box17503_13_gram418_right := by decide +kernel

private def box17503_13_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram418_left.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1a25121a051a85198954354a1a081a941))).map Grid.toRows)
private def box17503_13_gram419_run0 : Option (Grid 11) := box17503_13_gram419_run0Rows.map Grid.ofRows
private theorem box17503_13_gram419_run0_eq : (box17503_13_gram418_left.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1a25121a051a85198954354a1a081a941)) = box17503_13_gram419_run0 := by decide +kernel

private def box17503_13_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram419_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1))).map Grid.toRows)
private def box17503_13_gram419_run8 : Option (Grid 11) := box17503_13_gram419_run8Rows.map Grid.ofRows
private theorem box17503_13_gram419_run8_eq : (box17503_13_gram419_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1)) = box17503_13_gram419_run8 := by decide +kernel

private def box17503_13_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram419_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251))).map Grid.toRows)
private def box17503_13_gram419_run16 : Option (Grid 11) := box17503_13_gram419_run16Rows.map Grid.ofRows
private theorem box17503_13_gram419_run16_eq : (box17503_13_gram419_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251)) = box17503_13_gram419_run16 := by decide +kernel

private def box17503_13_gram419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram419_run16.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a03210))).map Grid.toRows)
private def box17503_13_gram419_run24 : Option (Grid 11) := box17503_13_gram419_run24Rows.map Grid.ofRows
private theorem box17503_13_gram419_run24_eq : (box17503_13_gram419_run16.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2718231a32121a03210)) = box17503_13_gram419_run24 := by decide +kernel

private def box17503_13_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram419_run24.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_13_gram419_run32 : Option (Grid 11) := box17503_13_gram419_run32Rows.map Grid.ofRows
private theorem box17503_13_gram419_run32_eq : (box17503_13_gram419_run24.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_13_gram419_run32 := by decide +kernel

private theorem box17503_13_gram419_run : box17503_13_gram418_left.bind (run row17503Orientation.signs 34 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1a25121a051a85198954354a1a081a941) = box17503_13_gram419_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1a25121a051a85198954354a1a081a941 box17503_13_gram419_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1 box17503_13_gram419_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251 box17503_13_gram419_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a882a5a285a2718231a32121a03210 box17503_13_gram419_run24_eq (box17503_13_gram419_run32_eq))))

def box17503_13_gram419 : Tree 11 := .close 34 0x321021a932a882a5a285a2718231a32121a0321021a972969276a28597a192a1a2517251823121a032107183a25121a087a575a1a25121a051a85198954354a1a081a941
private theorem box17503_13_gram419_checked : box17503_13_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram418_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram419_run (by decide +kernel)

private def box17503_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram418_right.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a8519891a47183954387a184a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram420_run0 : Option (Grid 11) := box17503_13_gram420_run0Rows.map Grid.ofRows
private theorem box17503_13_gram420_run0_eq : (box17503_13_gram418_right.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a8519891a47183954387a184a154a1a381a081)) = box17503_13_gram420_run0 := by decide +kernel

private def box17503_13_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram420_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a85198))).map Grid.toRows)
private def box17503_13_gram420_run8 : Option (Grid 11) := box17503_13_gram420_run8Rows.map Grid.ofRows
private theorem box17503_13_gram420_run8_eq : (box17503_13_gram420_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a85198)) = box17503_13_gram420_run8 := by decide +kernel

private def box17503_13_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram420_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a1))).map Grid.toRows)
private def box17503_13_gram420_run16 : Option (Grid 11) := box17503_13_gram420_run16Rows.map Grid.ofRows
private theorem box17503_13_gram420_run16_eq : (box17503_13_gram420_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a1)) = box17503_13_gram420_run16 := by decide +kernel

private def box17503_13_gram420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram420_run16.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251))).map Grid.toRows)
private def box17503_13_gram420_run24 : Option (Grid 11) := box17503_13_gram420_run24Rows.map Grid.ofRows
private theorem box17503_13_gram420_run24_eq : (box17503_13_gram420_run16.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251)) = box17503_13_gram420_run24 := by decide +kernel

private def box17503_13_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram420_run24.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1))).map Grid.toRows)
private def box17503_13_gram420_run32 : Option (Grid 11) := box17503_13_gram420_run32Rows.map Grid.ofRows
private theorem box17503_13_gram420_run32_eq : (box17503_13_gram420_run24.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1)) = box17503_13_gram420_run32 := by decide +kernel

private def box17503_13_gram420_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram420_run32.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a2858243))).map Grid.toRows)
private def box17503_13_gram420_run40 : Option (Grid 11) := box17503_13_gram420_run40Rows.map Grid.ofRows
private theorem box17503_13_gram420_run40_eq : (box17503_13_gram420_run32.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a2858243)) = box17503_13_gram420_run40 := by decide +kernel

private def box17503_13_gram420_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram420_run40.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a2858243))).map Grid.toRows)
private def box17503_13_gram420_run48 : Option (Grid 11) := box17503_13_gram420_run48Rows.map Grid.ofRows
private theorem box17503_13_gram420_run48_eq : (box17503_13_gram420_run40.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285824392a172a142a121a04276a2858243)) = box17503_13_gram420_run48 := by decide +kernel

private def box17503_13_gram420_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram420_run48.bind (run row17503Orientation.signs 7 0x321032a921a921a772969276a285))).map Grid.toRows)
private def box17503_13_gram420_run56 : Option (Grid 11) := box17503_13_gram420_run56Rows.map Grid.ofRows
private theorem box17503_13_gram420_run56_eq : (box17503_13_gram420_run48.bind (run row17503Orientation.signs 7 0x321032a921a921a772969276a285)) = box17503_13_gram420_run56 := by decide +kernel

private theorem box17503_13_gram420_run : box17503_13_gram418_right.bind (run row17503Orientation.signs 63 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a8519891a47183954387a184a154a1a381a081) = box17503_13_gram420_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a8519891a47183954387a184a154a1a381a081 box17503_13_gram420_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a85198 box17503_13_gram420_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a1 box17503_13_gram420_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251 box17503_13_gram420_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1 box17503_13_gram420_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a2858243 box17503_13_gram420_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a921a772969276a285824392a172a142a121a04276a2858243 box17503_13_gram420_run48_eq (box17503_13_gram420_run56_eq)))))))

def box17503_13_gram420 : Tree 11 := .close 63 0x321032a921a921a772969276a285824392a172a142a121a04276a285824342a1725121a0321072964276a285824392a142a1a25121a032107296427692a1a251725121a0729675a192a1a2514251a041403164a951a85198954397a174a154a193814381a94121a053a891a8519891a47183954387a184a154a1a381a081
private theorem box17503_13_gram420_checked : box17503_13_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram418_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram420_run (by decide +kernel)

def box17503_13_gram418 : Tree 11 := .split 26 0x5198954354a15198954354a15198954354a15198954354a153a8a381a341a041403174839381438191a851a887a184a184318031 1 10 (95024492582794) box17503_13_gram419 box17503_13_gram420
private theorem box17503_13_gram418_checked : box17503_13_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram414_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram418_run box17503_13_gram418_left_eq box17503_13_gram418_right_eq box17503_13_gram419_checked box17503_13_gram420_checked

def box17503_13_gram414 : Tree 11 := .split 2 0xa94191a8 1 8 (164169362333132) box17503_13_gram415 box17503_13_gram418
private theorem box17503_13_gram414_checked : box17503_13_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram408_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram414_run box17503_13_gram414_left_eq box17503_13_gram414_right_eq box17503_13_gram415_checked box17503_13_gram418_checked

def box17503_13_gram408 : Tree 11 := .split 2 0x91a451a4 8 10 (-138346814106351) box17503_13_gram409 box17503_13_gram414
private theorem box17503_13_gram408_checked : box17503_13_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram398_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram408_run box17503_13_gram408_left_eq box17503_13_gram408_right_eq box17503_13_gram409_checked box17503_13_gram414_checked

def box17503_13_gram398 : Tree 11 := .split 0 0x0 1 10 (88835589508000) box17503_13_gram399 box17503_13_gram408
theorem box17503_13_gram398_checked : box17503_13_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram397_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram398_run box17503_13_gram398_left_eq box17503_13_gram398_right_eq box17503_13_gram399_checked box17503_13_gram408_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
