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
private theorem box17503_13_gram1509_run : box17503_13_gram1479_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1479_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1479_right

private def box17503_13_gram1509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1479_right 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1509_left : Option (Grid 11) := box17503_13_gram1509_leftRows.map Grid.ofRows
private theorem box17503_13_gram1509_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1479_right 0 0 1 10 (113591201807175) false = box17503_13_gram1509_left := by decide +kernel

private def box17503_13_gram1509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1479_right 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1509_right : Option (Grid 11) := box17503_13_gram1509_rightRows.map Grid.ofRows
private theorem box17503_13_gram1509_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1479_right 0 0 1 10 (113591201807175) true = box17503_13_gram1509_right := by decide +kernel

private def box17503_13_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1509_left.bind (run row17503Orientation.signs 5 0x74a1745175a154a151a8))).map Grid.toRows)
private def box17503_13_gram1510_run0 : Option (Grid 11) := box17503_13_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1510_run0_eq : (box17503_13_gram1509_left.bind (run row17503Orientation.signs 5 0x74a1745175a154a151a8)) = box17503_13_gram1510_run0 := by decide +kernel

private theorem box17503_13_gram1510_run : box17503_13_gram1509_left.bind (run row17503Orientation.signs 5 0x74a1745175a154a151a8) = box17503_13_gram1510_run0 :=
  box17503_13_gram1510_run0_eq

private def box17503_13_gram1510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1510_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1510_left : Option (Grid 11) := box17503_13_gram1510_leftRows.map Grid.ofRows
private theorem box17503_13_gram1510_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1510_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1510_left := by decide +kernel

private def box17503_13_gram1510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1510_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1510_right : Option (Grid 11) := box17503_13_gram1510_rightRows.map Grid.ofRows
private theorem box17503_13_gram1510_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1510_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1510_right := by decide +kernel

private def box17503_13_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1510_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a093814381a25151a89184918384a1a0818031))).map Grid.toRows)
private def box17503_13_gram1511_run0 : Option (Grid 11) := box17503_13_gram1511_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1511_run0_eq : (box17503_13_gram1510_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a093814381a25151a89184918384a1a0818031)) = box17503_13_gram1511_run0 := by decide +kernel

private def box17503_13_gram1511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1511_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a09381))).map Grid.toRows)
private def box17503_13_gram1511_run8 : Option (Grid 11) := box17503_13_gram1511_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1511_run8_eq : (box17503_13_gram1511_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a09381)) = box17503_13_gram1511_run8 := by decide +kernel

private def box17503_13_gram1511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1511_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0))).map Grid.toRows)
private def box17503_13_gram1511_run16 : Option (Grid 11) := box17503_13_gram1511_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1511_run16_eq : (box17503_13_gram1511_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0)) = box17503_13_gram1511_run16 := by decide +kernel

private theorem box17503_13_gram1511_run : box17503_13_gram1510_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a093814381a25151a89184918384a1a0818031) = box17503_13_gram1511_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a093814381a25151a89184918384a1a0818031 box17503_13_gram1511_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a09381 box17503_13_gram1511_run8_eq (box17503_13_gram1511_run16_eq))

private def box17503_13_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1511_run16 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1511_left : Option (Grid 11) := box17503_13_gram1511_leftRows.map Grid.ofRows
private theorem box17503_13_gram1511_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1511_run16 0 0 8 10 (-57891074134034) false = box17503_13_gram1511_left := by decide +kernel

private def box17503_13_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1511_run16 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1511_right : Option (Grid 11) := box17503_13_gram1511_rightRows.map Grid.ofRows
private theorem box17503_13_gram1511_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1511_run16 0 0 8 10 (-57891074134034) true = box17503_13_gram1511_right := by decide +kernel

private def box17503_13_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1511_left.bind (run row17503Orientation.signs 8 0x927697a4a980905272519285954375a154a19381438182a021a053a851a850a8a285918484a1a381a081))).map Grid.toRows)
private def box17503_13_gram1512_run0 : Option (Grid 11) := box17503_13_gram1512_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1512_run0_eq : (box17503_13_gram1511_left.bind (run row17503Orientation.signs 8 0x927697a4a980905272519285954375a154a19381438182a021a053a851a850a8a285918484a1a381a081)) = box17503_13_gram1512_run0 := by decide +kernel

private def box17503_13_gram1512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1512_run0.bind (run row17503Orientation.signs 8 0x927697a4a980905272519285954375a154a19381438182a021a0))).map Grid.toRows)
private def box17503_13_gram1512_run8 : Option (Grid 11) := box17503_13_gram1512_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1512_run8_eq : (box17503_13_gram1512_run0.bind (run row17503Orientation.signs 8 0x927697a4a980905272519285954375a154a19381438182a021a0)) = box17503_13_gram1512_run8 := by decide +kernel

private def box17503_13_gram1512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1512_run8.bind (run row17503Orientation.signs 5 0x927697a4a98090527251))).map Grid.toRows)
private def box17503_13_gram1512_run16 : Option (Grid 11) := box17503_13_gram1512_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1512_run16_eq : (box17503_13_gram1512_run8.bind (run row17503Orientation.signs 5 0x927697a4a98090527251)) = box17503_13_gram1512_run16 := by decide +kernel

private theorem box17503_13_gram1512_run : box17503_13_gram1511_left.bind (run row17503Orientation.signs 21 0x927697a4a980905272519285954375a154a19381438182a021a053a851a850a8a285918484a1a381a081) = box17503_13_gram1512_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927697a4a980905272519285954375a154a19381438182a021a053a851a850a8a285918484a1a381a081 box17503_13_gram1512_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a4a980905272519285954375a154a19381438182a021a0 box17503_13_gram1512_run8_eq (box17503_13_gram1512_run16_eq))

def box17503_13_gram1512 : Tree 11 := .close 21 0x927697a4a980905272519285954375a154a19381438182a021a053a851a850a8a285918484a1a381a081
private theorem box17503_13_gram1512_checked : box17503_13_gram1512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1511_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1512_run (by decide +kernel)

private def box17503_13_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1511_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a851a850a8a285918484a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1513_run0 : Option (Grid 11) := box17503_13_gram1513_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1513_run0_eq : (box17503_13_gram1511_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a851a850a8a285918484a1a381a08182a0)) = box17503_13_gram1513_run0 := by decide +kernel

private def box17503_13_gram1513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1513_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a8))).map Grid.toRows)
private def box17503_13_gram1513_run8 : Option (Grid 11) := box17503_13_gram1513_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1513_run8_eq : (box17503_13_gram1513_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a8)) = box17503_13_gram1513_run8 := by decide +kernel

private def box17503_13_gram1513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1513_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a285))).map Grid.toRows)
private def box17503_13_gram1513_run16 : Option (Grid 11) := box17503_13_gram1513_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1513_run16_eq : (box17503_13_gram1513_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a285)) = box17503_13_gram1513_run16 := by decide +kernel

private def box17503_13_gram1513_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1513_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980))).map Grid.toRows)
private def box17503_13_gram1513_run24 : Option (Grid 11) := box17503_13_gram1513_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1513_run24_eq : (box17503_13_gram1513_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a497629571725182a021a0a980)) = box17503_13_gram1513_run24 := by decide +kernel

private def box17503_13_gram1513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1513_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_13_gram1513_run32 : Option (Grid 11) := box17503_13_gram1513_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1513_run32_eq : (box17503_13_gram1513_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_13_gram1513_run32 := by decide +kernel

private theorem box17503_13_gram1513_run : box17503_13_gram1511_right.bind (run row17503Orientation.signs 37 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a851a850a8a285918484a1a381a08182a0) = box17503_13_gram1513_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a851a850a8a285918484a1a381a08182a0 box17503_13_gram1513_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a8 box17503_13_gram1513_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a285 box17503_13_gram1513_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285928597a497629571725182a021a0a980 box17503_13_gram1513_run24_eq (box17503_13_gram1513_run32_eq))))

def box17503_13_gram1513 : Tree 11 := .close 37 0x21a7219772969276a285928597a497629571725182a021a0a980a28597629052725182a021a07296a2859285954375a154a1938182a095a853a851a850a8a285918484a1a381a08182a0
private theorem box17503_13_gram1513_checked : box17503_13_gram1513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1511_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1513_run (by decide +kernel)

def box17503_13_gram1511 : Tree 11 := .split 24 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a285918382a093814381a25151a89184918384a1a0818031 8 10 (-57891074134034) box17503_13_gram1512 box17503_13_gram1513
private theorem box17503_13_gram1511_checked : box17503_13_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1510_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1511_run box17503_13_gram1511_left_eq box17503_13_gram1511_right_eq box17503_13_gram1512_checked box17503_13_gram1513_checked

private def box17503_13_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1510_right.bind (run row17503Orientation.signs 8 0x4381903191a89384918484a143818031))).map Grid.toRows)
private def box17503_13_gram1514_run0 : Option (Grid 11) := box17503_13_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1514_run0_eq : (box17503_13_gram1510_right.bind (run row17503Orientation.signs 8 0x4381903191a89384918484a143818031)) = box17503_13_gram1514_run0 := by decide +kernel

private theorem box17503_13_gram1514_run : box17503_13_gram1510_right.bind (run row17503Orientation.signs 8 0x4381903191a89384918484a143818031) = box17503_13_gram1514_run0 :=
  box17503_13_gram1514_run0_eq

private def box17503_13_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1514_run0 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1514_left : Option (Grid 11) := box17503_13_gram1514_leftRows.map Grid.ofRows
private theorem box17503_13_gram1514_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1514_run0 0 0 8 10 (-57891074134034) false = box17503_13_gram1514_left := by decide +kernel

private def box17503_13_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1514_run0 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1514_right : Option (Grid 11) := box17503_13_gram1514_rightRows.map Grid.ofRows
private theorem box17503_13_gram1514_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1514_run0 0 0 8 10 (-57891074134034) true = box17503_13_gram1514_right := by decide +kernel

private def box17503_13_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1514_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a891a851a850a89384918484a1a381a081))).map Grid.toRows)
private def box17503_13_gram1515_run0 : Option (Grid 11) := box17503_13_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1515_run0_eq : (box17503_13_gram1514_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a891a851a850a89384918484a1a381a081)) = box17503_13_gram1515_run0 := by decide +kernel

private def box17503_13_gram1515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1515_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a8))).map Grid.toRows)
private def box17503_13_gram1515_run8 : Option (Grid 11) := box17503_13_gram1515_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1515_run8_eq : (box17503_13_gram1515_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a8)) = box17503_13_gram1515_run8 := by decide +kernel

private def box17503_13_gram1515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1515_run8.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1515_run16 : Option (Grid 11) := box17503_13_gram1515_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1515_run16_eq : (box17503_13_gram1515_run8.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram1515_run16 := by decide +kernel

private def box17503_13_gram1515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1515_run16.bind (run row17503Orientation.signs 2 0x82a0a285))).map Grid.toRows)
private def box17503_13_gram1515_run24 : Option (Grid 11) := box17503_13_gram1515_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1515_run24_eq : (box17503_13_gram1515_run16.bind (run row17503Orientation.signs 2 0x82a0a285)) = box17503_13_gram1515_run24 := by decide +kernel

private theorem box17503_13_gram1515_run : box17503_13_gram1514_left.bind (run row17503Orientation.signs 26 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a891a851a850a89384918484a1a381a081) = box17503_13_gram1515_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a891a851a850a89384918484a1a381a081 box17503_13_gram1515_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a8 box17503_13_gram1515_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x82a0a28582a0a28582a0a28582a0a28582a0a285 box17503_13_gram1515_run16_eq (box17503_13_gram1515_run24_eq)))

private def box17503_13_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1515_run24 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1515_left : Option (Grid 11) := box17503_13_gram1515_leftRows.map Grid.ofRows
private theorem box17503_13_gram1515_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1515_run24 0 0 1 10 (107402298732381) false = box17503_13_gram1515_left := by decide +kernel

private def box17503_13_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1515_run24 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1515_right : Option (Grid 11) := box17503_13_gram1515_rightRows.map Grid.ofRows
private theorem box17503_13_gram1515_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1515_run24 0 0 1 10 (107402298732381) true = box17503_13_gram1515_right := by decide +kernel

private def box17503_13_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1515_left.bind (run row17503Orientation.signs 8 0x976292a1a2517251a941972121a051a87296927692859184954397a175a184a154a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram1516_run0 : Option (Grid 11) := box17503_13_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1516_run0_eq : (box17503_13_gram1515_left.bind (run row17503Orientation.signs 8 0x976292a1a2517251a941972121a051a87296927692859184954397a175a184a154a1a081a2517251a94121a0)) = box17503_13_gram1516_run0 := by decide +kernel

private def box17503_13_gram1516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1516_run0.bind (run row17503Orientation.signs 8 0x976292a1a2517251a941972121a051a87296927692859184954397a1))).map Grid.toRows)
private def box17503_13_gram1516_run8 : Option (Grid 11) := box17503_13_gram1516_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1516_run8_eq : (box17503_13_gram1516_run0.bind (run row17503Orientation.signs 8 0x976292a1a2517251a941972121a051a87296927692859184954397a1)) = box17503_13_gram1516_run8 := by decide +kernel

private def box17503_13_gram1516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1516_run8.bind (run row17503Orientation.signs 6 0x976292a1a2517251a9419721))).map Grid.toRows)
private def box17503_13_gram1516_run16 : Option (Grid 11) := box17503_13_gram1516_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1516_run16_eq : (box17503_13_gram1516_run8.bind (run row17503Orientation.signs 6 0x976292a1a2517251a9419721)) = box17503_13_gram1516_run16 := by decide +kernel

private theorem box17503_13_gram1516_run : box17503_13_gram1515_left.bind (run row17503Orientation.signs 22 0x976292a1a2517251a941972121a051a87296927692859184954397a175a184a154a1a081a2517251a94121a0) = box17503_13_gram1516_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x976292a1a2517251a941972121a051a87296927692859184954397a175a184a154a1a081a2517251a94121a0 box17503_13_gram1516_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x976292a1a2517251a941972121a051a87296927692859184954397a1 box17503_13_gram1516_run8_eq (box17503_13_gram1516_run16_eq))

def box17503_13_gram1516 : Tree 11 := .close 22 0x976292a1a2517251a941972121a051a87296927692859184954397a175a184a154a1a081a2517251a94121a0
private theorem box17503_13_gram1516_checked : box17503_13_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1515_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1516_run (by decide +kernel)

private def box17503_13_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1515_right.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184a943954397a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1517_run0 : Option (Grid 11) := box17503_13_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1517_run0_eq : (box17503_13_gram1515_right.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184a943954397a184a154a1a381a081a941)) = box17503_13_gram1517_run0 := by decide +kernel

private def box17503_13_gram1517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1517_run0.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184))).map Grid.toRows)
private def box17503_13_gram1517_run8 : Option (Grid 11) := box17503_13_gram1517_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1517_run8_eq : (box17503_13_gram1517_run0.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184)) = box17503_13_gram1517_run8 := by decide +kernel

private def box17503_13_gram1517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1517_run8.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a2517251))).map Grid.toRows)
private def box17503_13_gram1517_run16 : Option (Grid 11) := box17503_13_gram1517_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1517_run16_eq : (box17503_13_gram1517_run8.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a2517251)) = box17503_13_gram1517_run16 := by decide +kernel

private def box17503_13_gram1517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1517_run16.bind (run row17503Orientation.signs 2 0x32103297))).map Grid.toRows)
private def box17503_13_gram1517_run24 : Option (Grid 11) := box17503_13_gram1517_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1517_run24_eq : (box17503_13_gram1517_run16.bind (run row17503Orientation.signs 2 0x32103297)) = box17503_13_gram1517_run24 := by decide +kernel

private theorem box17503_13_gram1517_run : box17503_13_gram1515_right.bind (run row17503Orientation.signs 26 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184a943954397a184a154a1a381a081a941) = box17503_13_gram1517_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184a943954397a184a154a1a381a081a941 box17503_13_gram1517_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184 box17503_13_gram1517_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x32103297219772969276976297a192a1a2517251 box17503_13_gram1517_run16_eq (box17503_13_gram1517_run24_eq)))

def box17503_13_gram1517 : Tree 11 := .close 26 0x32103297219772969276976297a192a1a2517251a94121a093a891a851a8729692859184a943954397a184a154a1a381a081a941
private theorem box17503_13_gram1517_checked : box17503_13_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1515_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1517_run (by decide +kernel)

def box17503_13_gram1515 : Tree 11 := .split 26 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a093a875a14381a251a941215053a891a851a850a89384918484a1a381a081 1 10 (107402298732381) box17503_13_gram1516 box17503_13_gram1517
private theorem box17503_13_gram1515_checked : box17503_13_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1514_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1515_run box17503_13_gram1515_left_eq box17503_13_gram1515_right_eq box17503_13_gram1516_checked box17503_13_gram1517_checked

private def box17503_13_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1514_right.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a850a893849184908484a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1518_run0 : Option (Grid 11) := box17503_13_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1518_run0_eq : (box17503_13_gram1514_right.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a850a893849184908484a140a1a381a081)) = box17503_13_gram1518_run0 := by decide +kernel

private def box17503_13_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1518_run0.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a8))).map Grid.toRows)
private def box17503_13_gram1518_run8 : Option (Grid 11) := box17503_13_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1518_run8_eq : (box17503_13_gram1518_run0.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a8)) = box17503_13_gram1518_run8 := by decide +kernel

private def box17503_13_gram1518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1518_run8.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a8))).map Grid.toRows)
private def box17503_13_gram1518_run16 : Option (Grid 11) := box17503_13_gram1518_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1518_run16_eq : (box17503_13_gram1518_run8.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a8)) = box17503_13_gram1518_run16 := by decide +kernel

private def box17503_13_gram1518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1518_run16.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8))).map Grid.toRows)
private def box17503_13_gram1518_run24 : Option (Grid 11) := box17503_13_gram1518_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1518_run24_eq : (box17503_13_gram1518_run16.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8)) = box17503_13_gram1518_run24 := by decide +kernel

private def box17503_13_gram1518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1518_run24.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251))).map Grid.toRows)
private def box17503_13_gram1518_run32 : Option (Grid 11) := box17503_13_gram1518_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1518_run32_eq : (box17503_13_gram1518_run24.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251)) = box17503_13_gram1518_run32 := by decide +kernel

private def box17503_13_gram1518_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1518_run32.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a28590527251))).map Grid.toRows)
private def box17503_13_gram1518_run40 : Option (Grid 11) := box17503_13_gram1518_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1518_run40_eq : (box17503_13_gram1518_run32.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a980a94040989276a28590527251)) = box17503_13_gram1518_run40 := by decide +kernel

private def box17503_13_gram1518_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1518_run40.bind (run row17503Orientation.signs 6 0x908490a2905250a140a1a041))).map Grid.toRows)
private def box17503_13_gram1518_run48 : Option (Grid 11) := box17503_13_gram1518_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1518_run48_eq : (box17503_13_gram1518_run40.bind (run row17503Orientation.signs 6 0x908490a2905250a140a1a041)) = box17503_13_gram1518_run48 := by decide +kernel

private theorem box17503_13_gram1518_run : box17503_13_gram1514_right.bind (run row17503Orientation.signs 54 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a850a893849184908484a140a1a381a081) = box17503_13_gram1518_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a850a893849184908484a140a1a381a081 box17503_13_gram1518_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a8 box17503_13_gram1518_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a8 box17503_13_gram1518_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8 box17503_13_gram1518_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251 box17503_13_gram1518_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a2905250a140a1a0418490a980a94040989276a28590527251 box17503_13_gram1518_run40_eq (box17503_13_gram1518_run48_eq))))))

def box17503_13_gram1518 : Tree 11 := .close 54 0x908490a2905250a140a1a0418490a980a94040989276a2859052725182a021a095a89276a285928597a17251a94182a021a095a8a285918382a093a8a2859543a94182a0a285918382a093a875a154a1a251a941215053a891a851a850a893849184908484a140a1a381a081
private theorem box17503_13_gram1518_checked : box17503_13_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1514_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1518_run (by decide +kernel)

def box17503_13_gram1514 : Tree 11 := .split 8 0x4381903191a89384918484a143818031 8 10 (-57891074134034) box17503_13_gram1515 box17503_13_gram1518
private theorem box17503_13_gram1514_checked : box17503_13_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1510_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1514_run box17503_13_gram1514_left_eq box17503_13_gram1514_right_eq box17503_13_gram1515_checked box17503_13_gram1518_checked

def box17503_13_gram1510 : Tree 11 := .split 5 0x74a1745175a154a151a8 1 8 (188213684013902) box17503_13_gram1511 box17503_13_gram1514
private theorem box17503_13_gram1510_checked : box17503_13_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1509_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1510_run box17503_13_gram1510_left_eq box17503_13_gram1510_right_eq box17503_13_gram1511_checked box17503_13_gram1514_checked

private def box17503_13_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1509_right.bind (run row17503Orientation.signs 8 0x74a17451903175a154a1938191a851a851a4))).map Grid.toRows)
private def box17503_13_gram1519_run0 : Option (Grid 11) := box17503_13_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1519_run0_eq : (box17503_13_gram1509_right.bind (run row17503Orientation.signs 8 0x74a17451903175a154a1938191a851a851a4)) = box17503_13_gram1519_run0 := by decide +kernel

private def box17503_13_gram1519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1519_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_13_gram1519_run8 : Option (Grid 11) := box17503_13_gram1519_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1519_run8_eq : (box17503_13_gram1519_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_13_gram1519_run8 := by decide +kernel

private theorem box17503_13_gram1519_run : box17503_13_gram1509_right.bind (run row17503Orientation.signs 9 0x74a17451903175a154a1938191a851a851a4) = box17503_13_gram1519_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a17451903175a154a1938191a851a851a4 box17503_13_gram1519_run0_eq (box17503_13_gram1519_run8_eq)

private def box17503_13_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1519_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1519_left : Option (Grid 11) := box17503_13_gram1519_leftRows.map Grid.ofRows
private theorem box17503_13_gram1519_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1519_run8 0 0 1 8 (188213684013902) false = box17503_13_gram1519_left := by decide +kernel

private def box17503_13_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1519_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1519_right : Option (Grid 11) := box17503_13_gram1519_rightRows.map Grid.ofRows
private theorem box17503_13_gram1519_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1519_run8 0 0 1 8 (188213684013902) true = box17503_13_gram1519_right := by decide +kernel

private def box17503_13_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1519_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25151a884a1a0818031))).map Grid.toRows)
private def box17503_13_gram1520_run0 : Option (Grid 11) := box17503_13_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1520_run0_eq : (box17503_13_gram1519_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25151a884a1a0818031)) = box17503_13_gram1520_run0 := by decide +kernel

private def box17503_13_gram1520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1520_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1520_run8 : Option (Grid 11) := box17503_13_gram1520_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1520_run8_eq : (box17503_13_gram1520_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram1520_run8 := by decide +kernel

private def box17503_13_gram1520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1520_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1520_run16 : Option (Grid 11) := box17503_13_gram1520_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1520_run16_eq : (box17503_13_gram1520_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram1520_run16 := by decide +kernel

private def box17503_13_gram1520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1520_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram1520_run24 : Option (Grid 11) := box17503_13_gram1520_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1520_run24_eq : (box17503_13_gram1520_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram1520_run24 := by decide +kernel

private theorem box17503_13_gram1520_run : box17503_13_gram1519_left.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25151a884a1a0818031) = box17503_13_gram1520_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25151a884a1a0818031 box17503_13_gram1520_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_13_gram1520_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_13_gram1520_run16_eq (box17503_13_gram1520_run24_eq)))

private def box17503_13_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1520_run24 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1520_left : Option (Grid 11) := box17503_13_gram1520_leftRows.map Grid.ofRows
private theorem box17503_13_gram1520_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1520_run24 0 0 8 10 (-57891074134034) false = box17503_13_gram1520_left := by decide +kernel

private def box17503_13_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1520_run24 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1520_right : Option (Grid 11) := box17503_13_gram1520_rightRows.map Grid.ofRows
private theorem box17503_13_gram1520_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1520_run24 0 0 8 10 (-57891074134034) true = box17503_13_gram1520_right := by decide +kernel

private def box17503_13_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1520_left.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1521_run0 : Option (Grid 11) := box17503_13_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1521_run0_eq : (box17503_13_gram1520_left.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a850a8a285918484a140a1a381a08182a0)) = box17503_13_gram1521_run0 := by decide +kernel

private def box17503_13_gram1521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1521_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a8))).map Grid.toRows)
private def box17503_13_gram1521_run8 : Option (Grid 11) := box17503_13_gram1521_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1521_run8_eq : (box17503_13_gram1521_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a8)) = box17503_13_gram1521_run8 := by decide +kernel

private def box17503_13_gram1521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1521_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a1))).map Grid.toRows)
private def box17503_13_gram1521_run16 : Option (Grid 11) := box17503_13_gram1521_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1521_run16_eq : (box17503_13_gram1521_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a1)) = box17503_13_gram1521_run16 := by decide +kernel

private def box17503_13_gram1521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1521_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a980431040989052))).map Grid.toRows)
private def box17503_13_gram1521_run24 : Option (Grid 11) := box17503_13_gram1521_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1521_run24_eq : (box17503_13_gram1521_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276928597a491a4a9439543a980431040989052)) = box17503_13_gram1521_run24 := by decide +kernel

private def box17503_13_gram1521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1521_run24.bind (run row17503Orientation.signs 5 0x21a921a7729692769285))).map Grid.toRows)
private def box17503_13_gram1521_run32 : Option (Grid 11) := box17503_13_gram1521_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1521_run32_eq : (box17503_13_gram1521_run24.bind (run row17503Orientation.signs 5 0x21a921a7729692769285)) = box17503_13_gram1521_run32 := by decide +kernel

private theorem box17503_13_gram1521_run : box17503_13_gram1520_left.bind (run row17503Orientation.signs 37 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a850a8a285918484a140a1a381a08182a0) = box17503_13_gram1521_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a850a8a285918484a140a1a381a08182a0 box17503_13_gram1521_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a8 box17503_13_gram1521_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a1 box17503_13_gram1521_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a772969276928597a491a4a9439543a980431040989052 box17503_13_gram1521_run24_eq (box17503_13_gram1521_run32_eq))))

def box17503_13_gram1521 : Tree 11 := .close 37 0x21a921a772969276928597a491a4a9439543a98043104098905292859543725121a093a8a285a94375a154a193814381a94182a053a891a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_13_gram1521_checked : box17503_13_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1520_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1521_run (by decide +kernel)

private def box17503_13_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1520_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a853a891a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_13_gram1522_run0 : Option (Grid 11) := box17503_13_gram1522_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1522_run0_eq : (box17503_13_gram1520_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a853a891a851a850a8918484a1a381a081)) = box17503_13_gram1522_run0 := by decide +kernel

private def box17503_13_gram1522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1522_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a8))).map Grid.toRows)
private def box17503_13_gram1522_run8 : Option (Grid 11) := box17503_13_gram1522_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1522_run8_eq : (box17503_13_gram1522_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a8)) = box17503_13_gram1522_run8 := by decide +kernel

private def box17503_13_gram1522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1522_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a095a8a2859285a943))).map Grid.toRows)
private def box17503_13_gram1522_run16 : Option (Grid 11) := box17503_13_gram1522_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1522_run16_eq : (box17503_13_gram1522_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a095a8a2859285a943)) = box17503_13_gram1522_run16 := by decide +kernel

private def box17503_13_gram1522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1522_run16.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041))).map Grid.toRows)
private def box17503_13_gram1522_run24 : Option (Grid 11) := box17503_13_gram1522_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1522_run24_eq : (box17503_13_gram1522_run16.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041)) = box17503_13_gram1522_run24 := by decide +kernel

private theorem box17503_13_gram1522_run : box17503_13_gram1520_right.bind (run row17503Orientation.signs 29 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a853a891a851a850a8918484a1a381a081) = box17503_13_gram1522_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a853a891a851a850a8918484a1a381a081 box17503_13_gram1522_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a8 box17503_13_gram1522_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905250a140a1a04140989285905282a095a8a2859285a943 box17503_13_gram1522_run16_eq (box17503_13_gram1522_run24_eq)))

def box17503_13_gram1522 : Tree 11 := .close 29 0x8094905250a140a1a04140989285905282a095a8a2859285a943954382a093a8a28554a1a94182a095a853a891a851a850a8918484a1a381a081
private theorem box17503_13_gram1522_checked : box17503_13_gram1522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1520_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1522_run (by decide +kernel)

def box17503_13_gram1520 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25151a884a1a0818031 8 10 (-57891074134034) box17503_13_gram1521 box17503_13_gram1522
private theorem box17503_13_gram1520_checked : box17503_13_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1519_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1520_run box17503_13_gram1520_left_eq box17503_13_gram1520_right_eq box17503_13_gram1521_checked box17503_13_gram1522_checked

private def box17503_13_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1519_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_13_gram1523_run0 : Option (Grid 11) := box17503_13_gram1523_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1523_run0_eq : (box17503_13_gram1519_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a884a1a3818031)) = box17503_13_gram1523_run0 := by decide +kernel

private def box17503_13_gram1523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1523_run0.bind (run row17503Orientation.signs 3 0x954354a19381))).map Grid.toRows)
private def box17503_13_gram1523_run8 : Option (Grid 11) := box17503_13_gram1523_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1523_run8_eq : (box17503_13_gram1523_run0.bind (run row17503Orientation.signs 3 0x954354a19381)) = box17503_13_gram1523_run8 := by decide +kernel

private theorem box17503_13_gram1523_run : box17503_13_gram1519_right.bind (run row17503Orientation.signs 11 0x954354a193814381a94153a891a851a884a1a3818031) = box17503_13_gram1523_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a193814381a94153a891a851a884a1a3818031 box17503_13_gram1523_run0_eq (box17503_13_gram1523_run8_eq)

private def box17503_13_gram1523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1523_run8 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1523_left : Option (Grid 11) := box17503_13_gram1523_leftRows.map Grid.ofRows
private theorem box17503_13_gram1523_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1523_run8 0 0 8 10 (-57891074134034) false = box17503_13_gram1523_left := by decide +kernel

private def box17503_13_gram1523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1523_run8 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1523_right : Option (Grid 11) := box17503_13_gram1523_rightRows.map Grid.ofRows
private theorem box17503_13_gram1523_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1523_run8 0 0 8 10 (-57891074134034) true = box17503_13_gram1523_right := by decide +kernel

private def box17503_13_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1523_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a851a890a850a8a94387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram1524_run0 : Option (Grid 11) := box17503_13_gram1524_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1524_run0_eq : (box17503_13_gram1523_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a851a890a850a8a94387a184a1a381a081)) = box17503_13_gram1524_run0 := by decide +kernel

private def box17503_13_gram1524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1524_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a8))).map Grid.toRows)
private def box17503_13_gram1524_run8 : Option (Grid 11) := box17503_13_gram1524_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1524_run8_eq : (box17503_13_gram1524_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a8)) = box17503_13_gram1524_run8 := by decide +kernel

private def box17503_13_gram1524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1524_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a251))).map Grid.toRows)
private def box17503_13_gram1524_run16 : Option (Grid 11) := box17503_13_gram1524_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1524_run16_eq : (box17503_13_gram1524_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a251)) = box17503_13_gram1524_run16 := by decide +kernel

private def box17503_13_gram1524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1524_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a0))).map Grid.toRows)
private def box17503_13_gram1524_run24 : Option (Grid 11) := box17503_13_gram1524_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1524_run24_eq : (box17503_13_gram1524_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a0)) = box17503_13_gram1524_run24 := by decide +kernel

private def box17503_13_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1524_run24.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_13_gram1524_run32 : Option (Grid 11) := box17503_13_gram1524_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1524_run32_eq : (box17503_13_gram1524_run24.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_13_gram1524_run32 := by decide +kernel

private theorem box17503_13_gram1524_run : box17503_13_gram1523_left.bind (run row17503Orientation.signs 36 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a851a890a850a8a94387a184a1a381a081) = box17503_13_gram1524_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a851a890a850a8a94387a184a1a381a081 box17503_13_gram1524_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a8 box17503_13_gram1524_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a251 box17503_13_gram1524_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a0 box17503_13_gram1524_run24_eq (box17503_13_gram1524_run32_eq))))

private def box17503_13_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1524_run32 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1524_left : Option (Grid 11) := box17503_13_gram1524_leftRows.map Grid.ofRows
private theorem box17503_13_gram1524_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1524_run32 0 0 1 10 (119780104881968) false = box17503_13_gram1524_left := by decide +kernel

private def box17503_13_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1524_run32 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1524_right : Option (Grid 11) := box17503_13_gram1524_rightRows.map Grid.ofRows
private theorem box17503_13_gram1524_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1524_run32 0 0 1 10 (119780104881968) true = box17503_13_gram1524_right := by decide +kernel

private def box17503_13_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1524_left.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3a94375a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1525_run0 : Option (Grid 11) := box17503_13_gram1525_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1525_run0_eq : (box17503_13_gram1524_left.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3a94375a184a140a1a381a081a25121a0)) = box17503_13_gram1525_run0 := by decide +kernel

private def box17503_13_gram1525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1525_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3))).map Grid.toRows)
private def box17503_13_gram1525_run8 : Option (Grid 11) := box17503_13_gram1525_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1525_run8_eq : (box17503_13_gram1525_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3)) = box17503_13_gram1525_run8 := by decide +kernel

private def box17503_13_gram1525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1525_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a25172515031))).map Grid.toRows)
private def box17503_13_gram1525_run16 : Option (Grid 11) := box17503_13_gram1525_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1525_run16_eq : (box17503_13_gram1525_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a25172515031)) = box17503_13_gram1525_run16 := by decide +kernel

private def box17503_13_gram1525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1525_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a8))).map Grid.toRows)
private def box17503_13_gram1525_run24 : Option (Grid 11) := box17503_13_gram1525_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1525_run24_eq : (box17503_13_gram1525_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a8)) = box17503_13_gram1525_run24 := by decide +kernel

private def box17503_13_gram1525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1525_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a94390439052))).map Grid.toRows)
private def box17503_13_gram1525_run32 : Option (Grid 11) := box17503_13_gram1525_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1525_run32_eq : (box17503_13_gram1525_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a94390439052)) = box17503_13_gram1525_run32 := by decide +kernel

private def box17503_13_gram1525_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1525_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8))).map Grid.toRows)
private def box17503_13_gram1525_run40 : Option (Grid 11) := box17503_13_gram1525_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1525_run40_eq : (box17503_13_gram1525_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8)) = box17503_13_gram1525_run40 := by decide +kernel

private def box17503_13_gram1525_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1525_run40.bind (run row17503Orientation.signs 7 0x943292a142a1a2914381a2514251))).map Grid.toRows)
private def box17503_13_gram1525_run48 : Option (Grid 11) := box17503_13_gram1525_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1525_run48_eq : (box17503_13_gram1525_run40.bind (run row17503Orientation.signs 7 0x943292a142a1a2914381a2514251)) = box17503_13_gram1525_run48 := by decide +kernel

private theorem box17503_13_gram1525_run : box17503_13_gram1524_left.bind (run row17503Orientation.signs 55 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3a94375a184a140a1a381a081a25121a0) = box17503_13_gram1525_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3a94375a184a140a1a381a081a25121a0 box17503_13_gram1525_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3 box17503_13_gram1525_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a25172515031 box17503_13_gram1525_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a8 box17503_13_gram1525_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a94390439052 box17503_13_gram1525_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8 box17503_13_gram1525_run40_eq (box17503_13_gram1525_run48_eq))))))

def box17503_13_gram1525 : Tree 11 := .close 55 0x943292a142a1a2914381a2514251a921849091302130321032a921a993a8a2984298927682959285a9439043905292a1a251725182a021a097a895a893a89276a94387a175a14381a2517251503121a097a893a853a851a850a8918487a3a94375a184a140a1a381a081a25121a0
private theorem box17503_13_gram1525_checked : box17503_13_gram1525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1524_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1525_run (by decide +kernel)

private def box17503_13_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1524_right.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1526_run0 : Option (Grid 11) := box17503_13_gram1526_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1526_run0_eq : (box17503_13_gram1524_right.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a851a850a89184a94384a140a1a381a081)) = box17503_13_gram1526_run0 := by decide +kernel

private def box17503_13_gram1526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1526_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a8))).map Grid.toRows)
private def box17503_13_gram1526_run8 : Option (Grid 11) := box17503_13_gram1526_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1526_run8_eq : (box17503_13_gram1526_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a8)) = box17503_13_gram1526_run8 := by decide +kernel

private def box17503_13_gram1526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1526_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a943))).map Grid.toRows)
private def box17503_13_gram1526_run16 : Option (Grid 11) := box17503_13_gram1526_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1526_run16_eq : (box17503_13_gram1526_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a943)) = box17503_13_gram1526_run16 := by decide +kernel

private def box17503_13_gram1526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1526_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a041))).map Grid.toRows)
private def box17503_13_gram1526_run24 : Option (Grid 11) := box17503_13_gram1526_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1526_run24_eq : (box17503_13_gram1526_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a041)) = box17503_13_gram1526_run24 := by decide +kernel

private def box17503_13_gram1526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1526_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043))).map Grid.toRows)
private def box17503_13_gram1526_run32 : Option (Grid 11) := box17503_13_gram1526_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1526_run32_eq : (box17503_13_gram1526_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043)) = box17503_13_gram1526_run32 := by decide +kernel

private def box17503_13_gram1526_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1526_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a0))).map Grid.toRows)
private def box17503_13_gram1526_run40 : Option (Grid 11) := box17503_13_gram1526_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1526_run40_eq : (box17503_13_gram1526_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a14381a2514251a94121a0)) = box17503_13_gram1526_run40 := by decide +kernel

private def box17503_13_gram1526_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1526_run40.bind (run row17503Orientation.signs 2 0x31203254))).map Grid.toRows)
private def box17503_13_gram1526_run48 : Option (Grid 11) := box17503_13_gram1526_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1526_run48_eq : (box17503_13_gram1526_run40.bind (run row17503Orientation.signs 2 0x31203254)) = box17503_13_gram1526_run48 := by decide +kernel

private theorem box17503_13_gram1526_run : box17503_13_gram1524_right.bind (run row17503Orientation.signs 50 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a851a850a89184a94384a140a1a381a081) = box17503_13_gram1526_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a851a850a89184a94384a140a1a381a081 box17503_13_gram1526_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a8 box17503_13_gram1526_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a943 box17503_13_gram1526_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a041 box17503_13_gram1526_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043 box17503_13_gram1526_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x312032542154429392a14381a2514251a94121a0 box17503_13_gram1526_run40_eq (box17503_13_gram1526_run48_eq))))))

def box17503_13_gram1526 : Tree 11 := .close 50 0x312032542154429392a14381a2514251a94121a08490918091303210429882a5a2859043905292a1a251502121a093a850a8a04140988295905292a1a25121a095a8a94354a14381a251503121a093a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_13_gram1526_checked : box17503_13_gram1526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1524_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1526_run (by decide +kernel)

def box17503_13_gram1524 : Tree 11 := .split 36 0xa25121a0a25121a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a25121a0a25121a0a25121a0a25121504381503153a851a890a850a8a94387a184a1a381a081 1 10 (119780104881968) box17503_13_gram1525 box17503_13_gram1526
private theorem box17503_13_gram1524_checked : box17503_13_gram1524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1523_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1524_run box17503_13_gram1524_left_eq box17503_13_gram1524_right_eq box17503_13_gram1525_checked box17503_13_gram1526_checked

private def box17503_13_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1523_right.bind (run row17503Orientation.signs 8 0x93a887a575a1a251215051a890a850a8a943a081))).map Grid.toRows)
private def box17503_13_gram1527_run0 : Option (Grid 11) := box17503_13_gram1527_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1527_run0_eq : (box17503_13_gram1523_right.bind (run row17503Orientation.signs 8 0x93a887a575a1a251215051a890a850a8a943a081)) = box17503_13_gram1527_run0 := by decide +kernel

private def box17503_13_gram1527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1527_run0.bind (run row17503Orientation.signs 2 0x93a887a5))).map Grid.toRows)
private def box17503_13_gram1527_run8 : Option (Grid 11) := box17503_13_gram1527_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1527_run8_eq : (box17503_13_gram1527_run0.bind (run row17503Orientation.signs 2 0x93a887a5)) = box17503_13_gram1527_run8 := by decide +kernel

private theorem box17503_13_gram1527_run : box17503_13_gram1523_right.bind (run row17503Orientation.signs 10 0x93a887a575a1a251215051a890a850a8a943a081) = box17503_13_gram1527_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a887a575a1a251215051a890a850a8a943a081 box17503_13_gram1527_run0_eq (box17503_13_gram1527_run8_eq)

private def box17503_13_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1527_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1527_left : Option (Grid 11) := box17503_13_gram1527_leftRows.map Grid.ofRows
private theorem box17503_13_gram1527_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1527_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1527_left := by decide +kernel

private def box17503_13_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1527_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1527_right : Option (Grid 11) := box17503_13_gram1527_rightRows.map Grid.ofRows
private theorem box17503_13_gram1527_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1527_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1527_right := by decide +kernel

private def box17503_13_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1527_left.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a89184a94387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1528_run0 : Option (Grid 11) := box17503_13_gram1528_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1528_run0_eq : (box17503_13_gram1527_left.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a89184a94387a184a1a381a081a25121a0)) = box17503_13_gram1528_run0 := by decide +kernel

private def box17503_13_gram1528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1528_run0.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a8))).map Grid.toRows)
private def box17503_13_gram1528_run8 : Option (Grid 11) := box17503_13_gram1528_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1528_run8_eq : (box17503_13_gram1528_run0.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a8)) = box17503_13_gram1528_run8 := by decide +kernel

private def box17503_13_gram1528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1528_run8.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a9439543))).map Grid.toRows)
private def box17503_13_gram1528_run16 : Option (Grid 11) := box17503_13_gram1528_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1528_run16_eq : (box17503_13_gram1528_run8.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a9439543)) = box17503_13_gram1528_run16 := by decide +kernel

private def box17503_13_gram1528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1528_run16.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251))).map Grid.toRows)
private def box17503_13_gram1528_run24 : Option (Grid 11) := box17503_13_gram1528_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1528_run24_eq : (box17503_13_gram1528_run16.bind (run row17503Orientation.signs 8 0x93424210321021a9a29840989276a2859285a943905292a1a2517251)) = box17503_13_gram1528_run24 := by decide +kernel

private def box17503_13_gram1528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1528_run24.bind (run row17503Orientation.signs 6 0x93424210321021a9a2984098))).map Grid.toRows)
private def box17503_13_gram1528_run32 : Option (Grid 11) := box17503_13_gram1528_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1528_run32_eq : (box17503_13_gram1528_run24.bind (run row17503Orientation.signs 6 0x93424210321021a9a2984098)) = box17503_13_gram1528_run32 := by decide +kernel

private theorem box17503_13_gram1528_run : box17503_13_gram1527_left.bind (run row17503Orientation.signs 38 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a89184a94387a184a1a381a081a25121a0) = box17503_13_gram1528_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a89184a94387a184a1a381a081a25121a0 box17503_13_gram1528_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a8 box17503_13_gram1528_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a9439543 box17503_13_gram1528_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x93424210321021a9a29840989276a2859285a943905292a1a2517251 box17503_13_gram1528_run24_eq (box17503_13_gram1528_run32_eq))))

def box17503_13_gram1528 : Tree 11 := .close 38 0x93424210321021a9a29840989276a2859285a943905292a1a2517251425182a021a097a895a893a8a943954375a154a14381a25121a093a851a850a89184a94387a184a1a381a081a25121a0
private theorem box17503_13_gram1528_checked : box17503_13_gram1528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1527_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1528_run (by decide +kernel)

private def box17503_13_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1527_right.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a850a89184a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1529_run0 : Option (Grid 11) := box17503_13_gram1529_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1529_run0_eq : (box17503_13_gram1527_right.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a850a89184a94384a154a140a1a381a081)) = box17503_13_gram1529_run0 := by decide +kernel

private def box17503_13_gram1529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1529_run0.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a8))).map Grid.toRows)
private def box17503_13_gram1529_run8 : Option (Grid 11) := box17503_13_gram1529_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1529_run8_eq : (box17503_13_gram1529_run0.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a8)) = box17503_13_gram1529_run8 := by decide +kernel

private def box17503_13_gram1529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1529_run8.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8))).map Grid.toRows)
private def box17503_13_gram1529_run16 : Option (Grid 11) := box17503_13_gram1529_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1529_run16_eq : (box17503_13_gram1529_run8.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8)) = box17503_13_gram1529_run16 := by decide +kernel

private def box17503_13_gram1529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1529_run16.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a8429840988295))).map Grid.toRows)
private def box17503_13_gram1529_run24 : Option (Grid 11) := box17503_13_gram1529_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1529_run24_eq : (box17503_13_gram1529_run16.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a8429840988295)) = box17503_13_gram1529_run24 := by decide +kernel

private def box17503_13_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1529_run24.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0))).map Grid.toRows)
private def box17503_13_gram1529_run32 : Option (Grid 11) := box17503_13_gram1529_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1529_run32_eq : (box17503_13_gram1529_run24.bind (run row17503Orientation.signs 8 0x5420421050a8409821544293905292a150a1a251a941a04121a0)) = box17503_13_gram1529_run32 := by decide +kernel

private def box17503_13_gram1529_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1529_run32.bind (run row17503Orientation.signs 5 0x5420421050a840982154))).map Grid.toRows)
private def box17503_13_gram1529_run40 : Option (Grid 11) := box17503_13_gram1529_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1529_run40_eq : (box17503_13_gram1529_run32.bind (run row17503Orientation.signs 5 0x5420421050a840982154)) = box17503_13_gram1529_run40 := by decide +kernel

private theorem box17503_13_gram1529_run : box17503_13_gram1527_right.bind (run row17503Orientation.signs 45 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a850a89184a94384a154a140a1a381a081) = box17503_13_gram1529_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a850a89184a94384a154a140a1a381a081 box17503_13_gram1529_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a8 box17503_13_gram1529_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8 box17503_13_gram1529_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a8429840988295 box17503_13_gram1529_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x5420421050a8409821544293905292a150a1a251a941a04121a0 box17503_13_gram1529_run32_eq (box17503_13_gram1529_run40_eq)))))

def box17503_13_gram1529 : Tree 11 := .close 45 0x5420421050a8409821544293905292a150a1a251a941a04121a0918091304310321093a842984098829592859043905292a1a25182a021a095a8a9434381a251503121a093a853a851a850a89184a94384a154a140a1a381a081
private theorem box17503_13_gram1529_checked : box17503_13_gram1529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1527_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1529_run (by decide +kernel)

def box17503_13_gram1527 : Tree 11 := .split 10 0x93a887a575a1a251215051a890a850a8a943a081 1 10 (119780104881968) box17503_13_gram1528 box17503_13_gram1529
private theorem box17503_13_gram1527_checked : box17503_13_gram1527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1523_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1527_run box17503_13_gram1527_left_eq box17503_13_gram1527_right_eq box17503_13_gram1528_checked box17503_13_gram1529_checked

def box17503_13_gram1523 : Tree 11 := .split 11 0x954354a193814381a94153a891a851a884a1a3818031 8 10 (-57891074134034) box17503_13_gram1524 box17503_13_gram1527
private theorem box17503_13_gram1523_checked : box17503_13_gram1523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1519_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1523_run box17503_13_gram1523_left_eq box17503_13_gram1523_right_eq box17503_13_gram1524_checked box17503_13_gram1527_checked

def box17503_13_gram1519 : Tree 11 := .split 9 0x74a17451903175a154a1938191a851a851a4 1 8 (188213684013902) box17503_13_gram1520 box17503_13_gram1523
private theorem box17503_13_gram1519_checked : box17503_13_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1509_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1519_run box17503_13_gram1519_left_eq box17503_13_gram1519_right_eq box17503_13_gram1520_checked box17503_13_gram1523_checked

def box17503_13_gram1509 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1510 box17503_13_gram1519
theorem box17503_13_gram1509_checked : box17503_13_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1479_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1509_run box17503_13_gram1509_left_eq box17503_13_gram1509_right_eq box17503_13_gram1510_checked box17503_13_gram1519_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
