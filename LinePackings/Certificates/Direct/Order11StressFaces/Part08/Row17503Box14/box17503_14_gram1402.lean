module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram1402_run : box17503_14_gram1401_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1401_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1401_left

private def box17503_14_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1401_left 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1402_left : Option (Grid 11) := box17503_14_gram1402_leftRows.map Grid.ofRows
private theorem box17503_14_gram1402_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1401_left 0 0 1 8 (128795131357800) false = box17503_14_gram1402_left := by decide +kernel

private def box17503_14_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1401_left 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1402_right : Option (Grid 11) := box17503_14_gram1402_rightRows.map Grid.ofRows
private theorem box17503_14_gram1402_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1401_left 0 0 1 8 (128795131357800) true = box17503_14_gram1402_right := by decide +kernel

private def box17503_14_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1402_left.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_14_gram1403_run0 : Option (Grid 11) := box17503_14_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1403_run0_eq : (box17503_14_gram1402_left.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031)) = box17503_14_gram1403_run0 := by decide +kernel

private theorem box17503_14_gram1403_run : box17503_14_gram1402_left.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031) = box17503_14_gram1403_run0 :=
  box17503_14_gram1403_run0_eq

private def box17503_14_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1403_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1403_left : Option (Grid 11) := box17503_14_gram1403_leftRows.map Grid.ofRows
private theorem box17503_14_gram1403_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1403_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1403_left := by decide +kernel

private def box17503_14_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1403_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1403_right : Option (Grid 11) := box17503_14_gram1403_rightRows.map Grid.ofRows
private theorem box17503_14_gram1403_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1403_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1403_right := by decide +kernel

private def box17503_14_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1403_left.bind (run row17503Orientation.signs 2 0xa0819041))).map Grid.toRows)
private def box17503_14_gram1404_run0 : Option (Grid 11) := box17503_14_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1404_run0_eq : (box17503_14_gram1403_left.bind (run row17503Orientation.signs 2 0xa0819041)) = box17503_14_gram1404_run0 := by decide +kernel

private theorem box17503_14_gram1404_run : box17503_14_gram1403_left.bind (run row17503Orientation.signs 2 0xa0819041) = box17503_14_gram1404_run0 :=
  box17503_14_gram1404_run0_eq

private def box17503_14_gram1404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1404_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1404_left : Option (Grid 11) := box17503_14_gram1404_leftRows.map Grid.ofRows
private theorem box17503_14_gram1404_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1404_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1404_left := by decide +kernel

private def box17503_14_gram1404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1404_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1404_right : Option (Grid 11) := box17503_14_gram1404_rightRows.map Grid.ofRows
private theorem box17503_14_gram1404_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1404_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1404_right := by decide +kernel

private def box17503_14_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1404_left.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8))).map Grid.toRows)
private def box17503_14_gram1405_run0 : Option (Grid 11) := box17503_14_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1405_run0_eq : (box17503_14_gram1404_left.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8)) = box17503_14_gram1405_run0 := by decide +kernel

private def box17503_14_gram1405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1405_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184))).map Grid.toRows)
private def box17503_14_gram1405_run8 : Option (Grid 11) := box17503_14_gram1405_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1405_run8_eq : (box17503_14_gram1405_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184)) = box17503_14_gram1405_run8 := by decide +kernel

private def box17503_14_gram1405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1405_run8.bind (run row17503Orientation.signs 5 0x809490a2a94191809052))).map Grid.toRows)
private def box17503_14_gram1405_run16 : Option (Grid 11) := box17503_14_gram1405_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1405_run16_eq : (box17503_14_gram1405_run8.bind (run row17503Orientation.signs 5 0x809490a2a94191809052)) = box17503_14_gram1405_run16 := by decide +kernel

private theorem box17503_14_gram1405_run : box17503_14_gram1404_left.bind (run row17503Orientation.signs 21 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8) = box17503_14_gram1405_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8 box17503_14_gram1405_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184 box17503_14_gram1405_run8_eq (box17503_14_gram1405_run16_eq))

def box17503_14_gram1405 : Tree 11 := .close 21 0x809490a2a9419180905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8
private theorem box17503_14_gram1405_checked : box17503_14_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1404_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1405_run (by decide +kernel)

private def box17503_14_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1404_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a091849084a25184a051a850a8a081408184a0))).map Grid.toRows)
private def box17503_14_gram1406_run0 : Option (Grid 11) := box17503_14_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1406_run0_eq : (box17503_14_gram1404_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a091849084a25184a051a850a8a081408184a0)) = box17503_14_gram1406_run0 := by decide +kernel

private def box17503_14_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1406_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a09184))).map Grid.toRows)
private def box17503_14_gram1406_run8 : Option (Grid 11) := box17503_14_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1406_run8_eq : (box17503_14_gram1406_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a09184)) = box17503_14_gram1406_run8 := by decide +kernel

private def box17503_14_gram1406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1406_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1))).map Grid.toRows)
private def box17503_14_gram1406_run16 : Option (Grid 11) := box17503_14_gram1406_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1406_run16_eq : (box17503_14_gram1406_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1)) = box17503_14_gram1406_run16 := by decide +kernel

private theorem box17503_14_gram1406_run : box17503_14_gram1404_right.bind (run row17503Orientation.signs 24 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a091849084a25184a051a850a8a081408184a0) = box17503_14_gram1406_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a091849084a25184a051a850a8a081408184a0 box17503_14_gram1406_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a09184 box17503_14_gram1406_run8_eq (box17503_14_gram1406_run16_eq))

def box17503_14_gram1406 : Tree 11 := .close 24 0x809490a2905292a1a940a285905292a1a981408182a021a09580a28582a091849084a25184a051a850a8a081408184a0
private theorem box17503_14_gram1406_checked : box17503_14_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1404_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1406_run (by decide +kernel)

def box17503_14_gram1404 : Tree 11 := .split 2 0xa0819041 8 10 (-89710961707705) box17503_14_gram1405 box17503_14_gram1406
private theorem box17503_14_gram1404_checked : box17503_14_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1403_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1404_run box17503_14_gram1404_left_eq box17503_14_gram1404_right_eq box17503_14_gram1405_checked box17503_14_gram1406_checked

private def box17503_14_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1403_right.bind (run row17503Orientation.signs 2 0x9041a041))).map Grid.toRows)
private def box17503_14_gram1407_run0 : Option (Grid 11) := box17503_14_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1407_run0_eq : (box17503_14_gram1403_right.bind (run row17503Orientation.signs 2 0x9041a041)) = box17503_14_gram1407_run0 := by decide +kernel

private theorem box17503_14_gram1407_run : box17503_14_gram1403_right.bind (run row17503Orientation.signs 2 0x9041a041) = box17503_14_gram1407_run0 :=
  box17503_14_gram1407_run0_eq

private def box17503_14_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1407_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1407_left : Option (Grid 11) := box17503_14_gram1407_leftRows.map Grid.ofRows
private theorem box17503_14_gram1407_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1407_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1407_left := by decide +kernel

private def box17503_14_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1407_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1407_right : Option (Grid 11) := box17503_14_gram1407_rightRows.map Grid.ofRows
private theorem box17503_14_gram1407_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1407_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1407_right := by decide +kernel

private def box17503_14_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1407_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25184a053a851a8))).map Grid.toRows)
private def box17503_14_gram1408_run0 : Option (Grid 11) := box17503_14_gram1408_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1408_run0_eq : (box17503_14_gram1407_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25184a053a851a8)) = box17503_14_gram1408_run0 := by decide +kernel

private def box17503_14_gram1408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1408_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_14_gram1408_run8 : Option (Grid 11) := box17503_14_gram1408_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1408_run8_eq : (box17503_14_gram1408_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_14_gram1408_run8 := by decide +kernel

private theorem box17503_14_gram1408_run : box17503_14_gram1407_left.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a054a1a25184a053a851a8) = box17503_14_gram1408_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a054a1a25184a053a851a8 box17503_14_gram1408_run0_eq (box17503_14_gram1408_run8_eq)

private def box17503_14_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1408_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1408_left : Option (Grid 11) := box17503_14_gram1408_leftRows.map Grid.ofRows
private theorem box17503_14_gram1408_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1408_run8 0 0 1 8 (116816701597386) false = box17503_14_gram1408_left := by decide +kernel

private def box17503_14_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1408_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1408_right : Option (Grid 11) := box17503_14_gram1408_rightRows.map Grid.ofRows
private theorem box17503_14_gram1408_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1408_run8 0 0 1 8 (116816701597386) true = box17503_14_gram1408_right := by decide +kernel

private def box17503_14_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1408_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_14_gram1409_run0 : Option (Grid 11) := box17503_14_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1409_run0_eq : (box17503_14_gram1408_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a0958050a89184908484a1a08140818031)) = box17503_14_gram1409_run0 := by decide +kernel

private def box17503_14_gram1409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1409_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a0))).map Grid.toRows)
private def box17503_14_gram1409_run8 : Option (Grid 11) := box17503_14_gram1409_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1409_run8_eq : (box17503_14_gram1409_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a0)) = box17503_14_gram1409_run8 := by decide +kernel

private theorem box17503_14_gram1409_run : box17503_14_gram1408_left.bind (run row17503Orientation.signs 16 0x908490a2905292a1a981408184a021a0958050a89184908484a1a08140818031) = box17503_14_gram1409_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x908490a2905292a1a981408184a021a0958050a89184908484a1a08140818031 box17503_14_gram1409_run0_eq (box17503_14_gram1409_run8_eq)

def box17503_14_gram1409 : Tree 11 := .close 16 0x908490a2905292a1a981408184a021a0958050a89184908484a1a08140818031
private theorem box17503_14_gram1409_checked : box17503_14_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1408_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1409_run (by decide +kernel)

private def box17503_14_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1408_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram1410_run0 : Option (Grid 11) := box17503_14_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1410_run0_eq : (box17503_14_gram1408_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_14_gram1410_run0 := by decide +kernel

private def box17503_14_gram1410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1410_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_14_gram1410_run8 : Option (Grid 11) := box17503_14_gram1410_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1410_run8_eq : (box17503_14_gram1410_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_14_gram1410_run8 := by decide +kernel

private theorem box17503_14_gram1410_run : box17503_14_gram1408_right.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031) = box17503_14_gram1410_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031 box17503_14_gram1410_run0_eq (box17503_14_gram1410_run8_eq)

def box17503_14_gram1410 : Tree 11 := .close 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_14_gram1410_checked : box17503_14_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1408_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1410_run (by decide +kernel)

def box17503_14_gram1408 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a054a1a25184a053a851a8 1 8 (116816701597386) box17503_14_gram1409 box17503_14_gram1410
private theorem box17503_14_gram1408_checked : box17503_14_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1407_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1408_run box17503_14_gram1408_left_eq box17503_14_gram1408_right_eq box17503_14_gram1409_checked box17503_14_gram1410_checked

private def box17503_14_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1407_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a0a25151a850a8a081))).map Grid.toRows)
private def box17503_14_gram1411_run0 : Option (Grid 11) := box17503_14_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1411_run0_eq : (box17503_14_gram1407_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a0a25151a850a8a081)) = box17503_14_gram1411_run0 := by decide +kernel

private def box17503_14_gram1411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1411_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0))).map Grid.toRows)
private def box17503_14_gram1411_run8 : Option (Grid 11) := box17503_14_gram1411_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1411_run8_eq : (box17503_14_gram1411_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0)) = box17503_14_gram1411_run8 := by decide +kernel

private def box17503_14_gram1411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1411_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a940a285905292a1a98182a0))).map Grid.toRows)
private def box17503_14_gram1411_run16 : Option (Grid 11) := box17503_14_gram1411_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1411_run16_eq : (box17503_14_gram1411_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a940a285905292a1a98182a0)) = box17503_14_gram1411_run16 := by decide +kernel

private def box17503_14_gram1411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1411_run16.bind (run row17503Orientation.signs 4 0x90a2a092905292a1))).map Grid.toRows)
private def box17503_14_gram1411_run24 : Option (Grid 11) := box17503_14_gram1411_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1411_run24_eq : (box17503_14_gram1411_run16.bind (run row17503Orientation.signs 4 0x90a2a092905292a1)) = box17503_14_gram1411_run24 := by decide +kernel

private theorem box17503_14_gram1411_run : box17503_14_gram1407_right.bind (run row17503Orientation.signs 28 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a0a25151a850a8a081) = box17503_14_gram1411_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a0a25151a850a8a081 box17503_14_gram1411_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0 box17503_14_gram1411_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a092905292a190819180a940a285905292a1a98182a0 box17503_14_gram1411_run16_eq (box17503_14_gram1411_run24_eq)))

def box17503_14_gram1411 : Tree 11 := .close 28 0x90a2a092905292a190819180a940a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a0a25151a850a8a081
private theorem box17503_14_gram1411_checked : box17503_14_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1407_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1411_run (by decide +kernel)

def box17503_14_gram1407 : Tree 11 := .split 2 0x9041a041 8 10 (-89710961707705) box17503_14_gram1408 box17503_14_gram1411
private theorem box17503_14_gram1407_checked : box17503_14_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1403_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1407_run box17503_14_gram1407_left_eq box17503_14_gram1407_right_eq box17503_14_gram1408_checked box17503_14_gram1411_checked

def box17503_14_gram1403 : Tree 11 := .split 6 0xa0814081a08384a1a3818031 1 10 (139024183135517) box17503_14_gram1404 box17503_14_gram1407
private theorem box17503_14_gram1403_checked : box17503_14_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1402_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1403_run box17503_14_gram1403_left_eq box17503_14_gram1403_right_eq box17503_14_gram1404_checked box17503_14_gram1407_checked

private def box17503_14_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1402_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram1412_run0 : Option (Grid 11) := box17503_14_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1412_run0_eq : (box17503_14_gram1402_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1412_run0 := by decide +kernel

private theorem box17503_14_gram1412_run : box17503_14_gram1402_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1412_run0 :=
  box17503_14_gram1412_run0_eq

private def box17503_14_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1412_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1412_left : Option (Grid 11) := box17503_14_gram1412_leftRows.map Grid.ofRows
private theorem box17503_14_gram1412_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1412_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1412_left := by decide +kernel

private def box17503_14_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1412_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1412_right : Option (Grid 11) := box17503_14_gram1412_rightRows.map Grid.ofRows
private theorem box17503_14_gram1412_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1412_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1412_right := by decide +kernel

private def box17503_14_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1412_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_14_gram1413_run0 : Option (Grid 11) := box17503_14_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1413_run0_eq : (box17503_14_gram1412_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_14_gram1413_run0 := by decide +kernel

private theorem box17503_14_gram1413_run : box17503_14_gram1412_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_14_gram1413_run0 :=
  box17503_14_gram1413_run0_eq

private def box17503_14_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1413_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1413_left : Option (Grid 11) := box17503_14_gram1413_leftRows.map Grid.ofRows
private theorem box17503_14_gram1413_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1413_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1413_left := by decide +kernel

private def box17503_14_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1413_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1413_right : Option (Grid 11) := box17503_14_gram1413_rightRows.map Grid.ofRows
private theorem box17503_14_gram1413_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1413_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1413_right := by decide +kernel

private def box17503_14_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1413_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_14_gram1414_run0 : Option (Grid 11) := box17503_14_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1414_run0_eq : (box17503_14_gram1413_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_14_gram1414_run0 := by decide +kernel

private theorem box17503_14_gram1414_run : box17503_14_gram1413_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_14_gram1414_run0 :=
  box17503_14_gram1414_run0_eq

private def box17503_14_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1414_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1414_left : Option (Grid 11) := box17503_14_gram1414_leftRows.map Grid.ofRows
private theorem box17503_14_gram1414_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1414_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1414_left := by decide +kernel

private def box17503_14_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1414_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1414_right : Option (Grid 11) := box17503_14_gram1414_rightRows.map Grid.ofRows
private theorem box17503_14_gram1414_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1414_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1414_right := by decide +kernel

private def box17503_14_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1414_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a1a98193814381408182a053a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram1415_run0 : Option (Grid 11) := box17503_14_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1415_run0_eq : (box17503_14_gram1414_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a1a98193814381408182a053a850a8918484a1a0818031)) = box17503_14_gram1415_run0 := by decide +kernel

private def box17503_14_gram1415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1415_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a1a98193814381))).map Grid.toRows)
private def box17503_14_gram1415_run8 : Option (Grid 11) := box17503_14_gram1415_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1415_run8_eq : (box17503_14_gram1415_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a1a98193814381)) = box17503_14_gram1415_run8 := by decide +kernel

private def box17503_14_gram1415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1415_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_14_gram1415_run16 : Option (Grid 11) := box17503_14_gram1415_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1415_run16_eq : (box17503_14_gram1415_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_14_gram1415_run16 := by decide +kernel

private theorem box17503_14_gram1415_run : box17503_14_gram1414_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a28582a0a285954354a1a98193814381408182a053a850a8918484a1a0818031) = box17503_14_gram1415_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a28582a0a285954354a1a98193814381408182a053a850a8918484a1a0818031 box17503_14_gram1415_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a28582a0a285954354a1a98193814381 box17503_14_gram1415_run8_eq (box17503_14_gram1415_run16_eq))

def box17503_14_gram1415 : Tree 11 := .close 21 0x809490a2905292a121a0a28582a0a285954354a1a98193814381408182a053a850a8918484a1a0818031
private theorem box17503_14_gram1415_checked : box17503_14_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1414_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1415_run (by decide +kernel)

private def box17503_14_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1414_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram1416_run0 : Option (Grid 11) := box17503_14_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1416_run0_eq : (box17503_14_gram1414_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031)) = box17503_14_gram1416_run0 := by decide +kernel

private def box17503_14_gram1416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1416_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a8))).map Grid.toRows)
private def box17503_14_gram1416_run8 : Option (Grid 11) := box17503_14_gram1416_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1416_run8_eq : (box17503_14_gram1416_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a8)) = box17503_14_gram1416_run8 := by decide +kernel

private def box17503_14_gram1416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1416_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943))).map Grid.toRows)
private def box17503_14_gram1416_run16 : Option (Grid 11) := box17503_14_gram1416_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1416_run16_eq : (box17503_14_gram1416_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943)) = box17503_14_gram1416_run16 := by decide +kernel

private def box17503_14_gram1416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1416_run16.bind (run row17503Orientation.signs 5 0x409890a2905292a1a941))).map Grid.toRows)
private def box17503_14_gram1416_run24 : Option (Grid 11) := box17503_14_gram1416_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1416_run24_eq : (box17503_14_gram1416_run16.bind (run row17503Orientation.signs 5 0x409890a2905292a1a941)) = box17503_14_gram1416_run24 := by decide +kernel

private theorem box17503_14_gram1416_run : box17503_14_gram1414_right.bind (run row17503Orientation.signs 29 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031) = box17503_14_gram1416_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031 box17503_14_gram1416_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a8 box17503_14_gram1416_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943 box17503_14_gram1416_run16_eq (box17503_14_gram1416_run24_eq)))

def box17503_14_gram1416 : Tree 11 := .close 29 0x409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031
private theorem box17503_14_gram1416_checked : box17503_14_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1414_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1416_run (by decide +kernel)

def box17503_14_gram1414 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (140773561118213) box17503_14_gram1415 box17503_14_gram1416
private theorem box17503_14_gram1414_checked : box17503_14_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1413_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1414_run box17503_14_gram1414_left_eq box17503_14_gram1414_right_eq box17503_14_gram1415_checked box17503_14_gram1416_checked

private def box17503_14_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1413_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081))).map Grid.toRows)
private def box17503_14_gram1417_run0 : Option (Grid 11) := box17503_14_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1417_run0_eq : (box17503_14_gram1413_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081)) = box17503_14_gram1417_run0 := by decide +kernel

private def box17503_14_gram1417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1417_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1417_run8 : Option (Grid 11) := box17503_14_gram1417_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1417_run8_eq : (box17503_14_gram1417_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_14_gram1417_run8 := by decide +kernel

private theorem box17503_14_gram1417_run : box17503_14_gram1413_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081) = box17503_14_gram1417_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081 box17503_14_gram1417_run0_eq (box17503_14_gram1417_run8_eq)

private def box17503_14_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1417_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1417_left : Option (Grid 11) := box17503_14_gram1417_leftRows.map Grid.ofRows
private theorem box17503_14_gram1417_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1417_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1417_left := by decide +kernel

private def box17503_14_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1417_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1417_right : Option (Grid 11) := box17503_14_gram1417_rightRows.map Grid.ofRows
private theorem box17503_14_gram1417_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1417_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1417_right := by decide +kernel

private def box17503_14_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1417_left.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_14_gram1418_run0 : Option (Grid 11) := box17503_14_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1418_run0_eq : (box17503_14_gram1417_left.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a0958050a89184908484a1a08140818031)) = box17503_14_gram1418_run0 := by decide +kernel

private def box17503_14_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1418_run0.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a0))).map Grid.toRows)
private def box17503_14_gram1418_run8 : Option (Grid 11) := box17503_14_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1418_run8_eq : (box17503_14_gram1418_run0.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a0)) = box17503_14_gram1418_run8 := by decide +kernel

private def box17503_14_gram1418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1418_run8.bind (run row17503Orientation.signs 5 0x905295a192a19081a941))).map Grid.toRows)
private def box17503_14_gram1418_run16 : Option (Grid 11) := box17503_14_gram1418_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1418_run16_eq : (box17503_14_gram1418_run8.bind (run row17503Orientation.signs 5 0x905295a192a19081a941)) = box17503_14_gram1418_run16 := by decide +kernel

private theorem box17503_14_gram1418_run : box17503_14_gram1417_left.bind (run row17503Orientation.signs 21 0x905295a192a19081a94121a09180a285905292a1a98182a021a0958050a89184908484a1a08140818031) = box17503_14_gram1418_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905295a192a19081a94121a09180a285905292a1a98182a021a0958050a89184908484a1a08140818031 box17503_14_gram1418_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a192a19081a94121a09180a285905292a1a98182a021a0 box17503_14_gram1418_run8_eq (box17503_14_gram1418_run16_eq))

def box17503_14_gram1418 : Tree 11 := .close 21 0x905295a192a19081a94121a09180a285905292a1a98182a021a0958050a89184908484a1a08140818031
private theorem box17503_14_gram1418_checked : box17503_14_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1417_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1418_run (by decide +kernel)

private def box17503_14_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1417_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a0958091a850a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_14_gram1419_run0 : Option (Grid 11) := box17503_14_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1419_run0_eq : (box17503_14_gram1417_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a0958091a850a89184908484a1a08140818031)) = box17503_14_gram1419_run0 := by decide +kernel

private def box17503_14_gram1419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1419_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a09580))).map Grid.toRows)
private def box17503_14_gram1419_run8 : Option (Grid 11) := box17503_14_gram1419_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1419_run8_eq : (box17503_14_gram1419_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940a285905292a1a981408182a021a09580)) = box17503_14_gram1419_run8 := by decide +kernel

private def box17503_14_gram1419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1419_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a940))).map Grid.toRows)
private def box17503_14_gram1419_run16 : Option (Grid 11) := box17503_14_gram1419_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1419_run16_eq : (box17503_14_gram1419_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a940)) = box17503_14_gram1419_run16 := by decide +kernel

private theorem box17503_14_gram1419_run : box17503_14_gram1417_right.bind (run row17503Orientation.signs 21 0x809490a2905292a1a940a285905292a1a981408182a021a0958091a850a89184908484a1a08140818031) = box17503_14_gram1419_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a940a285905292a1a981408182a021a0958091a850a89184908484a1a08140818031 box17503_14_gram1419_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a940a285905292a1a981408182a021a09580 box17503_14_gram1419_run8_eq (box17503_14_gram1419_run16_eq))

def box17503_14_gram1419 : Tree 11 := .close 21 0x809490a2905292a1a940a285905292a1a981408182a021a0958091a850a89184908484a1a08140818031
private theorem box17503_14_gram1419_checked : box17503_14_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1417_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1419_run (by decide +kernel)

def box17503_14_gram1417 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081 1 8 (140773561118213) box17503_14_gram1418 box17503_14_gram1419
private theorem box17503_14_gram1417_checked : box17503_14_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1413_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1417_run box17503_14_gram1417_left_eq box17503_14_gram1417_right_eq box17503_14_gram1418_checked box17503_14_gram1419_checked

def box17503_14_gram1413 : Tree 11 := .split 1 0xa031 8 10 (-89710961707705) box17503_14_gram1414 box17503_14_gram1417
private theorem box17503_14_gram1413_checked : box17503_14_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1412_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1413_run box17503_14_gram1413_left_eq box17503_14_gram1413_right_eq box17503_14_gram1414_checked box17503_14_gram1417_checked

private def box17503_14_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1412_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram1420_run0 : Option (Grid 11) := box17503_14_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1420_run0_eq : (box17503_14_gram1412_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram1420_run0 := by decide +kernel

private theorem box17503_14_gram1420_run : box17503_14_gram1412_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram1420_run0 :=
  box17503_14_gram1420_run0_eq

private def box17503_14_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1420_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1420_left : Option (Grid 11) := box17503_14_gram1420_leftRows.map Grid.ofRows
private theorem box17503_14_gram1420_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1420_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1420_left := by decide +kernel

private def box17503_14_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1420_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1420_right : Option (Grid 11) := box17503_14_gram1420_rightRows.map Grid.ofRows
private theorem box17503_14_gram1420_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1420_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1420_right := by decide +kernel

private def box17503_14_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1420_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_14_gram1421_run0 : Option (Grid 11) := box17503_14_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1421_run0_eq : (box17503_14_gram1420_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_14_gram1421_run0 := by decide +kernel

private theorem box17503_14_gram1421_run : box17503_14_gram1420_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_14_gram1421_run0 :=
  box17503_14_gram1421_run0_eq

private def box17503_14_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1421_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1421_left : Option (Grid 11) := box17503_14_gram1421_leftRows.map Grid.ofRows
private theorem box17503_14_gram1421_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1421_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1421_left := by decide +kernel

private def box17503_14_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1421_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1421_right : Option (Grid 11) := box17503_14_gram1421_rightRows.map Grid.ofRows
private theorem box17503_14_gram1421_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1421_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1421_right := by decide +kernel

private def box17503_14_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1421_left.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1422_run0 : Option (Grid 11) := box17503_14_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1422_run0_eq : (box17503_14_gram1421_left.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a3819381a08190818031)) = box17503_14_gram1422_run0 := by decide +kernel

private def box17503_14_gram1422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1422_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a8))).map Grid.toRows)
private def box17503_14_gram1422_run8 : Option (Grid 11) := box17503_14_gram1422_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1422_run8_eq : (box17503_14_gram1422_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a8)) = box17503_14_gram1422_run8 := by decide +kernel

private def box17503_14_gram1422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1422_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a285905292a182a021a0a28582a0a943))).map Grid.toRows)
private def box17503_14_gram1422_run16 : Option (Grid 11) := box17503_14_gram1422_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1422_run16_eq : (box17503_14_gram1422_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19180a285905292a182a021a0a28582a0a943)) = box17503_14_gram1422_run16 := by decide +kernel

private def box17503_14_gram1422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1422_run16.bind (run row17503Orientation.signs 5 0x809490a2905292a19180))).map Grid.toRows)
private def box17503_14_gram1422_run24 : Option (Grid 11) := box17503_14_gram1422_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1422_run24_eq : (box17503_14_gram1422_run16.bind (run row17503Orientation.signs 5 0x809490a2905292a19180)) = box17503_14_gram1422_run24 := by decide +kernel

private theorem box17503_14_gram1422_run : box17503_14_gram1421_left.bind (run row17503Orientation.signs 29 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a3819381a08190818031) = box17503_14_gram1422_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a3819381a08190818031 box17503_14_gram1422_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a8 box17503_14_gram1422_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a19180a285905292a182a021a0a28582a0a943 box17503_14_gram1422_run16_eq (box17503_14_gram1422_run24_eq)))

def box17503_14_gram1422 : Tree 11 := .close 29 0x809490a2905292a19180a285905292a182a021a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a3819381a08190818031
private theorem box17503_14_gram1422_checked : box17503_14_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1421_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1422_run (by decide +kernel)

private def box17503_14_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1421_right.bind (run row17503Orientation.signs 8 0xa285425182a0954354a193814381a251215053a891a851a850a8a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram1423_run0 : Option (Grid 11) := box17503_14_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1423_run0_eq : (box17503_14_gram1421_right.bind (run row17503Orientation.signs 8 0xa285425182a0954354a193814381a251215053a891a851a850a8a981a381a0818031)) = box17503_14_gram1423_run0 := by decide +kernel

private def box17503_14_gram1423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1423_run0.bind (run row17503Orientation.signs 8 0xa285425182a0954354a193814381a2512150))).map Grid.toRows)
private def box17503_14_gram1423_run8 : Option (Grid 11) := box17503_14_gram1423_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1423_run8_eq : (box17503_14_gram1423_run0.bind (run row17503Orientation.signs 8 0xa285425182a0954354a193814381a2512150)) = box17503_14_gram1423_run8 := by decide +kernel

private def box17503_14_gram1423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1423_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1423_run16 : Option (Grid 11) := box17503_14_gram1423_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1423_run16_eq : (box17503_14_gram1423_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1423_run16 := by decide +kernel

private theorem box17503_14_gram1423_run : box17503_14_gram1421_right.bind (run row17503Orientation.signs 17 0xa285425182a0954354a193814381a251215053a891a851a850a8a981a381a0818031) = box17503_14_gram1423_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285425182a0954354a193814381a251215053a891a851a850a8a981a381a0818031 box17503_14_gram1423_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285425182a0954354a193814381a2512150 box17503_14_gram1423_run8_eq (box17503_14_gram1423_run16_eq))

private def box17503_14_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1423_run16 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1423_left : Option (Grid 11) := box17503_14_gram1423_leftRows.map Grid.ofRows
private theorem box17503_14_gram1423_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1423_run16 0 0 1 10 (145188335813993) false = box17503_14_gram1423_left := by decide +kernel

private def box17503_14_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1423_run16 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1423_right : Option (Grid 11) := box17503_14_gram1423_rightRows.map Grid.ofRows
private theorem box17503_14_gram1423_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1423_run16 0 0 1 10 (145188335813993) true = box17503_14_gram1423_right := by decide +kernel

private def box17503_14_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1423_left.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a121a0a285a943438182a084a140a1a081))).map Grid.toRows)
private def box17503_14_gram1424_run0 : Option (Grid 11) := box17503_14_gram1424_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1424_run0_eq : (box17503_14_gram1423_left.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a121a0a285a943438182a084a140a1a081)) = box17503_14_gram1424_run0 := by decide +kernel

private def box17503_14_gram1424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1424_run0.bind (run row17503Orientation.signs 6 0x84104098809490a2905292a1))).map Grid.toRows)
private def box17503_14_gram1424_run8 : Option (Grid 11) := box17503_14_gram1424_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1424_run8_eq : (box17503_14_gram1424_run0.bind (run row17503Orientation.signs 6 0x84104098809490a2905292a1)) = box17503_14_gram1424_run8 := by decide +kernel

private theorem box17503_14_gram1424_run : box17503_14_gram1423_left.bind (run row17503Orientation.signs 14 0x84104098809490a2905292a121a0a285a943438182a084a140a1a081) = box17503_14_gram1424_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84104098809490a2905292a121a0a285a943438182a084a140a1a081 box17503_14_gram1424_run0_eq (box17503_14_gram1424_run8_eq)

def box17503_14_gram1424 : Tree 11 := .close 14 0x84104098809490a2905292a121a0a285a943438182a084a140a1a081
private theorem box17503_14_gram1424_checked : box17503_14_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1423_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1424_run (by decide +kernel)

private def box17503_14_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1423_right.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a886a791a4718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1425_run0 : Option (Grid 11) := box17503_14_gram1425_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1425_run0_eq : (box17503_14_gram1423_right.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a886a791a4718387a184a140a1a381a081)) = box17503_14_gram1425_run0 := by decide +kernel

private def box17503_14_gram1425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1425_run0.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1425_run8 : Option (Grid 11) := box17503_14_gram1425_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1425_run8_eq : (box17503_14_gram1425_run0.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a8)) = box17503_14_gram1425_run8 := by decide +kernel

private def box17503_14_gram1425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1425_run8.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a9436052))).map Grid.toRows)
private def box17503_14_gram1425_run16 : Option (Grid 11) := box17503_14_gram1425_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1425_run16_eq : (box17503_14_gram1425_run8.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a9436052)) = box17503_14_gram1425_run16 := by decide +kernel

private def box17503_14_gram1425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1425_run16.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081))).map Grid.toRows)
private def box17503_14_gram1425_run24 : Option (Grid 11) := box17503_14_gram1425_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1425_run24_eq : (box17503_14_gram1425_run16.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081)) = box17503_14_gram1425_run24 := by decide +kernel

private def box17503_14_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1425_run24.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a3717261918082403240612072964296))).map Grid.toRows)
private def box17503_14_gram1425_run32 : Option (Grid 11) := box17503_14_gram1425_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1425_run32_eq : (box17503_14_gram1425_run24.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381a3717261918082403240612072964296)) = box17503_14_gram1425_run32 := by decide +kernel

private def box17503_14_gram1425_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1425_run32.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381))).map Grid.toRows)
private def box17503_14_gram1425_run40 : Option (Grid 11) := box17503_14_gram1425_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1425_run40_eq : (box17503_14_gram1425_run32.bind (run row17503Orientation.signs 8 0x321032a921a7a28521a44293a253a9439381)) = box17503_14_gram1425_run40 := by decide +kernel

private def box17503_14_gram1425_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1425_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram1425_run48 : Option (Grid 11) := box17503_14_gram1425_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1425_run48_eq : (box17503_14_gram1425_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram1425_run48 := by decide +kernel

private theorem box17503_14_gram1425_run : box17503_14_gram1423_right.bind (run row17503Orientation.signs 49 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a886a791a4718387a184a140a1a381a081) = box17503_14_gram1425_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a886a791a4718387a184a140a1a381a081 box17503_14_gram1425_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a8 box17503_14_gram1425_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a9436052 box17503_14_gram1425_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081 box17503_14_gram1425_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a7a28521a44293a253a9439381a3717261918082403240612072964296 box17503_14_gram1425_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a7a28521a44293a253a9439381 box17503_14_gram1425_run40_eq (box17503_14_gram1425_run48_eq))))))

def box17503_14_gram1425 : Tree 11 := .close 49 0x321032a921a7a28521a44293a253a9439381a371726191808240324061207296429691a461947183905287a192a142a19081725121a0648095a887a5a285a943605275a19381438182a053a891a851a850a886a791a4718387a184a140a1a381a081
private theorem box17503_14_gram1425_checked : box17503_14_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1423_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1425_run (by decide +kernel)

def box17503_14_gram1423 : Tree 11 := .split 17 0xa285425182a0954354a193814381a251215053a891a851a850a8a981a381a0818031 1 10 (145188335813993) box17503_14_gram1424 box17503_14_gram1425
private theorem box17503_14_gram1423_checked : box17503_14_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1421_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1423_run box17503_14_gram1423_left_eq box17503_14_gram1423_right_eq box17503_14_gram1424_checked box17503_14_gram1425_checked

def box17503_14_gram1421 : Tree 11 := .split 3 0x9031938191a8 1 8 (140773561118213) box17503_14_gram1422 box17503_14_gram1423
private theorem box17503_14_gram1421_checked : box17503_14_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1420_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1421_run box17503_14_gram1421_left_eq box17503_14_gram1421_right_eq box17503_14_gram1422_checked box17503_14_gram1423_checked

private def box17503_14_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1420_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_14_gram1426_run0 : Option (Grid 11) := box17503_14_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1426_run0_eq : (box17503_14_gram1420_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_14_gram1426_run0 := by decide +kernel

private theorem box17503_14_gram1426_run : box17503_14_gram1420_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_14_gram1426_run0 :=
  box17503_14_gram1426_run0_eq

private def box17503_14_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1426_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1426_left : Option (Grid 11) := box17503_14_gram1426_leftRows.map Grid.ofRows
private theorem box17503_14_gram1426_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1426_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1426_left := by decide +kernel

private def box17503_14_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1426_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1426_right : Option (Grid 11) := box17503_14_gram1426_rightRows.map Grid.ofRows
private theorem box17503_14_gram1426_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1426_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1426_right := by decide +kernel

private def box17503_14_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1426_left.bind (run row17503Orientation.signs 8 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_14_gram1427_run0 : Option (Grid 11) := box17503_14_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1427_run0_eq : (box17503_14_gram1426_left.bind (run row17503Orientation.signs 8 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a850a89184908484a1a381a08140818031)) = box17503_14_gram1427_run0 := by decide +kernel

private def box17503_14_gram1427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1427_run0.bind (run row17503Orientation.signs 8 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a8))).map Grid.toRows)
private def box17503_14_gram1427_run8 : Option (Grid 11) := box17503_14_gram1427_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1427_run8_eq : (box17503_14_gram1427_run0.bind (run row17503Orientation.signs 8 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a8)) = box17503_14_gram1427_run8 := by decide +kernel

private def box17503_14_gram1427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1427_run8.bind (run row17503Orientation.signs 8 0x90a2a09290819180a940a9209052a285928582a0a285954354a1))).map Grid.toRows)
private def box17503_14_gram1427_run16 : Option (Grid 11) := box17503_14_gram1427_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1427_run16_eq : (box17503_14_gram1427_run8.bind (run row17503Orientation.signs 8 0x90a2a09290819180a940a9209052a285928582a0a285954354a1)) = box17503_14_gram1427_run16 := by decide +kernel

private def box17503_14_gram1427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1427_run16.bind (run row17503Orientation.signs 5 0x90a2a09290819180a940))).map Grid.toRows)
private def box17503_14_gram1427_run24 : Option (Grid 11) := box17503_14_gram1427_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1427_run24_eq : (box17503_14_gram1427_run16.bind (run row17503Orientation.signs 5 0x90a2a09290819180a940)) = box17503_14_gram1427_run24 := by decide +kernel

private theorem box17503_14_gram1427_run : box17503_14_gram1426_left.bind (run row17503Orientation.signs 29 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a850a89184908484a1a381a08140818031) = box17503_14_gram1427_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a850a89184908484a1a381a08140818031 box17503_14_gram1427_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a8 box17503_14_gram1427_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a09290819180a940a9209052a285928582a0a285954354a1 box17503_14_gram1427_run16_eq (box17503_14_gram1427_run24_eq)))

def box17503_14_gram1427 : Tree 11 := .close 29 0x90a2a09290819180a940a9209052a285928582a0a285954354a1a981938143819081408182a053a851a850a89184908484a1a381a08140818031
private theorem box17503_14_gram1427_checked : box17503_14_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1426_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1427_run (by decide +kernel)

private def box17503_14_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1426_right.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram1428_run0 : Option (Grid 11) := box17503_14_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1428_run0_eq : (box17503_14_gram1426_right.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031)) = box17503_14_gram1428_run0 := by decide +kernel

private def box17503_14_gram1428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1428_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a8))).map Grid.toRows)
private def box17503_14_gram1428_run8 : Option (Grid 11) := box17503_14_gram1428_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1428_run8_eq : (box17503_14_gram1428_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a8)) = box17503_14_gram1428_run8 := by decide +kernel

private def box17503_14_gram1428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1428_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285))).map Grid.toRows)
private def box17503_14_gram1428_run16 : Option (Grid 11) := box17503_14_gram1428_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1428_run16_eq : (box17503_14_gram1428_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285)) = box17503_14_gram1428_run16 := by decide +kernel

private def box17503_14_gram1428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1428_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180))).map Grid.toRows)
private def box17503_14_gram1428_run24 : Option (Grid 11) := box17503_14_gram1428_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1428_run24_eq : (box17503_14_gram1428_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180)) = box17503_14_gram1428_run24 := by decide +kernel

private def box17503_14_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1428_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081))).map Grid.toRows)
private def box17503_14_gram1428_run32 : Option (Grid 11) := box17503_14_gram1428_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1428_run32_eq : (box17503_14_gram1428_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a941849091809285905292a190814081)) = box17503_14_gram1428_run32 := by decide +kernel

private def box17503_14_gram1428_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1428_run32.bind (run row17503Orientation.signs 4 0x809490a290524081))).map Grid.toRows)
private def box17503_14_gram1428_run40 : Option (Grid 11) := box17503_14_gram1428_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1428_run40_eq : (box17503_14_gram1428_run32.bind (run row17503Orientation.signs 4 0x809490a290524081)) = box17503_14_gram1428_run40 := by decide +kernel

private theorem box17503_14_gram1428_run : box17503_14_gram1426_right.bind (run row17503Orientation.signs 44 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031) = box17503_14_gram1428_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031 box17503_14_gram1428_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a8 box17503_14_gram1428_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285 box17503_14_gram1428_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180 box17503_14_gram1428_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a290524081a941849091809285905292a190814081 box17503_14_gram1428_run32_eq (box17503_14_gram1428_run40_eq)))))

def box17503_14_gram1428 : Tree 11 := .close 44 0x809490a290524081a941849091809285905292a190814081a941918095a8905292a1a94121a09180a285905282a0a285928582a095a8a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031
private theorem box17503_14_gram1428_checked : box17503_14_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1426_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1428_run (by decide +kernel)

def box17503_14_gram1426 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (140773561118213) box17503_14_gram1427 box17503_14_gram1428
private theorem box17503_14_gram1426_checked : box17503_14_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1420_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1426_run box17503_14_gram1426_left_eq box17503_14_gram1426_right_eq box17503_14_gram1427_checked box17503_14_gram1428_checked

def box17503_14_gram1420 : Tree 11 := .split 1 0x91a4 8 10 (-89710961707705) box17503_14_gram1421 box17503_14_gram1426
private theorem box17503_14_gram1420_checked : box17503_14_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1412_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1420_run box17503_14_gram1420_left_eq box17503_14_gram1420_right_eq box17503_14_gram1421_checked box17503_14_gram1426_checked

def box17503_14_gram1412 : Tree 11 := .split 1 0x8031 1 10 (139024183135517) box17503_14_gram1413 box17503_14_gram1420
private theorem box17503_14_gram1412_checked : box17503_14_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1402_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1412_run box17503_14_gram1412_left_eq box17503_14_gram1412_right_eq box17503_14_gram1413_checked box17503_14_gram1420_checked

def box17503_14_gram1402 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram1403 box17503_14_gram1412
theorem box17503_14_gram1402_checked : box17503_14_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1401_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1402_run box17503_14_gram1402_left_eq box17503_14_gram1402_right_eq box17503_14_gram1403_checked box17503_14_gram1412_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
