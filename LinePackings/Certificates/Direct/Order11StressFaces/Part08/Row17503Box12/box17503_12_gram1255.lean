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
private def box17503_12_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1229_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_12_gram1255_run0 : Option (Grid 11) := box17503_12_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1255_run0_eq : (box17503_12_gram1229_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_12_gram1255_run0 := by decide +kernel

private theorem box17503_12_gram1255_run : box17503_12_gram1229_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_12_gram1255_run0 :=
  box17503_12_gram1255_run0_eq

private def box17503_12_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1255_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram1255_left : Option (Grid 11) := box17503_12_gram1255_leftRows.map Grid.ofRows
private theorem box17503_12_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1255_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram1255_left := by decide +kernel

private def box17503_12_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1255_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram1255_right : Option (Grid 11) := box17503_12_gram1255_rightRows.map Grid.ofRows
private theorem box17503_12_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1255_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram1255_right := by decide +kernel

private theorem box17503_12_gram1256_run : box17503_12_gram1255_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1255_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1255_left

private def box17503_12_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1255_left 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1256_left : Option (Grid 11) := box17503_12_gram1256_leftRows.map Grid.ofRows
private theorem box17503_12_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1255_left 0 0 1 8 (127412003606019) false = box17503_12_gram1256_left := by decide +kernel

private def box17503_12_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1255_left 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1256_right : Option (Grid 11) := box17503_12_gram1256_rightRows.map Grid.ofRows
private theorem box17503_12_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1255_left 0 0 1 8 (127412003606019) true = box17503_12_gram1256_right := by decide +kernel

private def box17503_12_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1256_left.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_12_gram1257_run0 : Option (Grid 11) := box17503_12_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1257_run0_eq : (box17503_12_gram1256_left.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031)) = box17503_12_gram1257_run0 := by decide +kernel

private theorem box17503_12_gram1257_run : box17503_12_gram1256_left.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031) = box17503_12_gram1257_run0 :=
  box17503_12_gram1257_run0_eq

private def box17503_12_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1257_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1257_left : Option (Grid 11) := box17503_12_gram1257_leftRows.map Grid.ofRows
private theorem box17503_12_gram1257_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1257_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1257_left := by decide +kernel

private def box17503_12_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1257_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1257_right : Option (Grid 11) := box17503_12_gram1257_rightRows.map Grid.ofRows
private theorem box17503_12_gram1257_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1257_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1257_right := by decide +kernel

private def box17503_12_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1257_left.bind (run row17503Orientation.signs 4 0xa25151a8a0819041))).map Grid.toRows)
private def box17503_12_gram1258_run0 : Option (Grid 11) := box17503_12_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1258_run0_eq : (box17503_12_gram1257_left.bind (run row17503Orientation.signs 4 0xa25151a8a0819041)) = box17503_12_gram1258_run0 := by decide +kernel

private theorem box17503_12_gram1258_run : box17503_12_gram1257_left.bind (run row17503Orientation.signs 4 0xa25151a8a0819041) = box17503_12_gram1258_run0 :=
  box17503_12_gram1258_run0_eq

private def box17503_12_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1258_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1258_left : Option (Grid 11) := box17503_12_gram1258_leftRows.map Grid.ofRows
private theorem box17503_12_gram1258_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1258_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1258_left := by decide +kernel

private def box17503_12_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1258_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1258_right : Option (Grid 11) := box17503_12_gram1258_rightRows.map Grid.ofRows
private theorem box17503_12_gram1258_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1258_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1258_right := by decide +kernel

private def box17503_12_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1258_left.bind (run row17503Orientation.signs 8 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084408184a082a04081a25184a051a850a8))).map Grid.toRows)
private def box17503_12_gram1259_run0 : Option (Grid 11) := box17503_12_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1259_run0_eq : (box17503_12_gram1258_left.bind (run row17503Orientation.signs 8 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084408184a082a04081a25184a051a850a8)) = box17503_12_gram1259_run0 := by decide +kernel

private def box17503_12_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1259_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084))).map Grid.toRows)
private def box17503_12_gram1259_run8 : Option (Grid 11) := box17503_12_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1259_run8_eq : (box17503_12_gram1259_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084)) = box17503_12_gram1259_run8 := by decide +kernel

private def box17503_12_gram1259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1259_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a94121a09180a2859184905292a1))).map Grid.toRows)
private def box17503_12_gram1259_run16 : Option (Grid 11) := box17503_12_gram1259_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1259_run16_eq : (box17503_12_gram1259_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a94121a09180a2859184905292a1)) = box17503_12_gram1259_run16 := by decide +kernel

private def box17503_12_gram1259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1259_run16.bind (run row17503Orientation.signs 2 0xa09292a1))).map Grid.toRows)
private def box17503_12_gram1259_run24 : Option (Grid 11) := box17503_12_gram1259_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1259_run24_eq : (box17503_12_gram1259_run16.bind (run row17503Orientation.signs 2 0xa09292a1)) = box17503_12_gram1259_run24 := by decide +kernel

private theorem box17503_12_gram1259_run : box17503_12_gram1258_left.bind (run row17503Orientation.signs 26 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084408184a082a04081a25184a051a850a8) = box17503_12_gram1259_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084408184a082a04081a25184a051a850a8 box17503_12_gram1259_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084 box17503_12_gram1259_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa09292a19081a94121a09180a2859184905292a1 box17503_12_gram1259_run16_eq (box17503_12_gram1259_run24_eq)))

def box17503_12_gram1259 : Tree 11 := .close 26 0xa09292a19081a94121a09180a2859184905292a1a98184a082a021a09580a28591849084408184a082a04081a25184a051a850a8
private theorem box17503_12_gram1259_checked : box17503_12_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1258_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1259_run (by decide +kernel)

private def box17503_12_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1258_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859184908484a082a050a8a285a081408184a082a0))).map Grid.toRows)
private def box17503_12_gram1260_run0 : Option (Grid 11) := box17503_12_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1260_run0_eq : (box17503_12_gram1258_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859184908484a082a050a8a285a081408184a082a0)) = box17503_12_gram1260_run0 := by decide +kernel

private def box17503_12_gram1260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1260_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a28591849084))).map Grid.toRows)
private def box17503_12_gram1260_run8 : Option (Grid 11) := box17503_12_gram1260_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1260_run8_eq : (box17503_12_gram1260_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a28591849084)) = box17503_12_gram1260_run8 := by decide +kernel

private def box17503_12_gram1260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1260_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram1260_run16 : Option (Grid 11) := box17503_12_gram1260_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1260_run16_eq : (box17503_12_gram1260_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram1260_run16 := by decide +kernel

private theorem box17503_12_gram1260_run : box17503_12_gram1258_right.bind (run row17503Orientation.signs 17 0x8094905292a1a98121a09580a2859184908484a082a050a8a285a081408184a082a0) = box17503_12_gram1260_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a1a98121a09580a2859184908484a082a050a8a285a081408184a082a0 box17503_12_gram1260_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1a98121a09580a28591849084 box17503_12_gram1260_run8_eq (box17503_12_gram1260_run16_eq))

def box17503_12_gram1260 : Tree 11 := .close 17 0x8094905292a1a98121a09580a2859184908484a082a050a8a285a081408184a082a0
private theorem box17503_12_gram1260_checked : box17503_12_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1258_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1260_run (by decide +kernel)

def box17503_12_gram1258 : Tree 11 := .split 4 0xa25151a8a0819041 8 10 (-87961694398549) box17503_12_gram1259 box17503_12_gram1260
private theorem box17503_12_gram1258_checked : box17503_12_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1257_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1258_run box17503_12_gram1258_left_eq box17503_12_gram1258_right_eq box17503_12_gram1259_checked box17503_12_gram1260_checked

private def box17503_12_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1257_right.bind (run row17503Orientation.signs 3 0x904191a4a041))).map Grid.toRows)
private def box17503_12_gram1261_run0 : Option (Grid 11) := box17503_12_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1261_run0_eq : (box17503_12_gram1257_right.bind (run row17503Orientation.signs 3 0x904191a4a041)) = box17503_12_gram1261_run0 := by decide +kernel

private theorem box17503_12_gram1261_run : box17503_12_gram1257_right.bind (run row17503Orientation.signs 3 0x904191a4a041) = box17503_12_gram1261_run0 :=
  box17503_12_gram1261_run0_eq

private def box17503_12_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1261_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1261_left : Option (Grid 11) := box17503_12_gram1261_leftRows.map Grid.ofRows
private theorem box17503_12_gram1261_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1261_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1261_left := by decide +kernel

private def box17503_12_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1261_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1261_right : Option (Grid 11) := box17503_12_gram1261_rightRows.map Grid.ofRows
private theorem box17503_12_gram1261_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1261_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1261_right := by decide +kernel

private def box17503_12_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1261_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a082a0a251958051a850a89084408184a0))).map Grid.toRows)
private def box17503_12_gram1262_run0 : Option (Grid 11) := box17503_12_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1262_run0_eq : (box17503_12_gram1261_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a082a0a251958051a850a89084408184a0)) = box17503_12_gram1262_run0 := by decide +kernel

private def box17503_12_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1262_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a0))).map Grid.toRows)
private def box17503_12_gram1262_run8 : Option (Grid 11) := box17503_12_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1262_run8_eq : (box17503_12_gram1262_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a0)) = box17503_12_gram1262_run8 := by decide +kernel

private def box17503_12_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1262_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a94091a29052))).map Grid.toRows)
private def box17503_12_gram1262_run16 : Option (Grid 11) := box17503_12_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1262_run16_eq : (box17503_12_gram1262_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a94091a29052)) = box17503_12_gram1262_run16 := by decide +kernel

private theorem box17503_12_gram1262_run : box17503_12_gram1261_left.bind (run row17503Orientation.signs 23 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a082a0a251958051a850a89084408184a0) = box17503_12_gram1262_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a082a0a251958051a850a89084408184a0 box17503_12_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a0 box17503_12_gram1262_run8_eq (box17503_12_gram1262_run16_eq))

def box17503_12_gram1262 : Tree 11 := .close 23 0x809490a2905292a1a94091a2905292a121a0a980a28582a0a285918484a082a0a251958051a850a89084408184a0
private theorem box17503_12_gram1262_checked : box17503_12_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1261_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1262_run (by decide +kernel)

private def box17503_12_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1261_right.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a2859184908484a082a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_12_gram1263_run0 : Option (Grid 11) := box17503_12_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1263_run0_eq : (box17503_12_gram1261_right.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a2859184908484a082a04081a25184a051a850a8a081)) = box17503_12_gram1263_run0 := by decide +kernel

private def box17503_12_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1263_run0.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a28591849084))).map Grid.toRows)
private def box17503_12_gram1263_run8 : Option (Grid 11) := box17503_12_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1263_run8_eq : (box17503_12_gram1263_run0.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a28591849084)) = box17503_12_gram1263_run8 := by decide +kernel

private def box17503_12_gram1263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1263_run8.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a2859052))).map Grid.toRows)
private def box17503_12_gram1263_run16 : Option (Grid 11) := box17503_12_gram1263_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1263_run16_eq : (box17503_12_gram1263_run8.bind (run row17503Orientation.signs 8 0x905295a192a19081a94121a09180a2859052)) = box17503_12_gram1263_run16 := by decide +kernel

private def box17503_12_gram1263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1263_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_12_gram1263_run24 : Option (Grid 11) := box17503_12_gram1263_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1263_run24_eq : (box17503_12_gram1263_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_12_gram1263_run24 := by decide +kernel

private theorem box17503_12_gram1263_run : box17503_12_gram1261_right.bind (run row17503Orientation.signs 25 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a2859184908484a082a04081a25184a051a850a8a081) = box17503_12_gram1263_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a2859184908484a082a04081a25184a051a850a8a081 box17503_12_gram1263_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a28591849084 box17503_12_gram1263_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a19081a94121a09180a2859052 box17503_12_gram1263_run16_eq (box17503_12_gram1263_run24_eq)))

def box17503_12_gram1263 : Tree 11 := .close 25 0x905295a192a19081a94121a09180a285905292a1a98182a021a09580a2859184908484a082a04081a25184a051a850a8a081
private theorem box17503_12_gram1263_checked : box17503_12_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1261_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1263_run (by decide +kernel)

def box17503_12_gram1261 : Tree 11 := .split 3 0x904191a4a041 8 10 (-87961694398549) box17503_12_gram1262 box17503_12_gram1263
private theorem box17503_12_gram1261_checked : box17503_12_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1257_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1261_run box17503_12_gram1261_left_eq box17503_12_gram1261_right_eq box17503_12_gram1262_checked box17503_12_gram1263_checked

def box17503_12_gram1257 : Tree 11 := .split 6 0xa0814081a08384a1a3818031 1 10 (137670265682877) box17503_12_gram1258 box17503_12_gram1261
private theorem box17503_12_gram1257_checked : box17503_12_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1256_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1257_run box17503_12_gram1257_left_eq box17503_12_gram1257_right_eq box17503_12_gram1258_checked box17503_12_gram1261_checked

private def box17503_12_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1256_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1264_run0 : Option (Grid 11) := box17503_12_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1264_run0_eq : (box17503_12_gram1256_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1264_run0 := by decide +kernel

private theorem box17503_12_gram1264_run : box17503_12_gram1256_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1264_run0 :=
  box17503_12_gram1264_run0_eq

private def box17503_12_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1264_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1264_left : Option (Grid 11) := box17503_12_gram1264_leftRows.map Grid.ofRows
private theorem box17503_12_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1264_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1264_left := by decide +kernel

private def box17503_12_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1264_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1264_right : Option (Grid 11) := box17503_12_gram1264_rightRows.map Grid.ofRows
private theorem box17503_12_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1264_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1264_right := by decide +kernel

private def box17503_12_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1264_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_12_gram1265_run0 : Option (Grid 11) := box17503_12_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1265_run0_eq : (box17503_12_gram1264_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_12_gram1265_run0 := by decide +kernel

private theorem box17503_12_gram1265_run : box17503_12_gram1264_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_12_gram1265_run0 :=
  box17503_12_gram1265_run0_eq

private def box17503_12_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1265_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1265_left : Option (Grid 11) := box17503_12_gram1265_leftRows.map Grid.ofRows
private theorem box17503_12_gram1265_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1265_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1265_left := by decide +kernel

private def box17503_12_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1265_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1265_right : Option (Grid 11) := box17503_12_gram1265_rightRows.map Grid.ofRows
private theorem box17503_12_gram1265_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1265_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1265_right := by decide +kernel

private def box17503_12_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1265_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a891a851a882a584a1a081))).map Grid.toRows)
private def box17503_12_gram1266_run0 : Option (Grid 11) := box17503_12_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1266_run0_eq : (box17503_12_gram1265_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a891a851a882a584a1a081)) = box17503_12_gram1266_run0 := by decide +kernel

private def box17503_12_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1266_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1266_run8 : Option (Grid 11) := box17503_12_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1266_run8_eq : (box17503_12_gram1266_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_12_gram1266_run8 := by decide +kernel

private theorem box17503_12_gram1266_run : box17503_12_gram1265_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a054a1a25153a891a851a882a584a1a081) = box17503_12_gram1266_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a054a1a25153a891a851a882a584a1a081 box17503_12_gram1266_run0_eq (box17503_12_gram1266_run8_eq)

private def box17503_12_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1266_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1266_left : Option (Grid 11) := box17503_12_gram1266_leftRows.map Grid.ofRows
private theorem box17503_12_gram1266_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1266_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1266_left := by decide +kernel

private def box17503_12_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1266_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1266_right : Option (Grid 11) := box17503_12_gram1266_rightRows.map Grid.ofRows
private theorem box17503_12_gram1266_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1266_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1266_right := by decide +kernel

private def box17503_12_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1266_left.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a891849083954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1267_run0 : Option (Grid 11) := box17503_12_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1267_run0_eq : (box17503_12_gram1266_left.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a891849083954384a1a38193814381a0818031)) = box17503_12_gram1267_run0 := by decide +kernel

private def box17503_12_gram1267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1267_run0.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a89184))).map Grid.toRows)
private def box17503_12_gram1267_run8 : Option (Grid 11) := box17503_12_gram1267_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1267_run8_eq : (box17503_12_gram1267_run0.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a89184)) = box17503_12_gram1267_run8 := by decide +kernel

private def box17503_12_gram1267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1267_run8.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381))).map Grid.toRows)
private def box17503_12_gram1267_run16 : Option (Grid 11) := box17503_12_gram1267_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1267_run16_eq : (box17503_12_gram1267_run8.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381)) = box17503_12_gram1267_run16 := by decide +kernel

private def box17503_12_gram1267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1267_run16.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a2859285))).map Grid.toRows)
private def box17503_12_gram1267_run24 : Option (Grid 11) := box17503_12_gram1267_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1267_run24_eq : (box17503_12_gram1267_run16.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94184909180a9204298a2859285)) = box17503_12_gram1267_run24 := by decide +kernel

private def box17503_12_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1267_run24.bind (run row17503Orientation.signs 4 0x9052504292a19081))).map Grid.toRows)
private def box17503_12_gram1267_run32 : Option (Grid 11) := box17503_12_gram1267_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1267_run32_eq : (box17503_12_gram1267_run24.bind (run row17503Orientation.signs 4 0x9052504292a19081)) = box17503_12_gram1267_run32 := by decide +kernel

private theorem box17503_12_gram1267_run : box17503_12_gram1266_left.bind (run row17503Orientation.signs 36 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a891849083954384a1a38193814381a0818031) = box17503_12_gram1267_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a891849083954384a1a38193814381a0818031 box17503_12_gram1267_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a89184 box17503_12_gram1267_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381 box17503_12_gram1267_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504292a190814081a94184909180a9204298a2859285 box17503_12_gram1267_run24_eq (box17503_12_gram1267_run32_eq))))

def box17503_12_gram1267 : Tree 11 := .close 36 0x9052504292a190814081a94184909180a9204298a285928590849543905254a192a1a98193814381408182a042a021a053a851a850a891849083954384a1a38193814381a0818031
private theorem box17503_12_gram1267_checked : box17503_12_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1266_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1267_run (by decide +kernel)

private def box17503_12_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1266_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943954354a193814381408182a021a091a851a850a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1268_run0 : Option (Grid 11) := box17503_12_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1268_run0_eq : (box17503_12_gram1266_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943954354a193814381408182a021a091a851a850a8918484a1a981a381a0818031)) = box17503_12_gram1268_run0 := by decide +kernel

private def box17503_12_gram1268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1268_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943954354a193814381408182a021a091a8))).map Grid.toRows)
private def box17503_12_gram1268_run8 : Option (Grid 11) := box17503_12_gram1268_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1268_run8_eq : (box17503_12_gram1268_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943954354a193814381408182a021a091a8)) = box17503_12_gram1268_run8 := by decide +kernel

private def box17503_12_gram1268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1268_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a285a943))).map Grid.toRows)
private def box17503_12_gram1268_run16 : Option (Grid 11) := box17503_12_gram1268_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1268_run16_eq : (box17503_12_gram1268_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a285a943)) = box17503_12_gram1268_run16 := by decide +kernel

private theorem box17503_12_gram1268_run : box17503_12_gram1266_right.bind (run row17503Orientation.signs 22 0x809490a2905292a1a285a943954354a193814381408182a021a091a851a850a8918484a1a981a381a0818031) = box17503_12_gram1268_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a285a943954354a193814381408182a021a091a851a850a8918484a1a981a381a0818031 box17503_12_gram1268_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a285a943954354a193814381408182a021a091a8 box17503_12_gram1268_run8_eq (box17503_12_gram1268_run16_eq))

def box17503_12_gram1268 : Tree 11 := .close 22 0x809490a2905292a1a285a943954354a193814381408182a021a091a851a850a8918484a1a981a381a0818031
private theorem box17503_12_gram1268_checked : box17503_12_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1266_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1268_run (by decide +kernel)

def box17503_12_gram1266 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a054a1a25153a891a851a882a584a1a081 1 8 (139477666303064) box17503_12_gram1267 box17503_12_gram1268
private theorem box17503_12_gram1266_checked : box17503_12_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1265_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1266_run box17503_12_gram1266_left_eq box17503_12_gram1266_right_eq box17503_12_gram1267_checked box17503_12_gram1268_checked

private def box17503_12_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1265_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_12_gram1269_run0 : Option (Grid 11) := box17503_12_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1269_run0_eq : (box17503_12_gram1265_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081)) = box17503_12_gram1269_run0 := by decide +kernel

private def box17503_12_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1269_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1269_run8 : Option (Grid 11) := box17503_12_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1269_run8_eq : (box17503_12_gram1269_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_12_gram1269_run8 := by decide +kernel

private theorem box17503_12_gram1269_run : box17503_12_gram1265_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081) = box17503_12_gram1269_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081 box17503_12_gram1269_run0_eq (box17503_12_gram1269_run8_eq)

private def box17503_12_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1269_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1269_left : Option (Grid 11) := box17503_12_gram1269_leftRows.map Grid.ofRows
private theorem box17503_12_gram1269_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1269_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1269_left := by decide +kernel

private def box17503_12_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1269_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1269_right : Option (Grid 11) := box17503_12_gram1269_rightRows.map Grid.ofRows
private theorem box17503_12_gram1269_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1269_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1269_right := by decide +kernel

private def box17503_12_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1269_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0958050a89184908484a1a0818031))).map Grid.toRows)
private def box17503_12_gram1270_run0 : Option (Grid 11) := box17503_12_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1270_run0_eq : (box17503_12_gram1269_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0958050a89184908484a1a0818031)) = box17503_12_gram1270_run0 := by decide +kernel

private def box17503_12_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1270_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081))).map Grid.toRows)
private def box17503_12_gram1270_run8 : Option (Grid 11) := box17503_12_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1270_run8_eq : (box17503_12_gram1270_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081)) = box17503_12_gram1270_run8 := by decide +kernel

private theorem box17503_12_gram1270_run : box17503_12_gram1269_left.bind (run row17503Orientation.signs 13 0x8094905292a1a981408121a0958050a89184908484a1a0818031) = box17503_12_gram1270_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a981408121a0958050a89184908484a1a0818031 box17503_12_gram1270_run0_eq (box17503_12_gram1270_run8_eq)

def box17503_12_gram1270 : Tree 11 := .close 13 0x8094905292a1a981408121a0958050a89184908484a1a0818031
private theorem box17503_12_gram1270_checked : box17503_12_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1269_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1270_run (by decide +kernel)

private def box17503_12_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1269_right.bind (run row17503Orientation.signs 8 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0958091a850a89184908484a1a0818031))).map Grid.toRows)
private def box17503_12_gram1271_run0 : Option (Grid 11) := box17503_12_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1271_run0_eq : (box17503_12_gram1269_right.bind (run row17503Orientation.signs 8 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0958091a850a89184908484a1a0818031)) = box17503_12_gram1271_run0 := by decide +kernel

private def box17503_12_gram1271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1271_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0))).map Grid.toRows)
private def box17503_12_gram1271_run8 : Option (Grid 11) := box17503_12_gram1271_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1271_run8_eq : (box17503_12_gram1271_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0)) = box17503_12_gram1271_run8 := by decide +kernel

private def box17503_12_gram1271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1271_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a941a0419180a9204098))).map Grid.toRows)
private def box17503_12_gram1271_run16 : Option (Grid 11) := box17503_12_gram1271_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1271_run16_eq : (box17503_12_gram1271_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a941a0419180a9204098)) = box17503_12_gram1271_run16 := by decide +kernel

private def box17503_12_gram1271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1271_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_12_gram1271_run24 : Option (Grid 11) := box17503_12_gram1271_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1271_run24_eq : (box17503_12_gram1271_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_12_gram1271_run24 := by decide +kernel

private theorem box17503_12_gram1271_run : box17503_12_gram1269_right.bind (run row17503Orientation.signs 25 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0958091a850a89184908484a1a0818031) = box17503_12_gram1271_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0958091a850a89184908484a1a0818031 box17503_12_gram1271_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0 box17503_12_gram1271_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a190a1a941a0419180a9204098 box17503_12_gram1271_run16_eq (box17503_12_gram1271_run24_eq)))

def box17503_12_gram1271 : Tree 11 := .close 25 0x905295a192a190a1a941a0419180a9204098a2859084905292a1a981408182a021a0958091a850a89184908484a1a0818031
private theorem box17503_12_gram1271_checked : box17503_12_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1269_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1271_run (by decide +kernel)

def box17503_12_gram1269 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081 1 8 (139477666303064) box17503_12_gram1270 box17503_12_gram1271
private theorem box17503_12_gram1269_checked : box17503_12_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1265_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1269_run box17503_12_gram1269_left_eq box17503_12_gram1269_right_eq box17503_12_gram1270_checked box17503_12_gram1271_checked

def box17503_12_gram1265 : Tree 11 := .split 2 0xa031a381 8 10 (-87961694398549) box17503_12_gram1266 box17503_12_gram1269
private theorem box17503_12_gram1265_checked : box17503_12_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1264_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1265_run box17503_12_gram1265_left_eq box17503_12_gram1265_right_eq box17503_12_gram1266_checked box17503_12_gram1269_checked

private def box17503_12_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1264_right.bind (run row17503Orientation.signs 3 0x91a451a4a031))).map Grid.toRows)
private def box17503_12_gram1272_run0 : Option (Grid 11) := box17503_12_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1272_run0_eq : (box17503_12_gram1264_right.bind (run row17503Orientation.signs 3 0x91a451a4a031)) = box17503_12_gram1272_run0 := by decide +kernel

private theorem box17503_12_gram1272_run : box17503_12_gram1264_right.bind (run row17503Orientation.signs 3 0x91a451a4a031) = box17503_12_gram1272_run0 :=
  box17503_12_gram1272_run0_eq

private def box17503_12_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1272_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1272_left : Option (Grid 11) := box17503_12_gram1272_leftRows.map Grid.ofRows
private theorem box17503_12_gram1272_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1272_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1272_left := by decide +kernel

private def box17503_12_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1272_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1272_right : Option (Grid 11) := box17503_12_gram1272_rightRows.map Grid.ofRows
private theorem box17503_12_gram1272_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1272_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1272_right := by decide +kernel

private def box17503_12_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1272_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8))).map Grid.toRows)
private def box17503_12_gram1273_run0 : Option (Grid 11) := box17503_12_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1273_run0_eq : (box17503_12_gram1272_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8)) = box17503_12_gram1273_run0 := by decide +kernel

private theorem box17503_12_gram1273_run : box17503_12_gram1272_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8) = box17503_12_gram1273_run0 :=
  box17503_12_gram1273_run0_eq

private def box17503_12_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1273_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1273_left : Option (Grid 11) := box17503_12_gram1273_leftRows.map Grid.ofRows
private theorem box17503_12_gram1273_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1273_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1273_left := by decide +kernel

private def box17503_12_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1273_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1273_right : Option (Grid 11) := box17503_12_gram1273_rightRows.map Grid.ofRows
private theorem box17503_12_gram1273_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1273_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1273_right := by decide +kernel

private def box17503_12_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1273_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1274_run0 : Option (Grid 11) := box17503_12_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1274_run0_eq : (box17503_12_gram1273_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031)) = box17503_12_gram1274_run0 := by decide +kernel

private def box17503_12_gram1274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1274_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_12_gram1274_run8 : Option (Grid 11) := box17503_12_gram1274_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1274_run8_eq : (box17503_12_gram1274_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a8)) = box17503_12_gram1274_run8 := by decide +kernel

private def box17503_12_gram1274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1274_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1274_run16 : Option (Grid 11) := box17503_12_gram1274_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1274_run16_eq : (box17503_12_gram1274_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28582a0)) = box17503_12_gram1274_run16 := by decide +kernel

private theorem box17503_12_gram1274_run : box17503_12_gram1273_left.bind (run row17503Orientation.signs 23 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031) = box17503_12_gram1274_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031 box17503_12_gram1274_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a8 box17503_12_gram1274_run8_eq (box17503_12_gram1274_run16_eq))

def box17503_12_gram1274 : Tree 11 := .close 23 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031
private theorem box17503_12_gram1274_checked : box17503_12_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1273_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1274_run (by decide +kernel)

private def box17503_12_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1273_right.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1275_run0 : Option (Grid 11) := box17503_12_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1275_run0_eq : (box17503_12_gram1273_right.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a3819381a0818031)) = box17503_12_gram1275_run0 := by decide +kernel

private def box17503_12_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1275_run0.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a8))).map Grid.toRows)
private def box17503_12_gram1275_run8 : Option (Grid 11) := box17503_12_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1275_run8_eq : (box17503_12_gram1275_run0.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a8)) = box17503_12_gram1275_run8 := by decide +kernel

private def box17503_12_gram1275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1275_run8.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943))).map Grid.toRows)
private def box17503_12_gram1275_run16 : Option (Grid 11) := box17503_12_gram1275_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1275_run16_eq : (box17503_12_gram1275_run8.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943)) = box17503_12_gram1275_run16 := by decide +kernel

private def box17503_12_gram1275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1275_run16.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a941))).map Grid.toRows)
private def box17503_12_gram1275_run24 : Option (Grid 11) := box17503_12_gram1275_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1275_run24_eq : (box17503_12_gram1275_run16.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a941)) = box17503_12_gram1275_run24 := by decide +kernel

private def box17503_12_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1275_run24.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a94191809052))).map Grid.toRows)
private def box17503_12_gram1275_run32 : Option (Grid 11) := box17503_12_gram1275_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1275_run32_eq : (box17503_12_gram1275_run24.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a092905292a12130321032a99381a94191809052)) = box17503_12_gram1275_run32 := by decide +kernel

private def box17503_12_gram1275_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1275_run32.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a0929052))).map Grid.toRows)
private def box17503_12_gram1275_run40 : Option (Grid 11) := box17503_12_gram1275_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1275_run40_eq : (box17503_12_gram1275_run32.bind (run row17503Orientation.signs 8 0xa8418490a14081408410409890a2a0929052)) = box17503_12_gram1275_run40 := by decide +kernel

private def box17503_12_gram1275_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1275_run40.bind (run row17503Orientation.signs 1 0xa841))).map Grid.toRows)
private def box17503_12_gram1275_run48 : Option (Grid 11) := box17503_12_gram1275_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1275_run48_eq : (box17503_12_gram1275_run40.bind (run row17503Orientation.signs 1 0xa841)) = box17503_12_gram1275_run48 := by decide +kernel

private theorem box17503_12_gram1275_run : box17503_12_gram1273_right.bind (run row17503Orientation.signs 49 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a3819381a0818031) = box17503_12_gram1275_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a3819381a0818031 box17503_12_gram1275_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a8 box17503_12_gram1275_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943 box17503_12_gram1275_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a941 box17503_12_gram1275_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa8418490a14081408410409890a2a092905292a12130321032a99381a94191809052 box17503_12_gram1275_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa8418490a14081408410409890a2a0929052 box17503_12_gram1275_run40_eq (box17503_12_gram1275_run48_eq))))))

def box17503_12_gram1275 : Tree 11 := .close 49 0xa8418490a14081408410409890a2a092905292a12130321032a99381a9419180905292a195a8a9419180905292a19081a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a3819381a0818031
private theorem box17503_12_gram1275_checked : box17503_12_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1273_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1275_run (by decide +kernel)

def box17503_12_gram1273 : Tree 11 := .split 4 0x90319381a25151a8 1 8 (139477666303064) box17503_12_gram1274 box17503_12_gram1275
private theorem box17503_12_gram1273_checked : box17503_12_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1272_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1273_run box17503_12_gram1273_left_eq box17503_12_gram1273_right_eq box17503_12_gram1274_checked box17503_12_gram1275_checked

private def box17503_12_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1272_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a09381a25151a8a081))).map Grid.toRows)
private def box17503_12_gram1276_run0 : Option (Grid 11) := box17503_12_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1276_run0_eq : (box17503_12_gram1272_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a09381a25151a8a081)) = box17503_12_gram1276_run0 := by decide +kernel

private def box17503_12_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1276_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_12_gram1276_run8 : Option (Grid 11) := box17503_12_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1276_run8_eq : (box17503_12_gram1276_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_12_gram1276_run8 := by decide +kernel

private theorem box17503_12_gram1276_run : box17503_12_gram1272_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a285903182a09381a25151a8a081) = box17503_12_gram1276_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a285903182a09381a25151a8a081 box17503_12_gram1276_run0_eq (box17503_12_gram1276_run8_eq)

private def box17503_12_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1276_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1276_left : Option (Grid 11) := box17503_12_gram1276_leftRows.map Grid.ofRows
private theorem box17503_12_gram1276_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1276_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1276_left := by decide +kernel

private def box17503_12_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1276_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1276_right : Option (Grid 11) := box17503_12_gram1276_rightRows.map Grid.ofRows
private theorem box17503_12_gram1276_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1276_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1276_right := by decide +kernel

private def box17503_12_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1276_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1277_run0 : Option (Grid 11) := box17503_12_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1277_run0_eq : (box17503_12_gram1276_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram1277_run0 := by decide +kernel

private def box17503_12_gram1277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1277_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_12_gram1277_run8 : Option (Grid 11) := box17503_12_gram1277_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1277_run8_eq : (box17503_12_gram1277_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285954354a1a98193814381408182a0)) = box17503_12_gram1277_run8 := by decide +kernel

private def box17503_12_gram1277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1277_run8.bind (run row17503Orientation.signs 4 0x809490a29052a285))).map Grid.toRows)
private def box17503_12_gram1277_run16 : Option (Grid 11) := box17503_12_gram1277_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1277_run16_eq : (box17503_12_gram1277_run8.bind (run row17503Orientation.signs 4 0x809490a29052a285)) = box17503_12_gram1277_run16 := by decide +kernel

private theorem box17503_12_gram1277_run : box17503_12_gram1276_left.bind (run row17503Orientation.signs 20 0x809490a29052a2859285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram1277_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a29052a2859285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram1277_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a29052a2859285954354a1a98193814381408182a0 box17503_12_gram1277_run8_eq (box17503_12_gram1277_run16_eq))

def box17503_12_gram1277 : Tree 11 := .close 20 0x809490a29052a2859285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram1277_checked : box17503_12_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1276_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1277_run (by decide +kernel)

private def box17503_12_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1276_right.bind (run row17503Orientation.signs 8 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a850a8908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1278_run0 : Option (Grid 11) := box17503_12_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1278_run0_eq : (box17503_12_gram1276_right.bind (run row17503Orientation.signs 8 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a850a8908484a140a1a981a381a0818031)) = box17503_12_gram1278_run0 := by decide +kernel

private def box17503_12_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1278_run0.bind (run row17503Orientation.signs 8 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a8))).map Grid.toRows)
private def box17503_12_gram1278_run8 : Option (Grid 11) := box17503_12_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1278_run8_eq : (box17503_12_gram1278_run0.bind (run row17503Orientation.signs 8 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a8)) = box17503_12_gram1278_run8 := by decide +kernel

private def box17503_12_gram1278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1278_run8.bind (run row17503Orientation.signs 8 0x908490a2a09290814081a94184909180905292a121a0a285a9439543))).map Grid.toRows)
private def box17503_12_gram1278_run16 : Option (Grid 11) := box17503_12_gram1278_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1278_run16_eq : (box17503_12_gram1278_run8.bind (run row17503Orientation.signs 8 0x908490a2a09290814081a94184909180905292a121a0a285a9439543)) = box17503_12_gram1278_run16 := by decide +kernel

private def box17503_12_gram1278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1278_run16.bind (run row17503Orientation.signs 6 0x908490a2a09290814081a941))).map Grid.toRows)
private def box17503_12_gram1278_run24 : Option (Grid 11) := box17503_12_gram1278_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1278_run24_eq : (box17503_12_gram1278_run16.bind (run row17503Orientation.signs 6 0x908490a2a09290814081a941)) = box17503_12_gram1278_run24 := by decide +kernel

private theorem box17503_12_gram1278_run : box17503_12_gram1276_right.bind (run row17503Orientation.signs 30 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a850a8908484a140a1a981a381a0818031) = box17503_12_gram1278_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a850a8908484a140a1a981a381a0818031 box17503_12_gram1278_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a8 box17503_12_gram1278_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a2a09290814081a94184909180905292a121a0a285a9439543 box17503_12_gram1278_run16_eq (box17503_12_gram1278_run24_eq)))

def box17503_12_gram1278 : Tree 11 := .close 30 0x908490a2a09290814081a94184909180905292a121a0a285a943954354a1938143819081408182a053a891a850a8908484a140a1a981a381a0818031
private theorem box17503_12_gram1278_checked : box17503_12_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1276_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1278_run (by decide +kernel)

def box17503_12_gram1276 : Tree 11 := .split 11 0xa28582a0a28582a0a285903182a09381a25151a8a081 1 8 (139477666303064) box17503_12_gram1277 box17503_12_gram1278
private theorem box17503_12_gram1276_checked : box17503_12_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1272_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1276_run box17503_12_gram1276_left_eq box17503_12_gram1276_right_eq box17503_12_gram1277_checked box17503_12_gram1278_checked

def box17503_12_gram1272 : Tree 11 := .split 3 0x91a451a4a031 8 10 (-87961694398549) box17503_12_gram1273 box17503_12_gram1276
private theorem box17503_12_gram1272_checked : box17503_12_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1264_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1272_run box17503_12_gram1272_left_eq box17503_12_gram1272_right_eq box17503_12_gram1273_checked box17503_12_gram1276_checked

def box17503_12_gram1264 : Tree 11 := .split 1 0x8031 1 10 (137670265682877) box17503_12_gram1265 box17503_12_gram1272
private theorem box17503_12_gram1264_checked : box17503_12_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1256_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1264_run box17503_12_gram1264_left_eq box17503_12_gram1264_right_eq box17503_12_gram1265_checked box17503_12_gram1272_checked

def box17503_12_gram1256 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1257 box17503_12_gram1264
private theorem box17503_12_gram1256_checked : box17503_12_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1255_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1256_run box17503_12_gram1256_left_eq box17503_12_gram1256_right_eq box17503_12_gram1257_checked box17503_12_gram1264_checked

private theorem box17503_12_gram1279_run : box17503_12_gram1255_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1255_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1255_right

private def box17503_12_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1255_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1279_left : Option (Grid 11) := box17503_12_gram1279_leftRows.map Grid.ofRows
private theorem box17503_12_gram1279_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1255_right 0 0 1 8 (127412003606019) false = box17503_12_gram1279_left := by decide +kernel

private def box17503_12_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1255_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1279_right : Option (Grid 11) := box17503_12_gram1279_rightRows.map Grid.ofRows
private theorem box17503_12_gram1279_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1255_right 0 0 1 8 (127412003606019) true = box17503_12_gram1279_right := by decide +kernel

private def box17503_12_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1279_left.bind (run row17503Orientation.signs 7 0x90419184408184a040a1a0818031))).map Grid.toRows)
private def box17503_12_gram1280_run0 : Option (Grid 11) := box17503_12_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1280_run0_eq : (box17503_12_gram1279_left.bind (run row17503Orientation.signs 7 0x90419184408184a040a1a0818031)) = box17503_12_gram1280_run0 := by decide +kernel

private theorem box17503_12_gram1280_run : box17503_12_gram1279_left.bind (run row17503Orientation.signs 7 0x90419184408184a040a1a0818031) = box17503_12_gram1280_run0 :=
  box17503_12_gram1280_run0_eq

private def box17503_12_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1280_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1280_left : Option (Grid 11) := box17503_12_gram1280_leftRows.map Grid.ofRows
private theorem box17503_12_gram1280_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1280_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1280_left := by decide +kernel

private def box17503_12_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1280_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1280_right : Option (Grid 11) := box17503_12_gram1280_rightRows.map Grid.ofRows
private theorem box17503_12_gram1280_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1280_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1280_right := by decide +kernel

private def box17503_12_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1280_left.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a2859184408184a082a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_12_gram1281_run0 : Option (Grid 11) := box17503_12_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1281_run0_eq : (box17503_12_gram1280_left.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a2859184408184a082a04081a25184a051a850a8a081)) = box17503_12_gram1281_run0 := by decide +kernel

private def box17503_12_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1281_run0.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a28591844081))).map Grid.toRows)
private def box17503_12_gram1281_run8 : Option (Grid 11) := box17503_12_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1281_run8_eq : (box17503_12_gram1281_run0.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a28591844081)) = box17503_12_gram1281_run8 := by decide +kernel

private def box17503_12_gram1281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1281_run8.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a285))).map Grid.toRows)
private def box17503_12_gram1281_run16 : Option (Grid 11) := box17503_12_gram1281_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1281_run16_eq : (box17503_12_gram1281_run8.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a285)) = box17503_12_gram1281_run16 := by decide +kernel

private def box17503_12_gram1281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1281_run16.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198))).map Grid.toRows)
private def box17503_12_gram1281_run24 : Option (Grid 11) := box17503_12_gram1281_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1281_run24_eq : (box17503_12_gram1281_run16.bind (run row17503Orientation.signs 8 0x908490a2849292a182a042a021a09180a940a92042982198)) = box17503_12_gram1281_run24 := by decide +kernel

private def box17503_12_gram1281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1281_run24.bind (run row17503Orientation.signs 4 0x908490a2849292a1))).map Grid.toRows)
private def box17503_12_gram1281_run32 : Option (Grid 11) := box17503_12_gram1281_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1281_run32_eq : (box17503_12_gram1281_run24.bind (run row17503Orientation.signs 4 0x908490a2849292a1)) = box17503_12_gram1281_run32 := by decide +kernel

private theorem box17503_12_gram1281_run : box17503_12_gram1280_left.bind (run row17503Orientation.signs 36 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a2859184408184a082a04081a25184a051a850a8a081) = box17503_12_gram1281_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a2859184408184a082a04081a25184a051a850a8a081 box17503_12_gram1281_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a28591844081 box17503_12_gram1281_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a285 box17503_12_gram1281_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a2849292a182a042a021a09180a940a92042982198 box17503_12_gram1281_run24_eq (box17503_12_gram1281_run32_eq))))

def box17503_12_gram1281 : Tree 11 := .close 36 0x908490a2849292a182a042a021a09180a940a92042982198a285905292a1a98182a021a09580a28591849081408184a082a0a2859184408184a082a04081a25184a051a850a8a081
private theorem box17503_12_gram1281_checked : box17503_12_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1280_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1281_run (by decide +kernel)

private def box17503_12_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1280_right.bind (run row17503Orientation.signs 8 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285918484a082a0a25151a850a851a4a041))).map Grid.toRows)
private def box17503_12_gram1282_run0 : Option (Grid 11) := box17503_12_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1282_run0_eq : (box17503_12_gram1280_right.bind (run row17503Orientation.signs 8 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285918484a082a0a25151a850a851a4a041)) = box17503_12_gram1282_run0 := by decide +kernel

private def box17503_12_gram1282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1282_run0.bind (run row17503Orientation.signs 8 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285))).map Grid.toRows)
private def box17503_12_gram1282_run8 : Option (Grid 11) := box17503_12_gram1282_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1282_run8_eq : (box17503_12_gram1282_run0.bind (run row17503Orientation.signs 8 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285)) = box17503_12_gram1282_run8 := by decide +kernel

private def box17503_12_gram1282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1282_run8.bind (run row17503Orientation.signs 8 0x4210409821a4905292a14298a285958292a1a98182a0))).map Grid.toRows)
private def box17503_12_gram1282_run16 : Option (Grid 11) := box17503_12_gram1282_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1282_run16_eq : (box17503_12_gram1282_run8.bind (run row17503Orientation.signs 8 0x4210409821a4905292a14298a285958292a1a98182a0)) = box17503_12_gram1282_run16 := by decide +kernel

private def box17503_12_gram1282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1282_run16.bind (run row17503Orientation.signs 3 0x4210409821a4))).map Grid.toRows)
private def box17503_12_gram1282_run24 : Option (Grid 11) := box17503_12_gram1282_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1282_run24_eq : (box17503_12_gram1282_run16.bind (run row17503Orientation.signs 3 0x4210409821a4)) = box17503_12_gram1282_run24 := by decide +kernel

private theorem box17503_12_gram1282_run : box17503_12_gram1280_right.bind (run row17503Orientation.signs 27 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285918484a082a0a25151a850a851a4a041) = box17503_12_gram1282_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285918484a082a0a25151a850a851a4a041 box17503_12_gram1282_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285 box17503_12_gram1282_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4210409821a4905292a14298a285958292a1a98182a0 box17503_12_gram1282_run16_eq (box17503_12_gram1282_run24_eq)))

def box17503_12_gram1282 : Tree 11 := .close 27 0x4210409821a4905292a14298a285958292a1a98182a042a021a09580a2859081408182a0a285918484a082a0a25151a850a851a4a041
private theorem box17503_12_gram1282_checked : box17503_12_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1280_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1282_run (by decide +kernel)

def box17503_12_gram1280 : Tree 11 := .split 7 0x90419184408184a040a1a0818031 1 10 (137670265682877) box17503_12_gram1281 box17503_12_gram1282
private theorem box17503_12_gram1280_checked : box17503_12_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1279_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1280_run box17503_12_gram1280_left_eq box17503_12_gram1280_right_eq box17503_12_gram1281_checked box17503_12_gram1282_checked

private def box17503_12_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1279_right.bind (run row17503Orientation.signs 3 0xa081a0838031))).map Grid.toRows)
private def box17503_12_gram1283_run0 : Option (Grid 11) := box17503_12_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1283_run0_eq : (box17503_12_gram1279_right.bind (run row17503Orientation.signs 3 0xa081a0838031)) = box17503_12_gram1283_run0 := by decide +kernel

private theorem box17503_12_gram1283_run : box17503_12_gram1279_right.bind (run row17503Orientation.signs 3 0xa081a0838031) = box17503_12_gram1283_run0 :=
  box17503_12_gram1283_run0_eq

private def box17503_12_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1283_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1283_left : Option (Grid 11) := box17503_12_gram1283_leftRows.map Grid.ofRows
private theorem box17503_12_gram1283_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1283_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1283_left := by decide +kernel

private def box17503_12_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1283_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1283_right : Option (Grid 11) := box17503_12_gram1283_rightRows.map Grid.ofRows
private theorem box17503_12_gram1283_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1283_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1283_right := by decide +kernel

private def box17503_12_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1283_left.bind (run row17503Orientation.signs 2 0x84a1a081))).map Grid.toRows)
private def box17503_12_gram1284_run0 : Option (Grid 11) := box17503_12_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1284_run0_eq : (box17503_12_gram1283_left.bind (run row17503Orientation.signs 2 0x84a1a081)) = box17503_12_gram1284_run0 := by decide +kernel

private theorem box17503_12_gram1284_run : box17503_12_gram1283_left.bind (run row17503Orientation.signs 2 0x84a1a081) = box17503_12_gram1284_run0 :=
  box17503_12_gram1284_run0_eq

private def box17503_12_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1284_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1284_left : Option (Grid 11) := box17503_12_gram1284_leftRows.map Grid.ofRows
private theorem box17503_12_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1284_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1284_left := by decide +kernel

private def box17503_12_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1284_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1284_right : Option (Grid 11) := box17503_12_gram1284_rightRows.map Grid.ofRows
private theorem box17503_12_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1284_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1284_right := by decide +kernel

private def box17503_12_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1284_left.bind (run row17503Orientation.signs 8 0xa28582a0a285918484a082a054a14081a251904153a851a8a381))).map Grid.toRows)
private def box17503_12_gram1285_run0 : Option (Grid 11) := box17503_12_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1285_run0_eq : (box17503_12_gram1284_left.bind (run row17503Orientation.signs 8 0xa28582a0a285918484a082a054a14081a251904153a851a8a381)) = box17503_12_gram1285_run0 := by decide +kernel

private def box17503_12_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1285_run0.bind (run row17503Orientation.signs 5 0xa28582a0a285918484a0))).map Grid.toRows)
private def box17503_12_gram1285_run8 : Option (Grid 11) := box17503_12_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1285_run8_eq : (box17503_12_gram1285_run0.bind (run row17503Orientation.signs 5 0xa28582a0a285918484a0)) = box17503_12_gram1285_run8 := by decide +kernel

private theorem box17503_12_gram1285_run : box17503_12_gram1284_left.bind (run row17503Orientation.signs 13 0xa28582a0a285918484a082a054a14081a251904153a851a8a381) = box17503_12_gram1285_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a285918484a082a054a14081a251904153a851a8a381 box17503_12_gram1285_run0_eq (box17503_12_gram1285_run8_eq)

private def box17503_12_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1285_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1285_left : Option (Grid 11) := box17503_12_gram1285_leftRows.map Grid.ofRows
private theorem box17503_12_gram1285_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1285_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1285_left := by decide +kernel

private def box17503_12_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1285_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1285_right : Option (Grid 11) := box17503_12_gram1285_rightRows.map Grid.ofRows
private theorem box17503_12_gram1285_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1285_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1285_right := by decide +kernel

private def box17503_12_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1285_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8a2859184954384a193814381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram1286_run0 : Option (Grid 11) := box17503_12_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1286_run0_eq : (box17503_12_gram1285_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8a2859184954384a193814381a0814081803182a0)) = box17503_12_gram1286_run0 := by decide +kernel

private def box17503_12_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1286_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8a2859184))).map Grid.toRows)
private def box17503_12_gram1286_run8 : Option (Grid 11) := box17503_12_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1286_run8_eq : (box17503_12_gram1286_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8a2859184)) = box17503_12_gram1286_run8 := by decide +kernel

private def box17503_12_gram1286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1286_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_12_gram1286_run16 : Option (Grid 11) := box17503_12_gram1286_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1286_run16_eq : (box17503_12_gram1286_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_12_gram1286_run16 := by decide +kernel

private theorem box17503_12_gram1286_run : box17503_12_gram1285_left.bind (run row17503Orientation.signs 18 0x8094905292a1a981408184a021a050a8a2859184954384a193814381a0814081803182a0) = box17503_12_gram1286_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292a1a981408184a021a050a8a2859184954384a193814381a0814081803182a0 box17503_12_gram1286_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a981408184a021a050a8a2859184 box17503_12_gram1286_run8_eq (box17503_12_gram1286_run16_eq))

def box17503_12_gram1286 : Tree 11 := .close 18 0x8094905292a1a981408184a021a050a8a2859184954384a193814381a0814081803182a0
private theorem box17503_12_gram1286_checked : box17503_12_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1285_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1286_run (by decide +kernel)

private def box17503_12_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1285_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a8a2859184954384a193814381a081803182a0))).map Grid.toRows)
private def box17503_12_gram1287_run0 : Option (Grid 11) := box17503_12_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1287_run0_eq : (box17503_12_gram1285_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a8a2859184954384a193814381a081803182a0)) = box17503_12_gram1287_run0 := by decide +kernel

private def box17503_12_gram1287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1287_run0.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a8a285))).map Grid.toRows)
private def box17503_12_gram1287_run8 : Option (Grid 11) := box17503_12_gram1287_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1287_run8_eq : (box17503_12_gram1287_run0.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a8a285)) = box17503_12_gram1287_run8 := by decide +kernel

private theorem box17503_12_gram1287_run : box17503_12_gram1285_right.bind (run row17503Orientation.signs 16 0x84104098905292a1a98121a050a8a2859184954384a193814381a081803182a0) = box17503_12_gram1287_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x84104098905292a1a98121a050a8a2859184954384a193814381a081803182a0 box17503_12_gram1287_run0_eq (box17503_12_gram1287_run8_eq)

def box17503_12_gram1287 : Tree 11 := .close 16 0x84104098905292a1a98121a050a8a2859184954384a193814381a081803182a0
private theorem box17503_12_gram1287_checked : box17503_12_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1285_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1287_run (by decide +kernel)

def box17503_12_gram1285 : Tree 11 := .split 13 0xa28582a0a285918484a082a054a14081a251904153a851a8a381 1 8 (139477666303064) box17503_12_gram1286 box17503_12_gram1287
private theorem box17503_12_gram1285_checked : box17503_12_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1284_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1285_run box17503_12_gram1285_left_eq box17503_12_gram1285_right_eq box17503_12_gram1286_checked box17503_12_gram1287_checked

private def box17503_12_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1284_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251904184a053a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1288_run0 : Option (Grid 11) := box17503_12_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1288_run0_eq : (box17503_12_gram1284_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251904184a053a851a884a140a1a381a081)) = box17503_12_gram1288_run0 := by decide +kernel

private def box17503_12_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1288_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251))).map Grid.toRows)
private def box17503_12_gram1288_run8 : Option (Grid 11) := box17503_12_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1288_run8_eq : (box17503_12_gram1288_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251)) = box17503_12_gram1288_run8 := by decide +kernel

private def box17503_12_gram1288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1288_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1288_run16 : Option (Grid 11) := box17503_12_gram1288_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1288_run16_eq : (box17503_12_gram1288_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram1288_run16 := by decide +kernel

private theorem box17503_12_gram1288_run : box17503_12_gram1284_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251904184a053a851a884a140a1a381a081) = box17503_12_gram1288_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251904184a053a851a884a140a1a381a081 box17503_12_gram1288_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251 box17503_12_gram1288_run8_eq (box17503_12_gram1288_run16_eq))

private def box17503_12_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1288_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1288_left : Option (Grid 11) := box17503_12_gram1288_leftRows.map Grid.ofRows
private theorem box17503_12_gram1288_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1288_run16 0 0 1 8 (139477666303064) false = box17503_12_gram1288_left := by decide +kernel

private def box17503_12_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1288_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1288_right : Option (Grid 11) := box17503_12_gram1288_rightRows.map Grid.ofRows
private theorem box17503_12_gram1288_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1288_run16 0 0 1 8 (139477666303064) true = box17503_12_gram1288_right := by decide +kernel

private def box17503_12_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1288_left.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1a981a3814381a0814081803182a021a0))).map Grid.toRows)
private def box17503_12_gram1289_run0 : Option (Grid 11) := box17503_12_gram1289_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1289_run0_eq : (box17503_12_gram1288_left.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1a981a3814381a0814081803182a021a0)) = box17503_12_gram1289_run0 := by decide +kernel

private def box17503_12_gram1289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1289_run0.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1))).map Grid.toRows)
private def box17503_12_gram1289_run8 : Option (Grid 11) := box17503_12_gram1289_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1289_run8_eq : (box17503_12_gram1289_run0.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1)) = box17503_12_gram1289_run8 := by decide +kernel

private def box17503_12_gram1289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1289_run8.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a8))).map Grid.toRows)
private def box17503_12_gram1289_run16 : Option (Grid 11) := box17503_12_gram1289_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1289_run16_eq : (box17503_12_gram1289_run8.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a8)) = box17503_12_gram1289_run16 := by decide +kernel

private def box17503_12_gram1289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1289_run16.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a9817481))).map Grid.toRows)
private def box17503_12_gram1289_run24 : Option (Grid 11) := box17503_12_gram1289_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1289_run24_eq : (box17503_12_gram1289_run16.bind (run row17503Orientation.signs 8 0x9276928597a472a4429395439243a982958274a154a192a1a9817481)) = box17503_12_gram1289_run24 := by decide +kernel

private def box17503_12_gram1289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1289_run24.bind (run row17503Orientation.signs 6 0x9276928597a472a442939543))).map Grid.toRows)
private def box17503_12_gram1289_run32 : Option (Grid 11) := box17503_12_gram1289_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1289_run32_eq : (box17503_12_gram1289_run24.bind (run row17503Orientation.signs 6 0x9276928597a472a442939543)) = box17503_12_gram1289_run32 := by decide +kernel

private theorem box17503_12_gram1289_run : box17503_12_gram1288_left.bind (run row17503Orientation.signs 38 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1a981a3814381a0814081803182a021a0) = box17503_12_gram1289_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1a981a3814381a0814081803182a021a0 box17503_12_gram1289_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1 box17503_12_gram1289_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a8 box17503_12_gram1289_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9276928597a472a4429395439243a982958274a154a192a1a9817481 box17503_12_gram1289_run24_eq (box17503_12_gram1289_run32_eq))))

def box17503_12_gram1289 : Tree 11 := .close 38 0x9276928597a472a4429395439243a982958274a154a192a1a98174819381438184a082a042a021a0324053a851a84298a285918487a384a192a142a1a981a3814381a0814081803182a021a0
private theorem box17503_12_gram1289_checked : box17503_12_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1288_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1289_run (by decide +kernel)

private def box17503_12_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1288_right.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a2859184954384a1a38193814381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram1290_run0 : Option (Grid 11) := box17503_12_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1290_run0_eq : (box17503_12_gram1288_right.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a2859184954384a1a38193814381a0814081803182a0)) = box17503_12_gram1290_run0 := by decide +kernel

private def box17503_12_gram1290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1290_run0.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a28591849543))).map Grid.toRows)
private def box17503_12_gram1290_run8 : Option (Grid 11) := box17503_12_gram1290_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1290_run8_eq : (box17503_12_gram1290_run0.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a28591849543)) = box17503_12_gram1290_run8 := by decide +kernel

private def box17503_12_gram1290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1290_run8.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a0))).map Grid.toRows)
private def box17503_12_gram1290_run16 : Option (Grid 11) := box17503_12_gram1290_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1290_run16_eq : (box17503_12_gram1290_run8.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a0)) = box17503_12_gram1290_run16 := by decide +kernel

private def box17503_12_gram1290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1290_run16.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543))).map Grid.toRows)
private def box17503_12_gram1290_run24 : Option (Grid 11) := box17503_12_gram1290_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1290_run24_eq : (box17503_12_gram1290_run16.bind (run row17503Orientation.signs 8 0xa092a041a9404098a285928590849543)) = box17503_12_gram1290_run24 := by decide +kernel

private theorem box17503_12_gram1290_run : box17503_12_gram1288_right.bind (run row17503Orientation.signs 32 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a2859184954384a1a38193814381a0814081803182a0) = box17503_12_gram1290_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a2859184954384a1a38193814381a0814081803182a0 box17503_12_gram1290_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a28591849543 box17503_12_gram1290_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a0 box17503_12_gram1290_run16_eq (box17503_12_gram1290_run24_eq)))

def box17503_12_gram1290 : Tree 11 := .close 32 0xa092a041a9404098a285928590849543905254a192a1a98193814381408184a082a021a053a851a850a8a2859184954384a1a38193814381a0814081803182a0
private theorem box17503_12_gram1290_checked : box17503_12_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1288_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1290_run (by decide +kernel)

def box17503_12_gram1288 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a0a28584a082a042a0918454a14081a251904184a053a851a884a140a1a381a081 1 8 (139477666303064) box17503_12_gram1289 box17503_12_gram1290
private theorem box17503_12_gram1288_checked : box17503_12_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1284_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1288_run box17503_12_gram1288_left_eq box17503_12_gram1288_right_eq box17503_12_gram1289_checked box17503_12_gram1290_checked

def box17503_12_gram1284 : Tree 11 := .split 2 0x84a1a081 8 10 (-63107408756384) box17503_12_gram1285 box17503_12_gram1288
private theorem box17503_12_gram1284_checked : box17503_12_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1283_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1284_run box17503_12_gram1284_left_eq box17503_12_gram1284_right_eq box17503_12_gram1285_checked box17503_12_gram1288_checked

private def box17503_12_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1283_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram1291_run0 : Option (Grid 11) := box17503_12_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1291_run0_eq : (box17503_12_gram1283_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram1291_run0 := by decide +kernel

private theorem box17503_12_gram1291_run : box17503_12_gram1283_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram1291_run0 :=
  box17503_12_gram1291_run0_eq

private def box17503_12_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1291_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1291_left : Option (Grid 11) := box17503_12_gram1291_leftRows.map Grid.ofRows
private theorem box17503_12_gram1291_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1291_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1291_left := by decide +kernel

private def box17503_12_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1291_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1291_right : Option (Grid 11) := box17503_12_gram1291_rightRows.map Grid.ofRows
private theorem box17503_12_gram1291_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1291_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1291_right := by decide +kernel

private def box17503_12_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1291_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a884a1))).map Grid.toRows)
private def box17503_12_gram1292_run0 : Option (Grid 11) := box17503_12_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1292_run0_eq : (box17503_12_gram1291_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a884a1)) = box17503_12_gram1292_run0 := by decide +kernel

private def box17503_12_gram1292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1292_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram1292_run8 : Option (Grid 11) := box17503_12_gram1292_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1292_run8_eq : (box17503_12_gram1292_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram1292_run8 := by decide +kernel

private theorem box17503_12_gram1292_run : box17503_12_gram1291_left.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a28582a0a25151a884a1) = box17503_12_gram1292_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a25151a884a1 box17503_12_gram1292_run0_eq (box17503_12_gram1292_run8_eq)

private def box17503_12_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1292_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1292_left : Option (Grid 11) := box17503_12_gram1292_leftRows.map Grid.ofRows
private theorem box17503_12_gram1292_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1292_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1292_left := by decide +kernel

private def box17503_12_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1292_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1292_right : Option (Grid 11) := box17503_12_gram1292_rightRows.map Grid.ofRows
private theorem box17503_12_gram1292_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1292_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1292_right := by decide +kernel

private def box17503_12_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1292_left.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a891849084908384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_12_gram1293_run0 : Option (Grid 11) := box17503_12_gram1293_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1293_run0_eq : (box17503_12_gram1292_left.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a891849084908384a1a3819381a08140818031)) = box17503_12_gram1293_run0 := by decide +kernel

private def box17503_12_gram1293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1293_run0.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a89184))).map Grid.toRows)
private def box17503_12_gram1293_run8 : Option (Grid 11) := box17503_12_gram1293_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1293_run8_eq : (box17503_12_gram1293_run0.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a89184)) = box17503_12_gram1293_run8 := by decide +kernel

private def box17503_12_gram1293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1293_run8.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a981938143814081))).map Grid.toRows)
private def box17503_12_gram1293_run16 : Option (Grid 11) := box17503_12_gram1293_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1293_run16_eq : (box17503_12_gram1293_run8.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a981938143814081)) = box17503_12_gram1293_run16 := by decide +kernel

private def box17503_12_gram1293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1293_run16.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a285928591849084))).map Grid.toRows)
private def box17503_12_gram1293_run24 : Option (Grid 11) := box17503_12_gram1293_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1293_run24_eq : (box17503_12_gram1293_run16.bind (run row17503Orientation.signs 8 0xa9329381a9419180324042984098a285928591849084)) = box17503_12_gram1293_run24 := by decide +kernel

private def box17503_12_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1293_run24.bind (run row17503Orientation.signs 3 0xa9329381a941))).map Grid.toRows)
private def box17503_12_gram1293_run32 : Option (Grid 11) := box17503_12_gram1293_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1293_run32_eq : (box17503_12_gram1293_run24.bind (run row17503Orientation.signs 3 0xa9329381a941)) = box17503_12_gram1293_run32 := by decide +kernel

private theorem box17503_12_gram1293_run : box17503_12_gram1292_left.bind (run row17503Orientation.signs 35 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a891849084908384a1a3819381a08140818031) = box17503_12_gram1293_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a891849084908384a1a3819381a08140818031 box17503_12_gram1293_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a89184 box17503_12_gram1293_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a981938143814081 box17503_12_gram1293_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa9329381a9419180324042984098a285928591849084 box17503_12_gram1293_run24_eq (box17503_12_gram1293_run32_eq))))

def box17503_12_gram1293 : Tree 11 := .close 35 0xa9329381a9419180324042984098a2859285918490849543905254a192a1a98193814381408184a082a042a021a0958053a850a891849084908384a1a3819381a08140818031
private theorem box17503_12_gram1293_checked : box17503_12_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1292_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1293_run (by decide +kernel)

private def box17503_12_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1292_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_12_gram1294_run0 : Option (Grid 11) := box17503_12_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1294_run0_eq : (box17503_12_gram1292_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031)) = box17503_12_gram1294_run0 := by decide +kernel

private def box17503_12_gram1294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1294_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_12_gram1294_run8 : Option (Grid 11) := box17503_12_gram1294_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1294_run8_eq : (box17503_12_gram1294_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a9819381438182a053a8)) = box17503_12_gram1294_run8 := by decide +kernel

private def box17503_12_gram1294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1294_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285))).map Grid.toRows)
private def box17503_12_gram1294_run16 : Option (Grid 11) := box17503_12_gram1294_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1294_run16_eq : (box17503_12_gram1294_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285)) = box17503_12_gram1294_run16 := by decide +kernel

private theorem box17503_12_gram1294_run : box17503_12_gram1292_right.bind (run row17503Orientation.signs 21 0x809490a29052a2859285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031) = box17503_12_gram1294_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a29052a2859285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031 box17503_12_gram1294_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052a2859285a943954354a1a9819381438182a053a8 box17503_12_gram1294_run8_eq (box17503_12_gram1294_run16_eq))

def box17503_12_gram1294 : Tree 11 := .close 21 0x809490a29052a2859285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031
private theorem box17503_12_gram1294_checked : box17503_12_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1292_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1294_run (by decide +kernel)

def box17503_12_gram1292 : Tree 11 := .split 9 0xa28582a0a28582a0a28582a0a25151a884a1 1 8 (139477666303064) box17503_12_gram1293 box17503_12_gram1294
private theorem box17503_12_gram1292_checked : box17503_12_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1291_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1292_run box17503_12_gram1292_left_eq box17503_12_gram1292_right_eq box17503_12_gram1293_checked box17503_12_gram1294_checked

private def box17503_12_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1291_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a840a1a081))).map Grid.toRows)
private def box17503_12_gram1295_run0 : Option (Grid 11) := box17503_12_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1295_run0_eq : (box17503_12_gram1291_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a840a1a081)) = box17503_12_gram1295_run0 := by decide +kernel

private def box17503_12_gram1295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1295_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1295_run8 : Option (Grid 11) := box17503_12_gram1295_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1295_run8_eq : (box17503_12_gram1295_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_12_gram1295_run8 := by decide +kernel

private theorem box17503_12_gram1295_run : box17503_12_gram1291_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a840a1a081) = box17503_12_gram1295_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a840a1a081 box17503_12_gram1295_run0_eq (box17503_12_gram1295_run8_eq)

private def box17503_12_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1295_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1295_left : Option (Grid 11) := box17503_12_gram1295_leftRows.map Grid.ofRows
private theorem box17503_12_gram1295_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1295_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1295_left := by decide +kernel

private def box17503_12_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1295_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1295_right : Option (Grid 11) := box17503_12_gram1295_rightRows.map Grid.ofRows
private theorem box17503_12_gram1295_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1295_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1295_right := by decide +kernel

private def box17503_12_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1295_left.bind (run row17503Orientation.signs 8 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a0958050a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_12_gram1296_run0 : Option (Grid 11) := box17503_12_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1296_run0_eq : (box17503_12_gram1295_left.bind (run row17503Orientation.signs 8 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a0958050a89184908484a1a381a08140818031)) = box17503_12_gram1296_run0 := by decide +kernel

private def box17503_12_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1296_run0.bind (run row17503Orientation.signs 8 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a09580))).map Grid.toRows)
private def box17503_12_gram1296_run8 : Option (Grid 11) := box17503_12_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1296_run8_eq : (box17503_12_gram1296_run0.bind (run row17503Orientation.signs 8 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a09580)) = box17503_12_gram1296_run8 := by decide +kernel

private def box17503_12_gram1296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1296_run8.bind (run row17503Orientation.signs 8 0xa9329381a941918032404298a28591849084905292a1))).map Grid.toRows)
private def box17503_12_gram1296_run16 : Option (Grid 11) := box17503_12_gram1296_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1296_run16_eq : (box17503_12_gram1296_run8.bind (run row17503Orientation.signs 8 0xa9329381a941918032404298a28591849084905292a1)) = box17503_12_gram1296_run16 := by decide +kernel

private def box17503_12_gram1296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1296_run16.bind (run row17503Orientation.signs 3 0xa9329381a941))).map Grid.toRows)
private def box17503_12_gram1296_run24 : Option (Grid 11) := box17503_12_gram1296_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1296_run24_eq : (box17503_12_gram1296_run16.bind (run row17503Orientation.signs 3 0xa9329381a941)) = box17503_12_gram1296_run24 := by decide +kernel

private theorem box17503_12_gram1296_run : box17503_12_gram1295_left.bind (run row17503Orientation.signs 27 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a0958050a89184908484a1a381a08140818031) = box17503_12_gram1296_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a0958050a89184908484a1a381a08140818031 box17503_12_gram1296_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a09580 box17503_12_gram1296_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa9329381a941918032404298a28591849084905292a1 box17503_12_gram1296_run16_eq (box17503_12_gram1296_run24_eq)))

def box17503_12_gram1296 : Tree 11 := .close 27 0xa9329381a941918032404298a28591849084905292a1a9814381408184a082a042a021a0958050a89184908484a1a381a08140818031
private theorem box17503_12_gram1296_checked : box17503_12_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1295_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1296_run (by decide +kernel)

private def box17503_12_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1295_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408153a851a850a8918484a1a3818031))).map Grid.toRows)
private def box17503_12_gram1297_run0 : Option (Grid 11) := box17503_12_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1297_run0_eq : (box17503_12_gram1295_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408153a851a850a8918484a1a3818031)) = box17503_12_gram1297_run0 := by decide +kernel

private def box17503_12_gram1297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1297_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381))).map Grid.toRows)
private def box17503_12_gram1297_run8 : Option (Grid 11) := box17503_12_gram1297_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1297_run8_eq : (box17503_12_gram1297_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381)) = box17503_12_gram1297_run8 := by decide +kernel

private theorem box17503_12_gram1297_run : box17503_12_gram1295_right.bind (run row17503Orientation.signs 15 0x809490529285954354a193814381408153a851a850a8918484a1a3818031) = box17503_12_gram1297_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490529285954354a193814381408153a851a850a8918484a1a3818031 box17503_12_gram1297_run0_eq (box17503_12_gram1297_run8_eq)

def box17503_12_gram1297 : Tree 11 := .close 15 0x809490529285954354a193814381408153a851a850a8918484a1a3818031
private theorem box17503_12_gram1297_checked : box17503_12_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1295_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1297_run (by decide +kernel)

def box17503_12_gram1295 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a28582a0a251904184a051a840a1a081 1 8 (139477666303064) box17503_12_gram1296 box17503_12_gram1297
private theorem box17503_12_gram1295_checked : box17503_12_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1291_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1295_run box17503_12_gram1295_left_eq box17503_12_gram1295_right_eq box17503_12_gram1296_checked box17503_12_gram1297_checked

def box17503_12_gram1291 : Tree 11 := .split 1 0xa041 8 10 (-63107408756384) box17503_12_gram1292 box17503_12_gram1295
private theorem box17503_12_gram1291_checked : box17503_12_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1283_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1291_run box17503_12_gram1291_left_eq box17503_12_gram1291_right_eq box17503_12_gram1292_checked box17503_12_gram1295_checked

def box17503_12_gram1283 : Tree 11 := .split 3 0xa081a0838031 1 10 (137670265682877) box17503_12_gram1284 box17503_12_gram1291
private theorem box17503_12_gram1283_checked : box17503_12_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1279_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1283_run box17503_12_gram1283_left_eq box17503_12_gram1283_right_eq box17503_12_gram1284_checked box17503_12_gram1291_checked

def box17503_12_gram1279 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1280 box17503_12_gram1283
private theorem box17503_12_gram1279_checked : box17503_12_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1255_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1279_run box17503_12_gram1279_left_eq box17503_12_gram1279_right_eq box17503_12_gram1280_checked box17503_12_gram1283_checked

def box17503_12_gram1255 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-75534551577466) box17503_12_gram1256 box17503_12_gram1279
theorem box17503_12_gram1255_checked : box17503_12_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1229_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1255_run box17503_12_gram1255_left_eq box17503_12_gram1255_right_eq box17503_12_gram1256_checked box17503_12_gram1279_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
