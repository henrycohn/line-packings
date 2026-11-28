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
private def box17503_10_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram421_left.bind (run row17503Orientation.signs 3 0xa38787a18731))).map Grid.toRows)
private def box17503_10_gram422_run0 : Option (Grid 11) := box17503_10_gram422_run0Rows.map Grid.ofRows
private theorem box17503_10_gram422_run0_eq : (box17503_10_gram421_left.bind (run row17503Orientation.signs 3 0xa38787a18731)) = box17503_10_gram422_run0 := by decide +kernel

private theorem box17503_10_gram422_run : box17503_10_gram421_left.bind (run row17503Orientation.signs 3 0xa38787a18731) = box17503_10_gram422_run0 :=
  box17503_10_gram422_run0_eq

private def box17503_10_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram422_run0 0 0 1 10 (48642364048420) false).map Grid.toRows)
private def box17503_10_gram422_left : Option (Grid 11) := box17503_10_gram422_leftRows.map Grid.ofRows
private theorem box17503_10_gram422_left_eq : splitChild? row17503Orientation.signs box17503_10_gram422_run0 0 0 1 10 (48642364048420) false = box17503_10_gram422_left := by decide +kernel

private def box17503_10_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram422_run0 0 0 1 10 (48642364048420) true).map Grid.toRows)
private def box17503_10_gram422_right : Option (Grid 11) := box17503_10_gram422_rightRows.map Grid.ofRows
private theorem box17503_10_gram422_right_eq : splitChild? row17503Orientation.signs box17503_10_gram422_run0 0 0 1 10 (48642364048420) true = box17503_10_gram422_right := by decide +kernel

private def box17503_10_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram422_left.bind (run row17503Orientation.signs 6 0xa18787a3a87387a1a871a371))).map Grid.toRows)
private def box17503_10_gram423_run0 : Option (Grid 11) := box17503_10_gram423_run0Rows.map Grid.ofRows
private theorem box17503_10_gram423_run0_eq : (box17503_10_gram422_left.bind (run row17503Orientation.signs 6 0xa18787a3a87387a1a871a371)) = box17503_10_gram423_run0 := by decide +kernel

private theorem box17503_10_gram423_run : box17503_10_gram422_left.bind (run row17503Orientation.signs 6 0xa18787a3a87387a1a871a371) = box17503_10_gram423_run0 :=
  box17503_10_gram423_run0_eq

def box17503_10_gram423 : Tree 11 := .close 6 0xa18787a3a87387a1a871a371
private theorem box17503_10_gram423_checked : box17503_10_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram422_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram423_run (by decide +kernel)

private def box17503_10_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram422_right.bind (run row17503Orientation.signs 3 0xa38787a1a871))).map Grid.toRows)
private def box17503_10_gram424_run0 : Option (Grid 11) := box17503_10_gram424_run0Rows.map Grid.ofRows
private theorem box17503_10_gram424_run0_eq : (box17503_10_gram422_right.bind (run row17503Orientation.signs 3 0xa38787a1a871)) = box17503_10_gram424_run0 := by decide +kernel

private theorem box17503_10_gram424_run : box17503_10_gram422_right.bind (run row17503Orientation.signs 3 0xa38787a1a871) = box17503_10_gram424_run0 :=
  box17503_10_gram424_run0_eq

private def box17503_10_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram424_run0 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram424_left : Option (Grid 11) := box17503_10_gram424_leftRows.map Grid.ofRows
private theorem box17503_10_gram424_left_eq : splitChild? row17503Orientation.signs box17503_10_gram424_run0 0 0 1 8 (53122524400617) false = box17503_10_gram424_left := by decide +kernel

private def box17503_10_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram424_run0 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram424_right : Option (Grid 11) := box17503_10_gram424_rightRows.map Grid.ofRows
private theorem box17503_10_gram424_right_eq : splitChild? row17503Orientation.signs box17503_10_gram424_run0 0 0 1 8 (53122524400617) true = box17503_10_gram424_right := by decide +kernel

private def box17503_10_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram424_left.bind (run row17503Orientation.signs 8 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871a04180414031a38787a384a14381a871))).map Grid.toRows)
private def box17503_10_gram425_run0 : Option (Grid 11) := box17503_10_gram425_run0Rows.map Grid.ofRows
private theorem box17503_10_gram425_run0_eq : (box17503_10_gram424_left.bind (run row17503Orientation.signs 8 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871a04180414031a38787a384a14381a871)) = box17503_10_gram425_run0 := by decide +kernel

private def box17503_10_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram425_run0.bind (run row17503Orientation.signs 8 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871))).map Grid.toRows)
private def box17503_10_gram425_run8 : Option (Grid 11) := box17503_10_gram425_run8Rows.map Grid.ofRows
private theorem box17503_10_gram425_run8_eq : (box17503_10_gram425_run0.bind (run row17503Orientation.signs 8 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871)) = box17503_10_gram425_run8 := by decide +kernel

private def box17503_10_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram425_run8.bind (run row17503Orientation.signs 8 0x857287a175a182a172a1a87151a021a0a180))).map Grid.toRows)
private def box17503_10_gram425_run16 : Option (Grid 11) := box17503_10_gram425_run16Rows.map Grid.ofRows
private theorem box17503_10_gram425_run16_eq : (box17503_10_gram425_run8.bind (run row17503Orientation.signs 8 0x857287a175a182a172a1a87151a021a0a180)) = box17503_10_gram425_run16 := by decide +kernel

private def box17503_10_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram425_run16.bind (run row17503Orientation.signs 1 0x8572))).map Grid.toRows)
private def box17503_10_gram425_run24 : Option (Grid 11) := box17503_10_gram425_run24Rows.map Grid.ofRows
private theorem box17503_10_gram425_run24_eq : (box17503_10_gram425_run16.bind (run row17503Orientation.signs 1 0x8572)) = box17503_10_gram425_run24 := by decide +kernel

private theorem box17503_10_gram425_run : box17503_10_gram424_left.bind (run row17503Orientation.signs 25 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871a04180414031a38787a384a14381a871) = box17503_10_gram425_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871a04180414031a38787a384a14381a871 box17503_10_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871 box17503_10_gram425_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x857287a175a182a172a1a87151a021a0a180 box17503_10_gram425_run16_eq (box17503_10_gram425_run24_eq)))

def box17503_10_gram425 : Tree 11 := .close 25 0x857287a175a182a172a1a87151a021a0a180a8505120a21075a850a887a3a081a871a04180414031a38787a384a14381a871
private theorem box17503_10_gram425_checked : box17503_10_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram424_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram425_run (by decide +kernel)

private def box17503_10_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram424_right.bind (run row17503Orientation.signs 5 0x81a787a3a873a381a871))).map Grid.toRows)
private def box17503_10_gram426_run0 : Option (Grid 11) := box17503_10_gram426_run0Rows.map Grid.ofRows
private theorem box17503_10_gram426_run0_eq : (box17503_10_gram424_right.bind (run row17503Orientation.signs 5 0x81a787a3a873a381a871)) = box17503_10_gram426_run0 := by decide +kernel

private theorem box17503_10_gram426_run : box17503_10_gram424_right.bind (run row17503Orientation.signs 5 0x81a787a3a873a381a871) = box17503_10_gram426_run0 :=
  box17503_10_gram426_run0_eq

def box17503_10_gram426 : Tree 11 := .close 5 0x81a787a3a873a381a871
private theorem box17503_10_gram426_checked : box17503_10_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram424_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram426_run (by decide +kernel)

def box17503_10_gram424 : Tree 11 := .split 3 0xa38787a1a871 1 8 (53122524400617) box17503_10_gram425 box17503_10_gram426
private theorem box17503_10_gram424_checked : box17503_10_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram422_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram424_run box17503_10_gram424_left_eq box17503_10_gram424_right_eq box17503_10_gram425_checked box17503_10_gram426_checked

def box17503_10_gram422 : Tree 11 := .split 3 0xa38787a18731 1 10 (48642364048420) box17503_10_gram423 box17503_10_gram424
theorem box17503_10_gram422_checked : box17503_10_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram421_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram422_run box17503_10_gram422_left_eq box17503_10_gram422_right_eq box17503_10_gram423_checked box17503_10_gram424_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
