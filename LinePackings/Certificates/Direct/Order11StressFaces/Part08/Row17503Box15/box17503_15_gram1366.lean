module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1332_right.bind (run row17503Orientation.signs 4 0xa371718387a1a031))).map Grid.toRows)
private def box17503_15_gram1366_run0 : Option (Grid 11) := box17503_15_gram1366_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1366_run0_eq : (box17503_15_gram1332_right.bind (run row17503Orientation.signs 4 0xa371718387a1a031)) = box17503_15_gram1366_run0 := by decide +kernel

private theorem box17503_15_gram1366_run : box17503_15_gram1332_right.bind (run row17503Orientation.signs 4 0xa371718387a1a031) = box17503_15_gram1366_run0 :=
  box17503_15_gram1366_run0_eq

private def box17503_15_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1366_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram1366_left : Option (Grid 11) := box17503_15_gram1366_leftRows.map Grid.ofRows
private theorem box17503_15_gram1366_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1366_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram1366_left := by decide +kernel

private def box17503_15_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1366_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram1366_right : Option (Grid 11) := box17503_15_gram1366_rightRows.map Grid.ofRows
private theorem box17503_15_gram1366_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1366_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram1366_right := by decide +kernel

private def box17503_15_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1366_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_15_gram1367_run0 : Option (Grid 11) := box17503_15_gram1367_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1367_run0_eq : (box17503_15_gram1366_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_15_gram1367_run0 := by decide +kernel

private theorem box17503_15_gram1367_run : box17503_15_gram1366_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_15_gram1367_run0 :=
  box17503_15_gram1367_run0_eq

def box17503_15_gram1367 : Tree 11 := .close 1 0x87a1
private theorem box17503_15_gram1367_checked : box17503_15_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1366_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1367_run (by decide +kernel)

private def box17503_15_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1366_right.bind (run row17503Orientation.signs 8 0x91a4a941903191a4a94191a4a94153a891a886a7))).map Grid.toRows)
private def box17503_15_gram1368_run0 : Option (Grid 11) := box17503_15_gram1368_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1368_run0_eq : (box17503_15_gram1366_right.bind (run row17503Orientation.signs 8 0x91a4a941903191a4a94191a4a94153a891a886a7)) = box17503_15_gram1368_run0 := by decide +kernel

private def box17503_15_gram1368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1368_run0.bind (run row17503Orientation.signs 2 0x91a4a941))).map Grid.toRows)
private def box17503_15_gram1368_run8 : Option (Grid 11) := box17503_15_gram1368_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1368_run8_eq : (box17503_15_gram1368_run0.bind (run row17503Orientation.signs 2 0x91a4a941)) = box17503_15_gram1368_run8 := by decide +kernel

private theorem box17503_15_gram1368_run : box17503_15_gram1366_right.bind (run row17503Orientation.signs 10 0x91a4a941903191a4a94191a4a94153a891a886a7) = box17503_15_gram1368_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a4a941903191a4a94191a4a94153a891a886a7 box17503_15_gram1368_run0_eq (box17503_15_gram1368_run8_eq)

private def box17503_15_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1368_run8 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1368_left : Option (Grid 11) := box17503_15_gram1368_leftRows.map Grid.ofRows
private theorem box17503_15_gram1368_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1368_run8 0 0 1 8 (129488755795221) false = box17503_15_gram1368_left := by decide +kernel

private def box17503_15_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1368_run8 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1368_right : Option (Grid 11) := box17503_15_gram1368_rightRows.map Grid.ofRows
private theorem box17503_15_gram1368_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1368_run8 0 0 1 8 (129488755795221) true = box17503_15_gram1368_right := by decide +kernel

private def box17503_15_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1368_left.bind (run row17503Orientation.signs 8 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8519895a3718384a19381a08190818031))).map Grid.toRows)
private def box17503_15_gram1369_run0 : Option (Grid 11) := box17503_15_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1369_run0_eq : (box17503_15_gram1368_left.bind (run row17503Orientation.signs 8 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8519895a3718384a19381a08190818031)) = box17503_15_gram1369_run0 := by decide +kernel

private def box17503_15_gram1369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1369_run0.bind (run row17503Orientation.signs 8 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8))).map Grid.toRows)
private def box17503_15_gram1369_run8 : Option (Grid 11) := box17503_15_gram1369_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1369_run8_eq : (box17503_15_gram1369_run0.bind (run row17503Orientation.signs 8 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8)) = box17503_15_gram1369_run8 := by decide +kernel

private def box17503_15_gram1369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1369_run8.bind (run row17503Orientation.signs 8 0xa0855042429692a3a2858240429692714251))).map Grid.toRows)
private def box17503_15_gram1369_run16 : Option (Grid 11) := box17503_15_gram1369_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1369_run16_eq : (box17503_15_gram1369_run8.bind (run row17503Orientation.signs 8 0xa0855042429692a3a2858240429692714251)) = box17503_15_gram1369_run16 := by decide +kernel

private def box17503_15_gram1369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1369_run16.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_15_gram1369_run24 : Option (Grid 11) := box17503_15_gram1369_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1369_run24_eq : (box17503_15_gram1369_run16.bind (run row17503Orientation.signs 1 0xa085)) = box17503_15_gram1369_run24 := by decide +kernel

private theorem box17503_15_gram1369_run : box17503_15_gram1368_left.bind (run row17503Orientation.signs 25 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8519895a3718384a19381a08190818031) = box17503_15_gram1369_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8519895a3718384a19381a08190818031 box17503_15_gram1369_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8 box17503_15_gram1369_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa0855042429692a3a2858240429692714251 box17503_15_gram1369_run16_eq (box17503_15_gram1369_run24_eq)))

def box17503_15_gram1369 : Tree 11 := .close 25 0xa0855042429692a3a2858240429692714251648054a36052978143814081849050a8519895a3718384a19381a08190818031
private theorem box17503_15_gram1369_checked : box17503_15_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1368_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1369_run (by decide +kernel)

private def box17503_15_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1368_right.bind (run row17503Orientation.signs 1 0x83a1))).map Grid.toRows)
private def box17503_15_gram1370_run0 : Option (Grid 11) := box17503_15_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1370_run0_eq : (box17503_15_gram1368_right.bind (run row17503Orientation.signs 1 0x83a1)) = box17503_15_gram1370_run0 := by decide +kernel

private theorem box17503_15_gram1370_run : box17503_15_gram1368_right.bind (run row17503Orientation.signs 1 0x83a1) = box17503_15_gram1370_run0 :=
  box17503_15_gram1370_run0_eq

def box17503_15_gram1370 : Tree 11 := .close 1 0x83a1
private theorem box17503_15_gram1370_checked : box17503_15_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1368_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1370_run (by decide +kernel)

def box17503_15_gram1368 : Tree 11 := .split 10 0x91a4a941903191a4a94191a4a94153a891a886a7 1 8 (129488755795221) box17503_15_gram1369 box17503_15_gram1370
private theorem box17503_15_gram1368_checked : box17503_15_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1366_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1368_run box17503_15_gram1368_left_eq box17503_15_gram1368_right_eq box17503_15_gram1369_checked box17503_15_gram1370_checked

def box17503_15_gram1366 : Tree 11 := .split 4 0xa371718387a1a031 8 10 (-127423732327198) box17503_15_gram1367 box17503_15_gram1368
theorem box17503_15_gram1366_checked : box17503_15_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1332_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1366_run box17503_15_gram1366_left_eq box17503_15_gram1366_right_eq box17503_15_gram1367_checked box17503_15_gram1368_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
