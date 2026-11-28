module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram404_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_22_gram424_run0 : Option (Grid 12) := box30328_22_gram424_run0Rows.map Grid.ofRows
private theorem box30328_22_gram424_run0_eq : (box30328_22_gram404_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_22_gram424_run0 := by decide +kernel

private theorem box30328_22_gram424_run : box30328_22_gram404_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_22_gram424_run0 :=
  box30328_22_gram424_run0_eq

private def box30328_22_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram424_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram424_left : Option (Grid 12) := box30328_22_gram424_leftRows.map Grid.ofRows
private theorem box30328_22_gram424_left_eq : splitChild? row30328Orientation.signs box30328_22_gram424_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram424_left := by decide +kernel

private def box30328_22_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram424_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram424_right : Option (Grid 12) := box30328_22_gram424_rightRows.map Grid.ofRows
private theorem box30328_22_gram424_right_eq : splitChild? row30328Orientation.signs box30328_22_gram424_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram424_right := by decide +kernel

private def box30328_22_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram424_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram425_run0 : Option (Grid 12) := box30328_22_gram425_run0Rows.map Grid.ofRows
private theorem box30328_22_gram425_run0_eq : (box30328_22_gram424_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram425_run0 := by decide +kernel

private theorem box30328_22_gram425_run : box30328_22_gram424_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram425_run0 :=
  box30328_22_gram425_run0_eq

def box30328_22_gram425 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram425_checked : box30328_22_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram424_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram425_run (by decide +kernel)

private def box30328_22_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram424_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_22_gram426_run0 : Option (Grid 12) := box30328_22_gram426_run0Rows.map Grid.ofRows
private theorem box30328_22_gram426_run0_eq : (box30328_22_gram424_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075)) = box30328_22_gram426_run0 := by decide +kernel

private theorem box30328_22_gram426_run : box30328_22_gram424_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075) = box30328_22_gram426_run0 :=
  box30328_22_gram426_run0_eq

private def box30328_22_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram426_run0 0 0 0 5 (196627619464293) false).map Grid.toRows)
private def box30328_22_gram426_left : Option (Grid 12) := box30328_22_gram426_leftRows.map Grid.ofRows
private theorem box30328_22_gram426_left_eq : splitChild? row30328Orientation.signs box30328_22_gram426_run0 0 0 0 5 (196627619464293) false = box30328_22_gram426_left := by decide +kernel

private def box30328_22_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram426_run0 0 0 0 5 (196627619464293) true).map Grid.toRows)
private def box30328_22_gram426_right : Option (Grid 12) := box30328_22_gram426_rightRows.map Grid.ofRows
private theorem box30328_22_gram426_right_eq : splitChild? row30328Orientation.signs box30328_22_gram426_run0 0 0 0 5 (196627619464293) true = box30328_22_gram426_right := by decide +kernel

private def box30328_22_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram426_left.bind (run row30328Orientation.signs 22 0x3120a8b7a2b5a0b5b1a580736072b05287b0a1b0b2a072a0b1a571a5b0a5b052a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_22_gram427_run0 : Option (Grid 12) := box30328_22_gram427_run0Rows.map Grid.ofRows
private theorem box30328_22_gram427_run0_eq : (box30328_22_gram426_left.bind (run row30328Orientation.signs 22 0x3120a8b7a2b5a0b5b1a580736072b05287b0a1b0b2a072a0b1a571a5b0a5b052a1b0b2a0a0b5b0a5b0522150)) = box30328_22_gram427_run0 := by decide +kernel

private theorem box30328_22_gram427_run : box30328_22_gram426_left.bind (run row30328Orientation.signs 22 0x3120a8b7a2b5a0b5b1a580736072b05287b0a1b0b2a072a0b1a571a5b0a5b052a1b0b2a0a0b5b0a5b0522150) = box30328_22_gram427_run0 :=
  box30328_22_gram427_run0_eq

private def box30328_22_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram427_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram427_left : Option (Grid 12) := box30328_22_gram427_leftRows.map Grid.ofRows
private theorem box30328_22_gram427_left_eq : splitChild? row30328Orientation.signs box30328_22_gram427_run0 0 0 0 7 (105357406632722) false = box30328_22_gram427_left := by decide +kernel

private def box30328_22_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram427_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram427_right : Option (Grid 12) := box30328_22_gram427_rightRows.map Grid.ofRows
private theorem box30328_22_gram427_right_eq : splitChild? row30328Orientation.signs box30328_22_gram427_run0 0 0 0 7 (105357406632722) true = box30328_22_gram427_right := by decide +kernel

private def box30328_22_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram427_left.bind (run row30328Orientation.signs 32 0x652065878765607365328730652063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130b310531063b882b6b3763172805282a0867063703270713082b6a8533172607272a032a08670a37053707130))).map Grid.toRows)
private def box30328_22_gram428_run0 : Option (Grid 12) := box30328_22_gram428_run0Rows.map Grid.ofRows
private theorem box30328_22_gram428_run0_eq : (box30328_22_gram427_left.bind (run row30328Orientation.signs 32 0x652065878765607365328730652063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130b310531063b882b6b3763172805282a0867063703270713082b6a8533172607272a032a08670a37053707130)) = box30328_22_gram428_run0 := by decide +kernel

private def box30328_22_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram428_run0.bind (run row30328Orientation.signs 20 0x652065878765607365328730652063b8b3a5867380738753a372805282a08730b3105310321063b8))).map Grid.toRows)
private def box30328_22_gram428_run32 : Option (Grid 12) := box30328_22_gram428_run32Rows.map Grid.ofRows
private theorem box30328_22_gram428_run32_eq : (box30328_22_gram428_run0.bind (run row30328Orientation.signs 20 0x652065878765607365328730652063b8b3a5867380738753a372805282a08730b3105310321063b8)) = box30328_22_gram428_run32 := by decide +kernel

private theorem box30328_22_gram428_run : box30328_22_gram427_left.bind (run row30328Orientation.signs 52 0x652065878765607365328730652063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130b310531063b882b6b3763172805282a0867063703270713082b6a8533172607272a032a08670a37053707130) = box30328_22_gram428_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x652065878765607365328730652063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130b310531063b882b6b3763172805282a0867063703270713082b6a8533172607272a032a08670a37053707130 box30328_22_gram428_run0_eq (box30328_22_gram428_run32_eq)

def box30328_22_gram428 : Tree 12 := .close 52 0x652065878765607365328730652063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130b310531063b882b6b3763172805282a0867063703270713082b6a8533172607272a032a08670a37053707130
private theorem box30328_22_gram428_checked : box30328_22_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram427_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram428_run (by decide +kernel)

private def box30328_22_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram427_right.bind (run row30328Orientation.signs 25 0x807387628052853282a072a032a082b6a2b58073a853a37287b0b2a072a032a08670a370b0a5a0738073607287b053707250))).map Grid.toRows)
private def box30328_22_gram429_run0 : Option (Grid 12) := box30328_22_gram429_run0Rows.map Grid.ofRows
private theorem box30328_22_gram429_run0_eq : (box30328_22_gram427_right.bind (run row30328Orientation.signs 25 0x807387628052853282a072a032a082b6a2b58073a853a37287b0b2a072a032a08670a370b0a5a0738073607287b053707250)) = box30328_22_gram429_run0 := by decide +kernel

private theorem box30328_22_gram429_run : box30328_22_gram427_right.bind (run row30328Orientation.signs 25 0x807387628052853282a072a032a082b6a2b58073a853a37287b0b2a072a032a08670a370b0a5a0738073607287b053707250) = box30328_22_gram429_run0 :=
  box30328_22_gram429_run0_eq

def box30328_22_gram429 : Tree 12 := .close 25 0x807387628052853282a072a032a082b6a2b58073a853a37287b0b2a072a032a08670a370b0a5a0738073607287b053707250
private theorem box30328_22_gram429_checked : box30328_22_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram427_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram429_run (by decide +kernel)

def box30328_22_gram427 : Tree 12 := .split 22 0x3120a8b7a2b5a0b5b1a580736072b05287b0a1b0b2a072a0b1a571a5b0a5b052a1b0b2a0a0b5b0a5b0522150 0 7 (105357406632722) box30328_22_gram428 box30328_22_gram429
private theorem box30328_22_gram427_checked : box30328_22_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram426_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram427_run box30328_22_gram427_left_eq box30328_22_gram427_right_eq box30328_22_gram428_checked box30328_22_gram429_checked

private def box30328_22_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram426_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram430_run0 : Option (Grid 12) := box30328_22_gram430_run0Rows.map Grid.ofRows
private theorem box30328_22_gram430_run0_eq : (box30328_22_gram426_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram430_run0 := by decide +kernel

private theorem box30328_22_gram430_run : box30328_22_gram426_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram430_run0 :=
  box30328_22_gram430_run0_eq

def box30328_22_gram430 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram430_checked : box30328_22_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram426_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram430_run (by decide +kernel)

def box30328_22_gram426 : Tree 12 := .split 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075 0 5 (196627619464293) box30328_22_gram427 box30328_22_gram430
private theorem box30328_22_gram426_checked : box30328_22_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram424_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram426_run box30328_22_gram426_left_eq box30328_22_gram426_right_eq box30328_22_gram427_checked box30328_22_gram430_checked

def box30328_22_gram424 : Tree 12 := .split 1 0xa073 5 7 (-145365376474197) box30328_22_gram425 box30328_22_gram426
theorem box30328_22_gram424_checked : box30328_22_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram404_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram424_run box30328_22_gram424_left_eq box30328_22_gram424_right_eq box30328_22_gram425_checked box30328_22_gram426_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
