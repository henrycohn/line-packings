module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram231_run : box17503_8_gram230_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram230_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram230_left

private def box17503_8_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram230_left 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram231_left : Option (Grid 11) := box17503_8_gram231_leftRows.map Grid.ofRows
private theorem box17503_8_gram231_left_eq : splitChild? row17503Orientation.signs box17503_8_gram230_left 0 0 8 10 (-122349429750259) false = box17503_8_gram231_left := by decide +kernel

private def box17503_8_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram230_left 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram231_right : Option (Grid 11) := box17503_8_gram231_rightRows.map Grid.ofRows
private theorem box17503_8_gram231_right_eq : splitChild? row17503Orientation.signs box17503_8_gram230_left 0 0 8 10 (-122349429750259) true = box17503_8_gram231_right := by decide +kernel

private def box17503_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram231_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_8_gram232_run0 : Option (Grid 11) := box17503_8_gram232_run0Rows.map Grid.ofRows
private theorem box17503_8_gram232_run0_eq : (box17503_8_gram231_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_8_gram232_run0 := by decide +kernel

private theorem box17503_8_gram232_run : box17503_8_gram231_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_8_gram232_run0 :=
  box17503_8_gram232_run0_eq

private def box17503_8_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram232_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram232_left : Option (Grid 11) := box17503_8_gram232_leftRows.map Grid.ofRows
private theorem box17503_8_gram232_left_eq : splitChild? row17503Orientation.signs box17503_8_gram232_run0 0 0 1 8 (173611780115567) false = box17503_8_gram232_left := by decide +kernel

private def box17503_8_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram232_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram232_right : Option (Grid 11) := box17503_8_gram232_rightRows.map Grid.ofRows
private theorem box17503_8_gram232_right_eq : splitChild? row17503Orientation.signs box17503_8_gram232_run0 0 0 1 8 (173611780115567) true = box17503_8_gram232_right := by decide +kernel

private def box17503_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram232_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_8_gram233_run0 : Option (Grid 11) := box17503_8_gram233_run0Rows.map Grid.ofRows
private theorem box17503_8_gram233_run0_eq : (box17503_8_gram232_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_8_gram233_run0 := by decide +kernel

private theorem box17503_8_gram233_run : box17503_8_gram232_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_8_gram233_run0 :=
  box17503_8_gram233_run0_eq

private def box17503_8_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram233_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram233_left : Option (Grid 11) := box17503_8_gram233_leftRows.map Grid.ofRows
private theorem box17503_8_gram233_left_eq : splitChild? row17503Orientation.signs box17503_8_gram233_run0 0 0 1 10 (59235188271882) false = box17503_8_gram233_left := by decide +kernel

private def box17503_8_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram233_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram233_right : Option (Grid 11) := box17503_8_gram233_rightRows.map Grid.ofRows
private theorem box17503_8_gram233_right_eq : splitChild? row17503Orientation.signs box17503_8_gram233_run0 0 0 1 10 (59235188271882) true = box17503_8_gram233_right := by decide +kernel

private def box17503_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram233_left.bind (run row17503Orientation.signs 6 0x75a1512051a850a8a081a041))).map Grid.toRows)
private def box17503_8_gram234_run0 : Option (Grid 11) := box17503_8_gram234_run0Rows.map Grid.ofRows
private theorem box17503_8_gram234_run0_eq : (box17503_8_gram233_left.bind (run row17503Orientation.signs 6 0x75a1512051a850a8a081a041)) = box17503_8_gram234_run0 := by decide +kernel

private theorem box17503_8_gram234_run : box17503_8_gram233_left.bind (run row17503Orientation.signs 6 0x75a1512051a850a8a081a041) = box17503_8_gram234_run0 :=
  box17503_8_gram234_run0_eq

private def box17503_8_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram234_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram234_left : Option (Grid 11) := box17503_8_gram234_leftRows.map Grid.ofRows
private theorem box17503_8_gram234_left_eq : splitChild? row17503Orientation.signs box17503_8_gram234_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram234_left := by decide +kernel

private def box17503_8_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram234_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram234_right : Option (Grid 11) := box17503_8_gram234_rightRows.map Grid.ofRows
private theorem box17503_8_gram234_right_eq : splitChild? row17503Orientation.signs box17503_8_gram234_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram234_right := by decide +kernel

private def box17503_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram234_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a25151a8518353a8a984918484a1a381a081))).map Grid.toRows)
private def box17503_8_gram235_run0 : Option (Grid 11) := box17503_8_gram235_run0Rows.map Grid.ofRows
private theorem box17503_8_gram235_run0_eq : (box17503_8_gram234_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a25151a8518353a8a984918484a1a381a081)) = box17503_8_gram235_run0 := by decide +kernel

private def box17503_8_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram235_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a251))).map Grid.toRows)
private def box17503_8_gram235_run8 : Option (Grid 11) := box17503_8_gram235_run8Rows.map Grid.ofRows
private theorem box17503_8_gram235_run8_eq : (box17503_8_gram235_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a251)) = box17503_8_gram235_run8 := by decide +kernel

private def box17503_8_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram235_run8.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a19781))).map Grid.toRows)
private def box17503_8_gram235_run16 : Option (Grid 11) := box17503_8_gram235_run16Rows.map Grid.ofRows
private theorem box17503_8_gram235_run16_eq : (box17503_8_gram235_run8.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a19781)) = box17503_8_gram235_run16 := by decide +kernel

private theorem box17503_8_gram235_run : box17503_8_gram234_left.bind (run row17503Orientation.signs 22 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a25151a8518353a8a984918484a1a381a081) = box17503_8_gram235_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a25151a8518353a8a984918484a1a381a081 box17503_8_gram235_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a251 box17503_8_gram235_run8_eq (box17503_8_gram235_run16_eq))

def box17503_8_gram235 : Tree 11 := .close 22 0x21a77296a28597a192a1978182a021a0a28587a182a087a575a1a25151a8518353a8a984918484a1a381a081
private theorem box17503_8_gram235_checked : box17503_8_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram234_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram235_run (by decide +kernel)

private def box17503_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram234_right.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a85187a984918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram236_run0 : Option (Grid 11) := box17503_8_gram236_run0Rows.map Grid.ofRows
private theorem box17503_8_gram236_run0_eq : (box17503_8_gram234_right.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a85187a984918487a384a140a1a381a081)) = box17503_8_gram236_run0 := by decide +kernel

private def box17503_8_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram236_run0.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a8))).map Grid.toRows)
private def box17503_8_gram236_run8 : Option (Grid 11) := box17503_8_gram236_run8Rows.map Grid.ofRows
private theorem box17503_8_gram236_run8_eq : (box17503_8_gram236_run0.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a8)) = box17503_8_gram236_run8 := by decide +kernel

private def box17503_8_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram236_run8.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0))).map Grid.toRows)
private def box17503_8_gram236_run16 : Option (Grid 11) := box17503_8_gram236_run16Rows.map Grid.ofRows
private theorem box17503_8_gram236_run16_eq : (box17503_8_gram236_run8.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0)) = box17503_8_gram236_run16 := by decide +kernel

private def box17503_8_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram236_run16.bind (run row17503Orientation.signs 7 0x542121a0512021a942989276a285))).map Grid.toRows)
private def box17503_8_gram236_run24 : Option (Grid 11) := box17503_8_gram236_run24Rows.map Grid.ofRows
private theorem box17503_8_gram236_run24_eq : (box17503_8_gram236_run16.bind (run row17503Orientation.signs 7 0x542121a0512021a942989276a285)) = box17503_8_gram236_run24 := by decide +kernel

private theorem box17503_8_gram236_run : box17503_8_gram234_right.bind (run row17503Orientation.signs 31 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a85187a984918487a384a140a1a381a081) = box17503_8_gram236_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a85187a984918487a384a140a1a381a081 box17503_8_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a8 box17503_8_gram236_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0 box17503_8_gram236_run16_eq (box17503_8_gram236_run24_eq)))

def box17503_8_gram236 : Tree 11 := .close 31 0x542121a0512021a942989276a285728554a192a19781a25182a042a021a0a087508782a5708387a175a1a25151a85187a984918487a384a140a1a381a081
private theorem box17503_8_gram236_checked : box17503_8_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram234_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram236_run (by decide +kernel)

def box17503_8_gram234 : Tree 11 := .split 6 0x75a1512051a850a8a081a041 8 10 (-134972278045934) box17503_8_gram235 box17503_8_gram236
private theorem box17503_8_gram234_checked : box17503_8_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram233_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram234_run box17503_8_gram234_left_eq box17503_8_gram234_right_eq box17503_8_gram235_checked box17503_8_gram236_checked

private def box17503_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram233_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_8_gram237_run0 : Option (Grid 11) := box17503_8_gram237_run0Rows.map Grid.ofRows
private theorem box17503_8_gram237_run0_eq : (box17503_8_gram233_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_8_gram237_run0 := by decide +kernel

private theorem box17503_8_gram237_run : box17503_8_gram233_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_8_gram237_run0 :=
  box17503_8_gram237_run0_eq

private def box17503_8_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram237_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram237_left : Option (Grid 11) := box17503_8_gram237_leftRows.map Grid.ofRows
private theorem box17503_8_gram237_left_eq : splitChild? row17503Orientation.signs box17503_8_gram237_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram237_left := by decide +kernel

private def box17503_8_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram237_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram237_right : Option (Grid 11) := box17503_8_gram237_rightRows.map Grid.ofRows
private theorem box17503_8_gram237_right_eq : splitChild? row17503Orientation.signs box17503_8_gram237_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram237_right := by decide +kernel

private def box17503_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram237_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081))).map Grid.toRows)
private def box17503_8_gram238_run0 : Option (Grid 11) := box17503_8_gram238_run0Rows.map Grid.ofRows
private theorem box17503_8_gram238_run0_eq : (box17503_8_gram237_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081)) = box17503_8_gram238_run0 := by decide +kernel

private theorem box17503_8_gram238_run : box17503_8_gram237_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081) = box17503_8_gram238_run0 :=
  box17503_8_gram238_run0_eq

private def box17503_8_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram238_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram238_left : Option (Grid 11) := box17503_8_gram238_leftRows.map Grid.ofRows
private theorem box17503_8_gram238_left_eq : splitChild? row17503Orientation.signs box17503_8_gram238_run0 0 0 1 8 (161374410411196) false = box17503_8_gram238_left := by decide +kernel

private def box17503_8_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram238_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram238_right : Option (Grid 11) := box17503_8_gram238_rightRows.map Grid.ofRows
private theorem box17503_8_gram238_right_eq : splitChild? row17503Orientation.signs box17503_8_gram238_run0 0 0 1 8 (161374410411196) true = box17503_8_gram238_right := by decide +kernel

private def box17503_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram238_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram239_run0 : Option (Grid 11) := box17503_8_gram239_run0Rows.map Grid.ofRows
private theorem box17503_8_gram239_run0_eq : (box17503_8_gram238_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031)) = box17503_8_gram239_run0 := by decide +kernel

private def box17503_8_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram239_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251))).map Grid.toRows)
private def box17503_8_gram239_run8 : Option (Grid 11) := box17503_8_gram239_run8Rows.map Grid.ofRows
private theorem box17503_8_gram239_run8_eq : (box17503_8_gram239_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251)) = box17503_8_gram239_run8 := by decide +kernel

private theorem box17503_8_gram239_run : box17503_8_gram238_left.bind (run row17503Orientation.signs 14 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031) = box17503_8_gram239_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031 box17503_8_gram239_run0_eq (box17503_8_gram239_run8_eq)

def box17503_8_gram239 : Tree 11 := .close 14 0x21a77296a28597a192a1a25182a021a051a8a984918484a1a0818031
private theorem box17503_8_gram239_checked : box17503_8_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram238_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram239_run (by decide +kernel)

private def box17503_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram238_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram240_run0 : Option (Grid 11) := box17503_8_gram240_run0Rows.map Grid.ofRows
private theorem box17503_8_gram240_run0_eq : (box17503_8_gram238_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031)) = box17503_8_gram240_run0 := by decide +kernel

private def box17503_8_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram240_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_8_gram240_run8 : Option (Grid 11) := box17503_8_gram240_run8Rows.map Grid.ofRows
private theorem box17503_8_gram240_run8_eq : (box17503_8_gram240_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_8_gram240_run8 := by decide +kernel

private theorem box17503_8_gram240_run : box17503_8_gram238_right.bind (run row17503Orientation.signs 13 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031) = box17503_8_gram240_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031 box17503_8_gram240_run0_eq (box17503_8_gram240_run8_eq)

def box17503_8_gram240 : Tree 11 := .close 13 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031
private theorem box17503_8_gram240_checked : box17503_8_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram238_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram240_run (by decide +kernel)

def box17503_8_gram238 : Tree 11 := .split 4 0x512050a8a285a081 1 8 (161374410411196) box17503_8_gram239 box17503_8_gram240
private theorem box17503_8_gram238_checked : box17503_8_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram237_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram238_run box17503_8_gram238_left_eq box17503_8_gram238_right_eq box17503_8_gram239_checked box17503_8_gram240_checked

private def box17503_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram237_right.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8518353a8a984918484a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram241_run0 : Option (Grid 11) := box17503_8_gram241_run0Rows.map Grid.ofRows
private theorem box17503_8_gram241_run0_eq : (box17503_8_gram237_right.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8518353a8a984918484a140a1a381a081)) = box17503_8_gram241_run0 := by decide +kernel

private def box17503_8_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram241_run0.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8))).map Grid.toRows)
private def box17503_8_gram241_run8 : Option (Grid 11) := box17503_8_gram241_run8Rows.map Grid.ofRows
private theorem box17503_8_gram241_run8_eq : (box17503_8_gram241_run0.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8)) = box17503_8_gram241_run8 := by decide +kernel

private def box17503_8_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram241_run8.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a4))).map Grid.toRows)
private def box17503_8_gram241_run16 : Option (Grid 11) := box17503_8_gram241_run16Rows.map Grid.ofRows
private theorem box17503_8_gram241_run16_eq : (box17503_8_gram241_run8.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a4)) = box17503_8_gram241_run16 := by decide +kernel

private def box17503_8_gram241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram241_run16.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276))).map Grid.toRows)
private def box17503_8_gram241_run24 : Option (Grid 11) := box17503_8_gram241_run24Rows.map Grid.ofRows
private theorem box17503_8_gram241_run24_eq : (box17503_8_gram241_run16.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0324042989276)) = box17503_8_gram241_run24 := by decide +kernel

private theorem box17503_8_gram241_run : box17503_8_gram237_right.bind (run row17503Orientation.signs 32 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8518353a8a984918484a140a1a381a081) = box17503_8_gram241_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8518353a8a984918484a140a1a381a081 box17503_8_gram241_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8 box17503_8_gram241_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a4 box17503_8_gram241_run16_eq (box17503_8_gram241_run24_eq)))

def box17503_8_gram241 : Tree 11 := .close 32 0x9183934242a1938121a0324042989276a28592a17251425182a021a0a28597a474a1745182a082a575a154a1a25151a8518353a8a984918484a140a1a381a081
private theorem box17503_8_gram241_checked : box17503_8_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram237_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram241_run (by decide +kernel)

def box17503_8_gram237 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-134972278045934) box17503_8_gram238 box17503_8_gram241
private theorem box17503_8_gram237_checked : box17503_8_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram233_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram237_run box17503_8_gram237_left_eq box17503_8_gram237_right_eq box17503_8_gram238_checked box17503_8_gram241_checked

def box17503_8_gram233 : Tree 11 := .split 4 0x4031438184a18031 1 10 (59235188271882) box17503_8_gram234 box17503_8_gram237
private theorem box17503_8_gram233_checked : box17503_8_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram232_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram233_run box17503_8_gram233_left_eq box17503_8_gram233_right_eq box17503_8_gram234_checked box17503_8_gram237_checked

private def box17503_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram232_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031))).map Grid.toRows)
private def box17503_8_gram242_run0 : Option (Grid 11) := box17503_8_gram242_run0Rows.map Grid.ofRows
private theorem box17503_8_gram242_run0_eq : (box17503_8_gram232_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031)) = box17503_8_gram242_run0 := by decide +kernel

private theorem box17503_8_gram242_run : box17503_8_gram232_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031) = box17503_8_gram242_run0 :=
  box17503_8_gram242_run0_eq

private def box17503_8_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram242_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram242_left : Option (Grid 11) := box17503_8_gram242_leftRows.map Grid.ofRows
private theorem box17503_8_gram242_left_eq : splitChild? row17503Orientation.signs box17503_8_gram242_run0 0 0 1 10 (59235188271882) false = box17503_8_gram242_left := by decide +kernel

private def box17503_8_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram242_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram242_right : Option (Grid 11) := box17503_8_gram242_rightRows.map Grid.ofRows
private theorem box17503_8_gram242_right_eq : splitChild? row17503Orientation.signs box17503_8_gram242_run0 0 0 1 10 (59235188271882) true = box17503_8_gram242_right := by decide +kernel

private theorem box17503_8_gram243_run : box17503_8_gram242_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram242_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram242_left

private def box17503_8_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram242_left 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram243_left : Option (Grid 11) := box17503_8_gram243_leftRows.map Grid.ofRows
private theorem box17503_8_gram243_left_eq : splitChild? row17503Orientation.signs box17503_8_gram242_left 0 0 8 10 (-134972278045934) false = box17503_8_gram243_left := by decide +kernel

private def box17503_8_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram242_left 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram243_right : Option (Grid 11) := box17503_8_gram243_rightRows.map Grid.ofRows
private theorem box17503_8_gram243_right_eq : splitChild? row17503Orientation.signs box17503_8_gram242_left 0 0 8 10 (-134972278045934) true = box17503_8_gram243_right := by decide +kernel

private def box17503_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram243_left.bind (run row17503Orientation.signs 8 0x512050a8a041403143819041a285918484a1a081))).map Grid.toRows)
private def box17503_8_gram244_run0 : Option (Grid 11) := box17503_8_gram244_run0Rows.map Grid.ofRows
private theorem box17503_8_gram244_run0_eq : (box17503_8_gram243_left.bind (run row17503Orientation.signs 8 0x512050a8a041403143819041a285918484a1a081)) = box17503_8_gram244_run0 := by decide +kernel

private def box17503_8_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram244_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_8_gram244_run8 : Option (Grid 11) := box17503_8_gram244_run8Rows.map Grid.ofRows
private theorem box17503_8_gram244_run8_eq : (box17503_8_gram244_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_8_gram244_run8 := by decide +kernel

private theorem box17503_8_gram244_run : box17503_8_gram243_left.bind (run row17503Orientation.signs 10 0x512050a8a041403143819041a285918484a1a081) = box17503_8_gram244_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a041403143819041a285918484a1a081 box17503_8_gram244_run0_eq (box17503_8_gram244_run8_eq)

private def box17503_8_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram244_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram244_left : Option (Grid 11) := box17503_8_gram244_leftRows.map Grid.ofRows
private theorem box17503_8_gram244_left_eq : splitChild? row17503Orientation.signs box17503_8_gram244_run8 0 0 1 8 (185849149819938) false = box17503_8_gram244_left := by decide +kernel

private def box17503_8_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram244_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram244_right : Option (Grid 11) := box17503_8_gram244_rightRows.map Grid.ofRows
private theorem box17503_8_gram244_right_eq : splitChild? row17503Orientation.signs box17503_8_gram244_run8 0 0 1 8 (185849149819938) true = box17503_8_gram244_right := by decide +kernel

private def box17503_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram244_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8908490a140a1a981a0818031))).map Grid.toRows)
private def box17503_8_gram245_run0 : Option (Grid 11) := box17503_8_gram245_run0Rows.map Grid.ofRows
private theorem box17503_8_gram245_run0_eq : (box17503_8_gram244_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8908490a140a1a981a0818031)) = box17503_8_gram245_run0 := by decide +kernel

private def box17503_8_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram245_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0))).map Grid.toRows)
private def box17503_8_gram245_run8 : Option (Grid 11) := box17503_8_gram245_run8Rows.map Grid.ofRows
private theorem box17503_8_gram245_run8_eq : (box17503_8_gram245_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0)) = box17503_8_gram245_run8 := by decide +kernel

private theorem box17503_8_gram245_run : box17503_8_gram244_left.bind (run row17503Orientation.signs 14 0x21a7729697a192a1a25121a0a98051a8908490a140a1a981a0818031) = box17503_8_gram245_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a7729697a192a1a25121a0a98051a8908490a140a1a981a0818031 box17503_8_gram245_run0_eq (box17503_8_gram245_run8_eq)

def box17503_8_gram245 : Tree 11 := .close 14 0x21a7729697a192a1a25121a0a98051a8908490a140a1a981a0818031
private theorem box17503_8_gram245_checked : box17503_8_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram244_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram245_run (by decide +kernel)

private def box17503_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram244_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431))).map Grid.toRows)
private def box17503_8_gram246_run0 : Option (Grid 11) := box17503_8_gram246_run0Rows.map Grid.ofRows
private theorem box17503_8_gram246_run0_eq : (box17503_8_gram244_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431)) = box17503_8_gram246_run0 := by decide +kernel

private def box17503_8_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram246_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_8_gram246_run8 : Option (Grid 11) := box17503_8_gram246_run8Rows.map Grid.ofRows
private theorem box17503_8_gram246_run8_eq : (box17503_8_gram246_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_8_gram246_run8 := by decide +kernel

private theorem box17503_8_gram246_run : box17503_8_gram244_right.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431) = box17503_8_gram246_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431 box17503_8_gram246_run0_eq (box17503_8_gram246_run8_eq)

def box17503_8_gram246 : Tree 11 := .close 14 0x927697a192a172a1a25121a0512051a850a8a984918484a1a0818431
private theorem box17503_8_gram246_checked : box17503_8_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram244_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram246_run (by decide +kernel)

def box17503_8_gram244 : Tree 11 := .split 10 0x512050a8a041403143819041a285918484a1a081 1 8 (185849149819938) box17503_8_gram245 box17503_8_gram246
private theorem box17503_8_gram244_checked : box17503_8_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram243_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram244_run box17503_8_gram244_left_eq box17503_8_gram244_right_eq box17503_8_gram245_checked box17503_8_gram246_checked

private def box17503_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram243_right.bind (run row17503Orientation.signs 6 0x75a1512050a8a041904151a8))).map Grid.toRows)
private def box17503_8_gram247_run0 : Option (Grid 11) := box17503_8_gram247_run0Rows.map Grid.ofRows
private theorem box17503_8_gram247_run0_eq : (box17503_8_gram243_right.bind (run row17503Orientation.signs 6 0x75a1512050a8a041904151a8)) = box17503_8_gram247_run0 := by decide +kernel

private theorem box17503_8_gram247_run : box17503_8_gram243_right.bind (run row17503Orientation.signs 6 0x75a1512050a8a041904151a8) = box17503_8_gram247_run0 :=
  box17503_8_gram247_run0_eq

private def box17503_8_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram247_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram247_left : Option (Grid 11) := box17503_8_gram247_leftRows.map Grid.ofRows
private theorem box17503_8_gram247_left_eq : splitChild? row17503Orientation.signs box17503_8_gram247_run0 0 0 1 8 (185849149819938) false = box17503_8_gram247_left := by decide +kernel

private def box17503_8_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram247_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram247_right : Option (Grid 11) := box17503_8_gram247_rightRows.map Grid.ofRows
private theorem box17503_8_gram247_right_eq : splitChild? row17503Orientation.signs box17503_8_gram247_run0 0 0 1 8 (185849149819938) true = box17503_8_gram247_right := by decide +kernel

private def box17503_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram247_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251a94151a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram248_run0 : Option (Grid 11) := box17503_8_gram248_run0Rows.map Grid.ofRows
private theorem box17503_8_gram248_run0_eq : (box17503_8_gram247_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251a94151a850a85187918487a384a1a381a0818031)) = box17503_8_gram248_run0 := by decide +kernel

private def box17503_8_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram248_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251a94151a8))).map Grid.toRows)
private def box17503_8_gram248_run8 : Option (Grid 11) := box17503_8_gram248_run8Rows.map Grid.ofRows
private theorem box17503_8_gram248_run8_eq : (box17503_8_gram248_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251a94151a8)) = box17503_8_gram248_run8 := by decide +kernel

private def box17503_8_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram248_run8.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_8_gram248_run16 : Option (Grid 11) := box17503_8_gram248_run16Rows.map Grid.ofRows
private theorem box17503_8_gram248_run16_eq : (box17503_8_gram248_run8.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_8_gram248_run16 := by decide +kernel

private theorem box17503_8_gram248_run : box17503_8_gram247_left.bind (run row17503Orientation.signs 19 0xa52121a05120a21021a9927697a172a1a251a94151a850a85187918487a384a1a381a0818031) = box17503_8_gram248_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a9927697a172a1a251a94151a850a85187918487a384a1a381a0818031 box17503_8_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a9927697a172a1a251a94151a8 box17503_8_gram248_run8_eq (box17503_8_gram248_run16_eq))

def box17503_8_gram248 : Tree 11 := .close 19 0xa52121a05120a21021a9927697a172a1a251a94151a850a85187918487a384a1a381a0818031
private theorem box17503_8_gram248_checked : box17503_8_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram247_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram248_run (by decide +kernel)

private def box17503_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram247_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1512050a8a984918484a140a1a08184318031))).map Grid.toRows)
private def box17503_8_gram249_run0 : Option (Grid 11) := box17503_8_gram249_run0Rows.map Grid.ofRows
private theorem box17503_8_gram249_run0_eq : (box17503_8_gram247_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1512050a8a984918484a140a1a08184318031)) = box17503_8_gram249_run0 := by decide +kernel

private def box17503_8_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram249_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a15120))).map Grid.toRows)
private def box17503_8_gram249_run8 : Option (Grid 11) := box17503_8_gram249_run8Rows.map Grid.ofRows
private theorem box17503_8_gram249_run8_eq : (box17503_8_gram249_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a15120)) = box17503_8_gram249_run8 := by decide +kernel

private def box17503_8_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram249_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_8_gram249_run16 : Option (Grid 11) := box17503_8_gram249_run16Rows.map Grid.ofRows
private theorem box17503_8_gram249_run16_eq : (box17503_8_gram249_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_8_gram249_run16 := by decide +kernel

private theorem box17503_8_gram249_run : box17503_8_gram247_right.bind (run row17503Orientation.signs 20 0xa21021a9927697a172a1a25121a0a98051a8908490a1512050a8a984918484a140a1a08184318031) = box17503_8_gram249_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a9927697a172a1a25121a0a98051a8908490a1512050a8a984918484a140a1a08184318031 box17503_8_gram249_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a25121a0a98051a8908490a15120 box17503_8_gram249_run8_eq (box17503_8_gram249_run16_eq))

def box17503_8_gram249 : Tree 11 := .close 20 0xa21021a9927697a172a1a25121a0a98051a8908490a1512050a8a984918484a140a1a08184318031
private theorem box17503_8_gram249_checked : box17503_8_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram247_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram249_run (by decide +kernel)

def box17503_8_gram247 : Tree 11 := .split 6 0x75a1512050a8a041904151a8 1 8 (185849149819938) box17503_8_gram248 box17503_8_gram249
private theorem box17503_8_gram247_checked : box17503_8_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram243_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram247_run box17503_8_gram247_left_eq box17503_8_gram247_right_eq box17503_8_gram248_checked box17503_8_gram249_checked

def box17503_8_gram243 : Tree 11 := .split 0 0x0 8 10 (-134972278045934) box17503_8_gram244 box17503_8_gram247
private theorem box17503_8_gram243_checked : box17503_8_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram242_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram243_run box17503_8_gram243_left_eq box17503_8_gram243_right_eq box17503_8_gram244_checked box17503_8_gram247_checked

private def box17503_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram242_right.bind (run row17503Orientation.signs 8 0xa341a0414381904191a884a140a1a081a371))).map Grid.toRows)
private def box17503_8_gram250_run0 : Option (Grid 11) := box17503_8_gram250_run0Rows.map Grid.ofRows
private theorem box17503_8_gram250_run0_eq : (box17503_8_gram242_right.bind (run row17503Orientation.signs 8 0xa341a0414381904191a884a140a1a081a371)) = box17503_8_gram250_run0 := by decide +kernel

private def box17503_8_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram250_run0.bind (run row17503Orientation.signs 1 0xa341))).map Grid.toRows)
private def box17503_8_gram250_run8 : Option (Grid 11) := box17503_8_gram250_run8Rows.map Grid.ofRows
private theorem box17503_8_gram250_run8_eq : (box17503_8_gram250_run0.bind (run row17503Orientation.signs 1 0xa341)) = box17503_8_gram250_run8 := by decide +kernel

private theorem box17503_8_gram250_run : box17503_8_gram242_right.bind (run row17503Orientation.signs 9 0xa341a0414381904191a884a140a1a081a371) = box17503_8_gram250_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa341a0414381904191a884a140a1a081a371 box17503_8_gram250_run0_eq (box17503_8_gram250_run8_eq)

private def box17503_8_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram250_run8 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram250_left : Option (Grid 11) := box17503_8_gram250_leftRows.map Grid.ofRows
private theorem box17503_8_gram250_left_eq : splitChild? row17503Orientation.signs box17503_8_gram250_run8 0 0 8 10 (-134972278045934) false = box17503_8_gram250_left := by decide +kernel

private def box17503_8_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram250_run8 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram250_right : Option (Grid 11) := box17503_8_gram250_rightRows.map Grid.ofRows
private theorem box17503_8_gram250_right_eq : splitChild? row17503Orientation.signs box17503_8_gram250_run8 0 0 8 10 (-134972278045934) true = box17503_8_gram250_right := by decide +kernel

private def box17503_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram250_left.bind (run row17503Orientation.signs 8 0x54a1512050a8a0414031904153a891a851a8a28584a140a1a081))).map Grid.toRows)
private def box17503_8_gram251_run0 : Option (Grid 11) := box17503_8_gram251_run0Rows.map Grid.ofRows
private theorem box17503_8_gram251_run0_eq : (box17503_8_gram250_left.bind (run row17503Orientation.signs 8 0x54a1512050a8a0414031904153a891a851a8a28584a140a1a081)) = box17503_8_gram251_run0 := by decide +kernel

private def box17503_8_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram251_run0.bind (run row17503Orientation.signs 5 0x54a1512050a8a0414031))).map Grid.toRows)
private def box17503_8_gram251_run8 : Option (Grid 11) := box17503_8_gram251_run8Rows.map Grid.ofRows
private theorem box17503_8_gram251_run8_eq : (box17503_8_gram251_run0.bind (run row17503Orientation.signs 5 0x54a1512050a8a0414031)) = box17503_8_gram251_run8 := by decide +kernel

private theorem box17503_8_gram251_run : box17503_8_gram250_left.bind (run row17503Orientation.signs 13 0x54a1512050a8a0414031904153a891a851a8a28584a140a1a081) = box17503_8_gram251_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x54a1512050a8a0414031904153a891a851a8a28584a140a1a081 box17503_8_gram251_run0_eq (box17503_8_gram251_run8_eq)

private def box17503_8_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram251_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram251_left : Option (Grid 11) := box17503_8_gram251_leftRows.map Grid.ofRows
private theorem box17503_8_gram251_left_eq : splitChild? row17503Orientation.signs box17503_8_gram251_run8 0 0 1 8 (185849149819938) false = box17503_8_gram251_left := by decide +kernel

private def box17503_8_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram251_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram251_right : Option (Grid 11) := box17503_8_gram251_rightRows.map Grid.ofRows
private theorem box17503_8_gram251_right_eq : splitChild? row17503Orientation.signs box17503_8_gram251_run8 0 0 1 8 (185849149819938) true = box17503_8_gram251_right := by decide +kernel

private def box17503_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram251_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a851989084954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram252_run0 : Option (Grid 11) := box17503_8_gram252_run0Rows.map Grid.ofRows
private theorem box17503_8_gram252_run0_eq : (box17503_8_gram251_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a851989084954384a193814381a0818031)) = box17503_8_gram252_run0 := by decide +kernel

private def box17503_8_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram252_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_8_gram252_run8 : Option (Grid 11) := box17503_8_gram252_run8Rows.map Grid.ofRows
private theorem box17503_8_gram252_run8_eq : (box17503_8_gram252_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8)) = box17503_8_gram252_run8 := by decide +kernel

private def box17503_8_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram252_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_8_gram252_run16 : Option (Grid 11) := box17503_8_gram252_run16Rows.map Grid.ofRows
private theorem box17503_8_gram252_run16_eq : (box17503_8_gram252_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_8_gram252_run16 := by decide +kernel

private theorem box17503_8_gram252_run : box17503_8_gram251_left.bind (run row17503Orientation.signs 17 0xa21021a9927697a172a1a25121a0a98051a851989084954384a193814381a0818031) = box17503_8_gram252_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a172a1a25121a0a98051a851989084954384a193814381a0818031 box17503_8_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a172a1a25121a0a98051a8 box17503_8_gram252_run8_eq (box17503_8_gram252_run16_eq))

def box17503_8_gram252 : Tree 11 := .close 17 0xa21021a9927697a172a1a25121a0a98051a851989084954384a193814381a0818031
private theorem box17503_8_gram252_checked : box17503_8_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram251_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram252_run (by decide +kernel)

private def box17503_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram251_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a850a89184a08184318031))).map Grid.toRows)
private def box17503_8_gram253_run0 : Option (Grid 11) := box17503_8_gram253_run0Rows.map Grid.ofRows
private theorem box17503_8_gram253_run0_eq : (box17503_8_gram251_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a850a89184a08184318031)) = box17503_8_gram253_run0 := by decide +kernel

private def box17503_8_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram253_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a941))).map Grid.toRows)
private def box17503_8_gram253_run8 : Option (Grid 11) := box17503_8_gram253_run8Rows.map Grid.ofRows
private theorem box17503_8_gram253_run8_eq : (box17503_8_gram253_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a941)) = box17503_8_gram253_run8 := by decide +kernel

private theorem box17503_8_gram253_run : box17503_8_gram251_right.bind (run row17503Orientation.signs 14 0x927697a192a172a1a251a94121a0512091a850a89184a08184318031) = box17503_8_gram253_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a251a94121a0512091a850a89184a08184318031 box17503_8_gram253_run0_eq (box17503_8_gram253_run8_eq)

def box17503_8_gram253 : Tree 11 := .close 14 0x927697a192a172a1a251a94121a0512091a850a89184a08184318031
private theorem box17503_8_gram253_checked : box17503_8_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram251_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram253_run (by decide +kernel)

def box17503_8_gram251 : Tree 11 := .split 13 0x54a1512050a8a0414031904153a891a851a8a28584a140a1a081 1 8 (185849149819938) box17503_8_gram252 box17503_8_gram253
private theorem box17503_8_gram251_checked : box17503_8_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram250_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram251_run box17503_8_gram251_left_eq box17503_8_gram251_right_eq box17503_8_gram252_checked box17503_8_gram253_checked

private def box17503_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram250_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_8_gram254_run0 : Option (Grid 11) := box17503_8_gram254_run0Rows.map Grid.ofRows
private theorem box17503_8_gram254_run0_eq : (box17503_8_gram250_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_8_gram254_run0 := by decide +kernel

private theorem box17503_8_gram254_run : box17503_8_gram250_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_8_gram254_run0 :=
  box17503_8_gram254_run0_eq

private def box17503_8_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram254_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram254_left : Option (Grid 11) := box17503_8_gram254_leftRows.map Grid.ofRows
private theorem box17503_8_gram254_left_eq : splitChild? row17503Orientation.signs box17503_8_gram254_run0 0 0 1 8 (185849149819938) false = box17503_8_gram254_left := by decide +kernel

private def box17503_8_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram254_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram254_right : Option (Grid 11) := box17503_8_gram254_rightRows.map Grid.ofRows
private theorem box17503_8_gram254_right_eq : splitChild? row17503Orientation.signs box17503_8_gram254_run0 0 0 1 8 (185849149819938) true = box17503_8_gram254_right := by decide +kernel

private def box17503_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram254_left.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a387a184a190a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram255_run0 : Option (Grid 11) := box17503_8_gram255_run0Rows.map Grid.ofRows
private theorem box17503_8_gram255_run0_eq : (box17503_8_gram254_left.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a387a184a190a140a1a3814381a0818031)) = box17503_8_gram255_run0 := by decide +kernel

private def box17503_8_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram255_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a3))).map Grid.toRows)
private def box17503_8_gram255_run8 : Option (Grid 11) := box17503_8_gram255_run8Rows.map Grid.ofRows
private theorem box17503_8_gram255_run8_eq : (box17503_8_gram255_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a3)) = box17503_8_gram255_run8 := by decide +kernel

private def box17503_8_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram255_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a1))).map Grid.toRows)
private def box17503_8_gram255_run16 : Option (Grid 11) := box17503_8_gram255_run16Rows.map Grid.ofRows
private theorem box17503_8_gram255_run16_eq : (box17503_8_gram255_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a1)) = box17503_8_gram255_run16 := by decide +kernel

private def box17503_8_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram255_run16.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a1))).map Grid.toRows)
private def box17503_8_gram255_run24 : Option (Grid 11) := box17503_8_gram255_run24Rows.map Grid.ofRows
private theorem box17503_8_gram255_run24_eq : (box17503_8_gram255_run16.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120321021a94296927697a154a192a1)) = box17503_8_gram255_run24 := by decide +kernel

private def box17503_8_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram255_run24.bind (run row17503Orientation.signs 5 0x934242a1a251425121a0))).map Grid.toRows)
private def box17503_8_gram255_run32 : Option (Grid 11) := box17503_8_gram255_run32Rows.map Grid.ofRows
private theorem box17503_8_gram255_run32_eq : (box17503_8_gram255_run24.bind (run row17503Orientation.signs 5 0x934242a1a251425121a0)) = box17503_8_gram255_run32 := by decide +kernel

private theorem box17503_8_gram255_run : box17503_8_gram254_left.bind (run row17503Orientation.signs 37 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a387a184a190a140a1a3814381a0818031) = box17503_8_gram255_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a387a184a190a140a1a3814381a0818031 box17503_8_gram255_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a3 box17503_8_gram255_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a1 box17503_8_gram255_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a1a251425121a05120321021a94296927697a154a192a1 box17503_8_gram255_run24_eq (box17503_8_gram255_run32_eq))))

def box17503_8_gram255 : Tree 11 := .close 37 0x934242a1a251425121a05120321021a94296927697a154a192a172a1a251a98051a864a79384908474a174814381403121a0512050a8918487a387a184a190a140a1a3814381a0818031
private theorem box17503_8_gram255_checked : box17503_8_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram254_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram255_run (by decide +kernel)

private def box17503_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram254_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a891a851a850a893844381a08184318031))).map Grid.toRows)
private def box17503_8_gram256_run0 : Option (Grid 11) := box17503_8_gram256_run0Rows.map Grid.ofRows
private theorem box17503_8_gram256_run0_eq : (box17503_8_gram254_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a891a851a850a893844381a08184318031)) = box17503_8_gram256_run0 := by decide +kernel

private def box17503_8_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram256_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a8))).map Grid.toRows)
private def box17503_8_gram256_run8 : Option (Grid 11) := box17503_8_gram256_run8Rows.map Grid.ofRows
private theorem box17503_8_gram256_run8_eq : (box17503_8_gram256_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a8)) = box17503_8_gram256_run8 := by decide +kernel

private def box17503_8_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram256_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8))).map Grid.toRows)
private def box17503_8_gram256_run16 : Option (Grid 11) := box17503_8_gram256_run16Rows.map Grid.ofRows
private theorem box17503_8_gram256_run16_eq : (box17503_8_gram256_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8)) = box17503_8_gram256_run16 := by decide +kernel

private theorem box17503_8_gram256_run : box17503_8_gram254_right.bind (run row17503Orientation.signs 24 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a891a851a850a893844381a08184318031) = box17503_8_gram256_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a891a851a850a893844381a08184318031 box17503_8_gram256_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a8 box17503_8_gram256_run8_eq (box17503_8_gram256_run16_eq))

def box17503_8_gram256 : Tree 11 := .close 24 0xa21021a9927697a172a1a25121a051a85198954354a1a941a0414031512053a891a851a850a893844381a08184318031
private theorem box17503_8_gram256_checked : box17503_8_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram254_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram256_run (by decide +kernel)

def box17503_8_gram254 : Tree 11 := .split 1 0xa941 1 8 (185849149819938) box17503_8_gram255 box17503_8_gram256
private theorem box17503_8_gram254_checked : box17503_8_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram250_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram254_run box17503_8_gram254_left_eq box17503_8_gram254_right_eq box17503_8_gram255_checked box17503_8_gram256_checked

def box17503_8_gram250 : Tree 11 := .split 9 0xa341a0414381904191a884a140a1a081a371 8 10 (-134972278045934) box17503_8_gram251 box17503_8_gram254
private theorem box17503_8_gram250_checked : box17503_8_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram242_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram250_run box17503_8_gram250_left_eq box17503_8_gram250_right_eq box17503_8_gram251_checked box17503_8_gram254_checked

def box17503_8_gram242 : Tree 11 := .split 5 0x40314381a08184318031 1 10 (59235188271882) box17503_8_gram243 box17503_8_gram250
private theorem box17503_8_gram242_checked : box17503_8_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram232_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram242_run box17503_8_gram242_left_eq box17503_8_gram242_right_eq box17503_8_gram243_checked box17503_8_gram250_checked

def box17503_8_gram232 : Tree 11 := .split 2 0x75a8a285 1 8 (173611780115567) box17503_8_gram233 box17503_8_gram242
private theorem box17503_8_gram232_checked : box17503_8_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram231_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram232_run box17503_8_gram232_left_eq box17503_8_gram232_right_eq box17503_8_gram233_checked box17503_8_gram242_checked

private theorem box17503_8_gram257_run : box17503_8_gram231_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram231_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram231_right

private def box17503_8_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram231_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram257_left : Option (Grid 11) := box17503_8_gram257_leftRows.map Grid.ofRows
private theorem box17503_8_gram257_left_eq : splitChild? row17503Orientation.signs box17503_8_gram231_right 0 0 1 8 (173611780115567) false = box17503_8_gram257_left := by decide +kernel

private def box17503_8_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram231_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram257_right : Option (Grid 11) := box17503_8_gram257_rightRows.map Grid.ofRows
private theorem box17503_8_gram257_right_eq : splitChild? row17503Orientation.signs box17503_8_gram231_right 0 0 1 8 (173611780115567) true = box17503_8_gram257_right := by decide +kernel

private def box17503_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram257_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a85183a081408153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_8_gram258_run0 : Option (Grid 11) := box17503_8_gram258_run0Rows.map Grid.ofRows
private theorem box17503_8_gram258_run0_eq : (box17503_8_gram257_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a85183a081408153a8a08384a1a3818031)) = box17503_8_gram258_run0 := by decide +kernel

private def box17503_8_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram258_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a8))).map Grid.toRows)
private def box17503_8_gram258_run8 : Option (Grid 11) := box17503_8_gram258_run8Rows.map Grid.ofRows
private theorem box17503_8_gram258_run8_eq : (box17503_8_gram258_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a8)) = box17503_8_gram258_run8 := by decide +kernel

private def box17503_8_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram258_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a980))).map Grid.toRows)
private def box17503_8_gram258_run16 : Option (Grid 11) := box17503_8_gram258_run16Rows.map Grid.ofRows
private theorem box17503_8_gram258_run16_eq : (box17503_8_gram258_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a980)) = box17503_8_gram258_run16 := by decide +kernel

private def box17503_8_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram258_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276))).map Grid.toRows)
private def box17503_8_gram258_run24 : Option (Grid 11) := box17503_8_gram258_run24Rows.map Grid.ofRows
private theorem box17503_8_gram258_run24_eq : (box17503_8_gram258_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a94121a091a29276)) = box17503_8_gram258_run24 := by decide +kernel

private def box17503_8_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram258_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_8_gram258_run32 : Option (Grid 11) := box17503_8_gram258_run32Rows.map Grid.ofRows
private theorem box17503_8_gram258_run32_eq : (box17503_8_gram258_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_8_gram258_run32 := by decide +kernel

private theorem box17503_8_gram258_run : box17503_8_gram257_left.bind (run row17503Orientation.signs 33 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a85183a081408153a8a08384a1a3818031) = box17503_8_gram258_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a85183a081408153a8a08384a1a3818031 box17503_8_gram258_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a8 box17503_8_gram258_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a980 box17503_8_gram258_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976292a172a19781a94121a091a29276 box17503_8_gram258_run24_eq (box17503_8_gram258_run32_eq))))

def box17503_8_gram258 : Tree 11 := .close 33 0x9276976292a172a19781a94121a091a29276a285725182a021a0a28582a0a251a9805187a087708387a187a575a1904151a85183a081408153a8a08384a1a3818031
private theorem box17503_8_gram258_checked : box17503_8_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram257_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram258_run (by decide +kernel)

private def box17503_8_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram257_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_8_gram259_run0 : Option (Grid 11) := box17503_8_gram259_run0Rows.map Grid.ofRows
private theorem box17503_8_gram259_run0_eq : (box17503_8_gram257_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_8_gram259_run0 := by decide +kernel

private theorem box17503_8_gram259_run : box17503_8_gram257_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_8_gram259_run0 :=
  box17503_8_gram259_run0_eq

private def box17503_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram259_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram259_left : Option (Grid 11) := box17503_8_gram259_leftRows.map Grid.ofRows
private theorem box17503_8_gram259_left_eq : splitChild? row17503Orientation.signs box17503_8_gram259_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram259_left := by decide +kernel

private def box17503_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram259_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram259_right : Option (Grid 11) := box17503_8_gram259_rightRows.map Grid.ofRows
private theorem box17503_8_gram259_right_eq : splitChild? row17503Orientation.signs box17503_8_gram259_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram259_right := by decide +kernel

private def box17503_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram259_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_8_gram260_run0 : Option (Grid 11) := box17503_8_gram260_run0Rows.map Grid.ofRows
private theorem box17503_8_gram260_run0_eq : (box17503_8_gram259_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_8_gram260_run0 := by decide +kernel

private theorem box17503_8_gram260_run : box17503_8_gram259_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_8_gram260_run0 :=
  box17503_8_gram260_run0_eq

private def box17503_8_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram260_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram260_left : Option (Grid 11) := box17503_8_gram260_leftRows.map Grid.ofRows
private theorem box17503_8_gram260_left_eq : splitChild? row17503Orientation.signs box17503_8_gram260_run0 0 0 1 10 (59235188271882) false = box17503_8_gram260_left := by decide +kernel

private def box17503_8_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram260_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram260_right : Option (Grid 11) := box17503_8_gram260_rightRows.map Grid.ofRows
private theorem box17503_8_gram260_right_eq : splitChild? row17503Orientation.signs box17503_8_gram260_run0 0 0 1 10 (59235188271882) true = box17503_8_gram260_right := by decide +kernel

private def box17503_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram260_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381a041))).map Grid.toRows)
private def box17503_8_gram261_run0 : Option (Grid 11) := box17503_8_gram261_run0Rows.map Grid.ofRows
private theorem box17503_8_gram261_run0_eq : (box17503_8_gram260_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381a041)) = box17503_8_gram261_run0 := by decide +kernel

private def box17503_8_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram261_run0.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_8_gram261_run8 : Option (Grid 11) := box17503_8_gram261_run8Rows.map Grid.ofRows
private theorem box17503_8_gram261_run8_eq : (box17503_8_gram261_run0.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_8_gram261_run8 := by decide +kernel

private theorem box17503_8_gram261_run : box17503_8_gram260_left.bind (run row17503Orientation.signs 9 0x87a187a575a1a25151a8518353a8a381a041) = box17503_8_gram261_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a187a575a1a25151a8518353a8a381a041 box17503_8_gram261_run0_eq (box17503_8_gram261_run8_eq)

private def box17503_8_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram261_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram261_left : Option (Grid 11) := box17503_8_gram261_leftRows.map Grid.ofRows
private theorem box17503_8_gram261_left_eq : splitChild? row17503Orientation.signs box17503_8_gram261_run8 0 0 1 8 (185849149819938) false = box17503_8_gram261_left := by decide +kernel

private def box17503_8_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram261_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram261_right : Option (Grid 11) := box17503_8_gram261_rightRows.map Grid.ofRows
private theorem box17503_8_gram261_right_eq : splitChild? row17503Orientation.signs box17503_8_gram261_run8 0 0 1 8 (185849149819938) true = box17503_8_gram261_right := by decide +kernel

private def box17503_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram261_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781a251725121a051a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_8_gram262_run0 : Option (Grid 11) := box17503_8_gram262_run0Rows.map Grid.ofRows
private theorem box17503_8_gram262_run0_eq : (box17503_8_gram261_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781a251725121a051a8918487a184a1a0818031)) = box17503_8_gram262_run0 := by decide +kernel

private def box17503_8_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram262_run0.bind (run row17503Orientation.signs 5 0x927692a1a9819781a251))).map Grid.toRows)
private def box17503_8_gram262_run8 : Option (Grid 11) := box17503_8_gram262_run8Rows.map Grid.ofRows
private theorem box17503_8_gram262_run8_eq : (box17503_8_gram262_run0.bind (run row17503Orientation.signs 5 0x927692a1a9819781a251)) = box17503_8_gram262_run8 := by decide +kernel

private theorem box17503_8_gram262_run : box17503_8_gram261_left.bind (run row17503Orientation.signs 13 0x927692a1a9819781a251725121a051a8918487a184a1a0818031) = box17503_8_gram262_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a1a9819781a251725121a051a8918487a184a1a0818031 box17503_8_gram262_run0_eq (box17503_8_gram262_run8_eq)

def box17503_8_gram262 : Tree 11 := .close 13 0x927692a1a9819781a251725121a051a8918487a184a1a0818031
private theorem box17503_8_gram262_checked : box17503_8_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram261_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram262_run (by decide +kernel)

private def box17503_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram261_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a051a85187918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram263_run0 : Option (Grid 11) := box17503_8_gram263_run0Rows.map Grid.ofRows
private theorem box17503_8_gram263_run0_eq : (box17503_8_gram261_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a051a85187918484a1a0818031)) = box17503_8_gram263_run0 := by decide +kernel

private def box17503_8_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram263_run0.bind (run row17503Orientation.signs 6 0x9276976297a192a1a2517251))).map Grid.toRows)
private def box17503_8_gram263_run8 : Option (Grid 11) := box17503_8_gram263_run8Rows.map Grid.ofRows
private theorem box17503_8_gram263_run8_eq : (box17503_8_gram263_run0.bind (run row17503Orientation.signs 6 0x9276976297a192a1a2517251)) = box17503_8_gram263_run8 := by decide +kernel

private theorem box17503_8_gram263_run : box17503_8_gram261_right.bind (run row17503Orientation.signs 14 0x9276976297a192a1a2517251a94121a051a85187918484a1a0818031) = box17503_8_gram263_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9276976297a192a1a2517251a94121a051a85187918484a1a0818031 box17503_8_gram263_run0_eq (box17503_8_gram263_run8_eq)

def box17503_8_gram263 : Tree 11 := .close 14 0x9276976297a192a1a2517251a94121a051a85187918484a1a0818031
private theorem box17503_8_gram263_checked : box17503_8_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram261_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram263_run (by decide +kernel)

def box17503_8_gram261 : Tree 11 := .split 9 0x87a187a575a1a25151a8518353a8a381a041 1 8 (185849149819938) box17503_8_gram262 box17503_8_gram263
private theorem box17503_8_gram261_checked : box17503_8_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram260_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram261_run box17503_8_gram261_left_eq box17503_8_gram261_right_eq box17503_8_gram262_checked box17503_8_gram263_checked

private def box17503_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram260_right.bind (run row17503Orientation.signs 4 0xa04153a8a381a371))).map Grid.toRows)
private def box17503_8_gram264_run0 : Option (Grid 11) := box17503_8_gram264_run0Rows.map Grid.ofRows
private theorem box17503_8_gram264_run0_eq : (box17503_8_gram260_right.bind (run row17503Orientation.signs 4 0xa04153a8a381a371)) = box17503_8_gram264_run0 := by decide +kernel

private theorem box17503_8_gram264_run : box17503_8_gram260_right.bind (run row17503Orientation.signs 4 0xa04153a8a381a371) = box17503_8_gram264_run0 :=
  box17503_8_gram264_run0_eq

private def box17503_8_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram264_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram264_left : Option (Grid 11) := box17503_8_gram264_leftRows.map Grid.ofRows
private theorem box17503_8_gram264_left_eq : splitChild? row17503Orientation.signs box17503_8_gram264_run0 0 0 1 8 (185849149819938) false = box17503_8_gram264_left := by decide +kernel

private def box17503_8_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram264_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram264_right : Option (Grid 11) := box17503_8_gram264_rightRows.map Grid.ofRows
private theorem box17503_8_gram264_right_eq : splitChild? row17503Orientation.signs box17503_8_gram264_run0 0 0 1 8 (185849149819938) true = box17503_8_gram264_right := by decide +kernel

private def box17503_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram264_left.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941215051a850a89184518384a1a0818031))).map Grid.toRows)
private def box17503_8_gram265_run0 : Option (Grid 11) := box17503_8_gram265_run0Rows.map Grid.ofRows
private theorem box17503_8_gram265_run0_eq : (box17503_8_gram264_left.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941215051a850a89184518384a1a0818031)) = box17503_8_gram265_run0 := by decide +kernel

private def box17503_8_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram265_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941))).map Grid.toRows)
private def box17503_8_gram265_run8 : Option (Grid 11) := box17503_8_gram265_run8Rows.map Grid.ofRows
private theorem box17503_8_gram265_run8_eq : (box17503_8_gram265_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941)) = box17503_8_gram265_run8 := by decide +kernel

private def box17503_8_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram265_run8.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a05120321021a942989276))).map Grid.toRows)
private def box17503_8_gram265_run16 : Option (Grid 11) := box17503_8_gram265_run16Rows.map Grid.ofRows
private theorem box17503_8_gram265_run16_eq : (box17503_8_gram265_run8.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a05120321021a942989276)) = box17503_8_gram265_run16 := by decide +kernel

private def box17503_8_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram265_run16.bind (run row17503Orientation.signs 2 0x934242a1))).map Grid.toRows)
private def box17503_8_gram265_run24 : Option (Grid 11) := box17503_8_gram265_run24Rows.map Grid.ofRows
private theorem box17503_8_gram265_run24_eq : (box17503_8_gram265_run16.bind (run row17503Orientation.signs 2 0x934242a1)) = box17503_8_gram265_run24 := by decide +kernel

private theorem box17503_8_gram265_run : box17503_8_gram264_left.bind (run row17503Orientation.signs 26 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941215051a850a89184518384a1a0818031) = box17503_8_gram265_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941215051a850a89184518384a1a0818031 box17503_8_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941 box17503_8_gram265_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x934242a1a25142a021a05120321021a942989276 box17503_8_gram265_run16_eq (box17503_8_gram265_run24_eq)))

def box17503_8_gram265 : Tree 11 := .close 26 0x934242a1a25142a021a05120321021a94298927682a5938497a192a172a14381a251a941215051a850a89184518384a1a0818031
private theorem box17503_8_gram265_checked : box17503_8_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram264_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram265_run (by decide +kernel)

private def box17503_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram264_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a075a1a25151a8a9412150512091a851a850a8a0818031))).map Grid.toRows)
private def box17503_8_gram266_run0 : Option (Grid 11) := box17503_8_gram266_run0Rows.map Grid.ofRows
private theorem box17503_8_gram266_run0_eq : (box17503_8_gram264_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a075a1a25151a8a9412150512091a851a850a8a0818031)) = box17503_8_gram266_run0 := by decide +kernel

private def box17503_8_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram266_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a075a1a25151a8))).map Grid.toRows)
private def box17503_8_gram266_run8 : Option (Grid 11) := box17503_8_gram266_run8Rows.map Grid.ofRows
private theorem box17503_8_gram266_run8_eq : (box17503_8_gram266_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a075a1a25151a8)) = box17503_8_gram266_run8 := by decide +kernel

private def box17503_8_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram266_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_8_gram266_run16 : Option (Grid 11) := box17503_8_gram266_run16Rows.map Grid.ofRows
private theorem box17503_8_gram266_run16_eq : (box17503_8_gram266_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_8_gram266_run16 := by decide +kernel

private theorem box17503_8_gram266_run : box17503_8_gram264_right.bind (run row17503Orientation.signs 20 0x21a921a77296927697a192a1a251725121a075a1a25151a8a9412150512091a851a850a8a0818031) = box17503_8_gram266_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a921a77296927697a192a1a251725121a075a1a25151a8a9412150512091a851a850a8a0818031 box17503_8_gram266_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a77296927697a192a1a251725121a075a1a25151a8 box17503_8_gram266_run8_eq (box17503_8_gram266_run16_eq))

def box17503_8_gram266 : Tree 11 := .close 20 0x21a921a77296927697a192a1a251725121a075a1a25151a8a9412150512091a851a850a8a0818031
private theorem box17503_8_gram266_checked : box17503_8_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram264_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram266_run (by decide +kernel)

def box17503_8_gram264 : Tree 11 := .split 4 0xa04153a8a381a371 1 8 (185849149819938) box17503_8_gram265 box17503_8_gram266
private theorem box17503_8_gram264_checked : box17503_8_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram260_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram264_run box17503_8_gram264_left_eq box17503_8_gram264_right_eq box17503_8_gram265_checked box17503_8_gram266_checked

def box17503_8_gram260 : Tree 11 := .split 2 0x40314381 1 10 (59235188271882) box17503_8_gram261 box17503_8_gram264
private theorem box17503_8_gram260_checked : box17503_8_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram259_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram260_run box17503_8_gram260_left_eq box17503_8_gram260_right_eq box17503_8_gram261_checked box17503_8_gram264_checked

private def box17503_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram259_right.bind (run row17503Orientation.signs 6 0x40315183438153a884a1a381))).map Grid.toRows)
private def box17503_8_gram267_run0 : Option (Grid 11) := box17503_8_gram267_run0Rows.map Grid.ofRows
private theorem box17503_8_gram267_run0_eq : (box17503_8_gram259_right.bind (run row17503Orientation.signs 6 0x40315183438153a884a1a381)) = box17503_8_gram267_run0 := by decide +kernel

private theorem box17503_8_gram267_run : box17503_8_gram259_right.bind (run row17503Orientation.signs 6 0x40315183438153a884a1a381) = box17503_8_gram267_run0 :=
  box17503_8_gram267_run0_eq

private def box17503_8_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram267_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram267_left : Option (Grid 11) := box17503_8_gram267_leftRows.map Grid.ofRows
private theorem box17503_8_gram267_left_eq : splitChild? row17503Orientation.signs box17503_8_gram267_run0 0 0 1 10 (59235188271882) false = box17503_8_gram267_left := by decide +kernel

private def box17503_8_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram267_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram267_right : Option (Grid 11) := box17503_8_gram267_rightRows.map Grid.ofRows
private theorem box17503_8_gram267_right_eq : splitChild? row17503Orientation.signs box17503_8_gram267_run0 0 0 1 10 (59235188271882) true = box17503_8_gram267_right := by decide +kernel

private def box17503_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram267_left.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1a25151a8a98487a384a1a381a081a041))).map Grid.toRows)
private def box17503_8_gram268_run0 : Option (Grid 11) := box17503_8_gram268_run0Rows.map Grid.ofRows
private theorem box17503_8_gram268_run0_eq : (box17503_8_gram267_left.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1a25151a8a98487a384a1a381a081a041)) = box17503_8_gram268_run0 := by decide +kernel

private def box17503_8_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram268_run0.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1))).map Grid.toRows)
private def box17503_8_gram268_run8 : Option (Grid 11) := box17503_8_gram268_run8Rows.map Grid.ofRows
private theorem box17503_8_gram268_run8_eq : (box17503_8_gram268_run0.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1)) = box17503_8_gram268_run8 := by decide +kernel

private def box17503_8_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram268_run8.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251))).map Grid.toRows)
private def box17503_8_gram268_run16 : Option (Grid 11) := box17503_8_gram268_run16Rows.map Grid.ofRows
private theorem box17503_8_gram268_run16_eq : (box17503_8_gram268_run8.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251)) = box17503_8_gram268_run16 := by decide +kernel

private def box17503_8_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram268_run16.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251))).map Grid.toRows)
private def box17503_8_gram268_run24 : Option (Grid 11) := box17503_8_gram268_run24Rows.map Grid.ofRows
private theorem box17503_8_gram268_run24_eq : (box17503_8_gram268_run16.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251)) = box17503_8_gram268_run24 := by decide +kernel

private def box17503_8_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram268_run24.bind (run row17503Orientation.signs 5 0xa194a97491a2976297a1))).map Grid.toRows)
private def box17503_8_gram268_run32 : Option (Grid 11) := box17503_8_gram268_run32Rows.map Grid.ofRows
private theorem box17503_8_gram268_run32_eq : (box17503_8_gram268_run24.bind (run row17503Orientation.signs 5 0xa194a97491a2976297a1)) = box17503_8_gram268_run32 := by decide +kernel

private theorem box17503_8_gram268_run : box17503_8_gram267_left.bind (run row17503Orientation.signs 37 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1a25151a8a98487a384a1a381a081a041) = box17503_8_gram268_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1a25151a8a98487a384a1a381a081a041 box17503_8_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1 box17503_8_gram268_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251 box17503_8_gram268_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251 box17503_8_gram268_run24_eq (box17503_8_gram268_run32_eq))))

def box17503_8_gram268 : Tree 11 := .close 37 0xa194a97491a2976297a192a1a941a92121a09276a28591a2a251725182a021a0927697a474a17451a251725121a05187a087708387a175a154a1a25151a8a98487a384a1a381a081a041
private theorem box17503_8_gram268_checked : box17503_8_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram267_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram268_run (by decide +kernel)

private def box17503_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram267_right.bind (run row17503Orientation.signs 8 0x97a474a1745175a154a1a251a04151a8518353a8a381a371))).map Grid.toRows)
private def box17503_8_gram269_run0 : Option (Grid 11) := box17503_8_gram269_run0Rows.map Grid.ofRows
private theorem box17503_8_gram269_run0_eq : (box17503_8_gram267_right.bind (run row17503Orientation.signs 8 0x97a474a1745175a154a1a251a04151a8518353a8a381a371)) = box17503_8_gram269_run0 := by decide +kernel

private def box17503_8_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram269_run0.bind (run row17503Orientation.signs 4 0x97a474a1745175a1))).map Grid.toRows)
private def box17503_8_gram269_run8 : Option (Grid 11) := box17503_8_gram269_run8Rows.map Grid.ofRows
private theorem box17503_8_gram269_run8_eq : (box17503_8_gram269_run0.bind (run row17503Orientation.signs 4 0x97a474a1745175a1)) = box17503_8_gram269_run8 := by decide +kernel

private theorem box17503_8_gram269_run : box17503_8_gram267_right.bind (run row17503Orientation.signs 12 0x97a474a1745175a154a1a251a04151a8518353a8a381a371) = box17503_8_gram269_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x97a474a1745175a154a1a251a04151a8518353a8a381a371 box17503_8_gram269_run0_eq (box17503_8_gram269_run8_eq)

private def box17503_8_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram269_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram269_left : Option (Grid 11) := box17503_8_gram269_leftRows.map Grid.ofRows
private theorem box17503_8_gram269_left_eq : splitChild? row17503Orientation.signs box17503_8_gram269_run8 0 0 1 8 (185849149819938) false = box17503_8_gram269_left := by decide +kernel

private def box17503_8_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram269_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram269_right : Option (Grid 11) := box17503_8_gram269_rightRows.map Grid.ofRows
private theorem box17503_8_gram269_right_eq : splitChild? row17503Orientation.signs box17503_8_gram269_run8 0 0 1 8 (185849149819938) true = box17503_8_gram269_right := by decide +kernel

private def box17503_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram269_left.bind (run row17503Orientation.signs 8 0x729697a192a1a981a251725121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram270_run0 : Option (Grid 11) := box17503_8_gram270_run0Rows.map Grid.ofRows
private theorem box17503_8_gram270_run0_eq : (box17503_8_gram269_left.bind (run row17503Orientation.signs 8 0x729697a192a1a981a251725121a051a8918484a1a0818031)) = box17503_8_gram270_run0 := by decide +kernel

private def box17503_8_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram270_run0.bind (run row17503Orientation.signs 4 0x729697a192a1a981))).map Grid.toRows)
private def box17503_8_gram270_run8 : Option (Grid 11) := box17503_8_gram270_run8Rows.map Grid.ofRows
private theorem box17503_8_gram270_run8_eq : (box17503_8_gram270_run0.bind (run row17503Orientation.signs 4 0x729697a192a1a981)) = box17503_8_gram270_run8 := by decide +kernel

private theorem box17503_8_gram270_run : box17503_8_gram269_left.bind (run row17503Orientation.signs 12 0x729697a192a1a981a251725121a051a8918484a1a0818031) = box17503_8_gram270_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x729697a192a1a981a251725121a051a8918484a1a0818031 box17503_8_gram270_run0_eq (box17503_8_gram270_run8_eq)

def box17503_8_gram270 : Tree 11 := .close 12 0x729697a192a1a981a251725121a051a8918484a1a0818031
private theorem box17503_8_gram270_checked : box17503_8_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram269_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram270_run (by decide +kernel)

private def box17503_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram269_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a0918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram271_run0 : Option (Grid 11) := box17503_8_gram271_run0Rows.map Grid.ofRows
private theorem box17503_8_gram271_run0_eq : (box17503_8_gram269_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a0918484a1a0818031)) = box17503_8_gram271_run0 := by decide +kernel

private def box17503_8_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram271_run0.bind (run row17503Orientation.signs 5 0xa21021a99276a28597a1))).map Grid.toRows)
private def box17503_8_gram271_run8 : Option (Grid 11) := box17503_8_gram271_run8Rows.map Grid.ofRows
private theorem box17503_8_gram271_run8_eq : (box17503_8_gram271_run0.bind (run row17503Orientation.signs 5 0xa21021a99276a28597a1)) = box17503_8_gram271_run8 := by decide +kernel

private theorem box17503_8_gram271_run : box17503_8_gram269_right.bind (run row17503Orientation.signs 13 0xa21021a99276a28597a17251a94182a021a0918484a1a0818031) = box17503_8_gram271_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a28597a17251a94182a021a0918484a1a0818031 box17503_8_gram271_run0_eq (box17503_8_gram271_run8_eq)

def box17503_8_gram271 : Tree 11 := .close 13 0xa21021a99276a28597a17251a94182a021a0918484a1a0818031
private theorem box17503_8_gram271_checked : box17503_8_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram269_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram271_run (by decide +kernel)

def box17503_8_gram269 : Tree 11 := .split 12 0x97a474a1745175a154a1a251a04151a8518353a8a381a371 1 8 (185849149819938) box17503_8_gram270 box17503_8_gram271
private theorem box17503_8_gram269_checked : box17503_8_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram267_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram269_run box17503_8_gram269_left_eq box17503_8_gram269_right_eq box17503_8_gram270_checked box17503_8_gram271_checked

def box17503_8_gram267 : Tree 11 := .split 6 0x40315183438153a884a1a381 1 10 (59235188271882) box17503_8_gram268 box17503_8_gram269
private theorem box17503_8_gram267_checked : box17503_8_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram259_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram267_run box17503_8_gram267_left_eq box17503_8_gram267_right_eq box17503_8_gram268_checked box17503_8_gram269_checked

def box17503_8_gram259 : Tree 11 := .split 2 0x84318031 8 10 (-109726581454584) box17503_8_gram260 box17503_8_gram267
private theorem box17503_8_gram259_checked : box17503_8_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram257_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram259_run box17503_8_gram259_left_eq box17503_8_gram259_right_eq box17503_8_gram260_checked box17503_8_gram267_checked

def box17503_8_gram257 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram258 box17503_8_gram259
private theorem box17503_8_gram257_checked : box17503_8_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram231_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram257_run box17503_8_gram257_left_eq box17503_8_gram257_right_eq box17503_8_gram258_checked box17503_8_gram259_checked

def box17503_8_gram231 : Tree 11 := .split 0 0x0 8 10 (-122349429750259) box17503_8_gram232 box17503_8_gram257
theorem box17503_8_gram231_checked : box17503_8_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram230_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram231_run box17503_8_gram231_left_eq box17503_8_gram231_right_eq box17503_8_gram232_checked box17503_8_gram257_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
