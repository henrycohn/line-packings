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
private theorem box17503_8_gram1442_run : box17503_8_gram1441_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1441_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1441_left

private def box17503_8_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1441_left 0 0 8 10 (-21366643384857) false).map Grid.toRows)
private def box17503_8_gram1442_left : Option (Grid 11) := box17503_8_gram1442_leftRows.map Grid.ofRows
private theorem box17503_8_gram1442_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1441_left 0 0 8 10 (-21366643384857) false = box17503_8_gram1442_left := by decide +kernel

private def box17503_8_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1441_left 0 0 8 10 (-21366643384857) true).map Grid.toRows)
private def box17503_8_gram1442_right : Option (Grid 11) := box17503_8_gram1442_rightRows.map Grid.ofRows
private theorem box17503_8_gram1442_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1441_left 0 0 8 10 (-21366643384857) true = box17503_8_gram1442_right := by decide +kernel

private theorem box17503_8_gram1443_run : box17503_8_gram1442_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1442_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1442_left

private def box17503_8_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1442_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1443_left : Option (Grid 11) := box17503_8_gram1443_leftRows.map Grid.ofRows
private theorem box17503_8_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1442_left 0 0 1 8 (124662301298082) false = box17503_8_gram1443_left := by decide +kernel

private def box17503_8_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1442_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1443_right : Option (Grid 11) := box17503_8_gram1443_rightRows.map Grid.ofRows
private theorem box17503_8_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1442_left 0 0 1 8 (124662301298082) true = box17503_8_gram1443_right := by decide +kernel

private def box17503_8_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1443_left.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a082a0a25050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_8_gram1444_run0 : Option (Grid 11) := box17503_8_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1444_run0_eq : (box17503_8_gram1443_left.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a082a0a25050a8918484a140a1a0818031)) = box17503_8_gram1444_run0 := by decide +kernel

private def box17503_8_gram1444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1444_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a0))).map Grid.toRows)
private def box17503_8_gram1444_run8 : Option (Grid 11) := box17503_8_gram1444_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1444_run8_eq : (box17503_8_gram1444_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a0)) = box17503_8_gram1444_run8 := by decide +kernel

private def box17503_8_gram1444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1444_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a0))).map Grid.toRows)
private def box17503_8_gram1444_run16 : Option (Grid 11) := box17503_8_gram1444_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1444_run16_eq : (box17503_8_gram1444_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a0)) = box17503_8_gram1444_run16 := by decide +kernel

private def box17503_8_gram1444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1444_run16.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a0))).map Grid.toRows)
private def box17503_8_gram1444_run24 : Option (Grid 11) := box17503_8_gram1444_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1444_run24_eq : (box17503_8_gram1444_run16.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a0)) = box17503_8_gram1444_run24 := by decide +kernel

private def box17503_8_gram1444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1444_run24.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298))).map Grid.toRows)
private def box17503_8_gram1444_run32 : Option (Grid 11) := box17503_8_gram1444_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1444_run32_eq : (box17503_8_gram1444_run24.bind (run row17503Orientation.signs 8 0x8094906260329231403132402130431032a84298)) = box17503_8_gram1444_run32 := by decide +kernel

private def box17503_8_gram1444_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1444_run32.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_8_gram1444_run40 : Option (Grid 11) := box17503_8_gram1444_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1444_run40_eq : (box17503_8_gram1444_run32.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_8_gram1444_run40 := by decide +kernel

private theorem box17503_8_gram1444_run : box17503_8_gram1443_left.bind (run row17503Orientation.signs 42 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a082a0a25050a8918484a140a1a0818031) = box17503_8_gram1444_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a082a0a25050a8918484a140a1a0818031 box17503_8_gram1444_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a0 box17503_8_gram1444_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a0 box17503_8_gram1444_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a0 box17503_8_gram1444_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8094906260329231403132402130431032a84298 box17503_8_gram1444_run32_eq (box17503_8_gram1444_run40_eq)))))

def box17503_8_gram1444 : Tree 11 := .close 42 0x8094906260329231403132402130431032a84298a2859184938143819231403184a082a042a032a021a04310a285a341403182a04310a2859184938143814081904184a082a0a25050a8918484a140a1a0818031
private theorem box17503_8_gram1444_checked : box17503_8_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1443_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1444_run (by decide +kernel)

private def box17503_8_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1443_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031))).map Grid.toRows)
private def box17503_8_gram1445_run0 : Option (Grid 11) := box17503_8_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1445_run0_eq : (box17503_8_gram1443_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031)) = box17503_8_gram1445_run0 := by decide +kernel

private theorem box17503_8_gram1445_run : box17503_8_gram1443_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031) = box17503_8_gram1445_run0 :=
  box17503_8_gram1445_run0_eq

private def box17503_8_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1445_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1445_left : Option (Grid 11) := box17503_8_gram1445_leftRows.map Grid.ofRows
private theorem box17503_8_gram1445_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1445_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1445_left := by decide +kernel

private def box17503_8_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1445_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1445_right : Option (Grid 11) := box17503_8_gram1445_rightRows.map Grid.ofRows
private theorem box17503_8_gram1445_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1445_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1445_right := by decide +kernel

private def box17503_8_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1445_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081))).map Grid.toRows)
private def box17503_8_gram1446_run0 : Option (Grid 11) := box17503_8_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1446_run0_eq : (box17503_8_gram1445_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081)) = box17503_8_gram1446_run0 := by decide +kernel

private def box17503_8_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1446_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a2859381))).map Grid.toRows)
private def box17503_8_gram1446_run8 : Option (Grid 11) := box17503_8_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1446_run8_eq : (box17503_8_gram1446_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a2859381)) = box17503_8_gram1446_run8 := by decide +kernel

private def box17503_8_gram1446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1446_run8.bind (run row17503Orientation.signs 3 0x82a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1446_run16 : Option (Grid 11) := box17503_8_gram1446_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1446_run16_eq : (box17503_8_gram1446_run8.bind (run row17503Orientation.signs 3 0x82a0a28582a0)) = box17503_8_gram1446_run16 := by decide +kernel

private theorem box17503_8_gram1446_run : box17503_8_gram1445_left.bind (run row17503Orientation.signs 19 0x82a0a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081) = box17503_8_gram1446_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a0a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081 box17503_8_gram1446_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a0a28582a0a28582a0a28582a0a28582a0a2859381 box17503_8_gram1446_run8_eq (box17503_8_gram1446_run16_eq))

private def box17503_8_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1446_run16 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1446_left : Option (Grid 11) := box17503_8_gram1446_leftRows.map Grid.ofRows
private theorem box17503_8_gram1446_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1446_run16 0 0 8 10 (-33989491680532) false = box17503_8_gram1446_left := by decide +kernel

private def box17503_8_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1446_run16 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1446_right : Option (Grid 11) := box17503_8_gram1446_rightRows.map Grid.ofRows
private theorem box17503_8_gram1446_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1446_run16 0 0 8 10 (-33989491680532) true = box17503_8_gram1446_right := by decide +kernel

private def box17503_8_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1446_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a192a121a053a851a850a8a285a981a381))).map Grid.toRows)
private def box17503_8_gram1447_run0 : Option (Grid 11) := box17503_8_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1447_run0_eq : (box17503_8_gram1446_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a192a121a053a851a850a8a285a981a381)) = box17503_8_gram1447_run0 := by decide +kernel

private def box17503_8_gram1447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1447_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a1))).map Grid.toRows)
private def box17503_8_gram1447_run8 : Option (Grid 11) := box17503_8_gram1447_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1447_run8_eq : (box17503_8_gram1447_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a1)) = box17503_8_gram1447_run8 := by decide +kernel

private def box17503_8_gram1447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1447_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543))).map Grid.toRows)
private def box17503_8_gram1447_run16 : Option (Grid 11) := box17503_8_gram1447_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1447_run16_eq : (box17503_8_gram1447_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543)) = box17503_8_gram1447_run16 := by decide +kernel

private def box17503_8_gram1447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1447_run16.bind (run row17503Orientation.signs 6 0x905295a192a190a150a1a041))).map Grid.toRows)
private def box17503_8_gram1447_run24 : Option (Grid 11) := box17503_8_gram1447_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1447_run24_eq : (box17503_8_gram1447_run16.bind (run row17503Orientation.signs 6 0x905295a192a190a150a1a041)) = box17503_8_gram1447_run24 := by decide +kernel

private theorem box17503_8_gram1447_run : box17503_8_gram1446_left.bind (run row17503Orientation.signs 30 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a192a121a053a851a850a8a285a981a381) = box17503_8_gram1447_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a192a121a053a851a850a8a285a981a381 box17503_8_gram1447_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a1 box17503_8_gram1447_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543 box17503_8_gram1447_run16_eq (box17503_8_gram1447_run24_eq)))

def box17503_8_gram1447 : Tree 11 := .close 30 0x905295a192a190a150a1a041a9404098905292a1a981903191a49543a982958292a1a981938191a4a98254a192a121a053a851a850a8a285a981a381
private theorem box17503_8_gram1447_checked : box17503_8_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1446_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1447_run (by decide +kernel)

private def box17503_8_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1446_right.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a021a0431032a8a28540a1a381a08182a0))).map Grid.toRows)
private def box17503_8_gram1448_run0 : Option (Grid 11) := box17503_8_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1448_run0_eq : (box17503_8_gram1446_right.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a021a0431032a8a28540a1a381a08182a0)) = box17503_8_gram1448_run0 := by decide +kernel

private def box17503_8_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1448_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a0))).map Grid.toRows)
private def box17503_8_gram1448_run8 : Option (Grid 11) := box17503_8_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1448_run8_eq : (box17503_8_gram1448_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a0)) = box17503_8_gram1448_run8 := by decide +kernel

private def box17503_8_gram1448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1448_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a032404298a285))).map Grid.toRows)
private def box17503_8_gram1448_run16 : Option (Grid 11) := box17503_8_gram1448_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1448_run16_eq : (box17503_8_gram1448_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a032404298a285)) = box17503_8_gram1448_run16 := by decide +kernel

private def box17503_8_gram1448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1448_run16.bind (run row17503Orientation.signs 3 0x321021a43294))).map Grid.toRows)
private def box17503_8_gram1448_run24 : Option (Grid 11) := box17503_8_gram1448_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1448_run24_eq : (box17503_8_gram1448_run16.bind (run row17503Orientation.signs 3 0x321021a43294)) = box17503_8_gram1448_run24 := by decide +kernel

private theorem box17503_8_gram1448_run : box17503_8_gram1446_right.bind (run row17503Orientation.signs 27 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a021a0431032a8a28540a1a381a08182a0) = box17503_8_gram1448_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a021a0431032a8a28540a1a381a08182a0 box17503_8_gram1448_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a0 box17503_8_gram1448_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a4329442939381923142a021a032404298a285 box17503_8_gram1448_run16_eq (box17503_8_gram1448_run24_eq)))

def box17503_8_gram1448 : Tree 11 := .close 27 0x321021a4329442939381923142a021a032404298a28591a4a982a9814381923184a082a042a021a0431032a8a28540a1a381a08182a0
private theorem box17503_8_gram1448_checked : box17503_8_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1446_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1448_run (by decide +kernel)

def box17503_8_gram1446 : Tree 11 := .split 19 0x82a0a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081 8 10 (-33989491680532) box17503_8_gram1447 box17503_8_gram1448
private theorem box17503_8_gram1446_checked : box17503_8_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1445_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1446_run box17503_8_gram1446_left_eq box17503_8_gram1446_right_eq box17503_8_gram1447_checked box17503_8_gram1448_checked

private def box17503_8_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1445_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a251904151a851a4918484a154a140a1a041))).map Grid.toRows)
private def box17503_8_gram1449_run0 : Option (Grid 11) := box17503_8_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1449_run0_eq : (box17503_8_gram1445_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a251904151a851a4918484a154a140a1a041)) = box17503_8_gram1449_run0 := by decide +kernel

private def box17503_8_gram1449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1449_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a251))).map Grid.toRows)
private def box17503_8_gram1449_run8 : Option (Grid 11) := box17503_8_gram1449_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1449_run8_eq : (box17503_8_gram1449_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a251)) = box17503_8_gram1449_run8 := by decide +kernel

private theorem box17503_8_gram1449_run : box17503_8_gram1445_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a251904151a851a4918484a154a140a1a041) = box17503_8_gram1449_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a251904151a851a4918484a154a140a1a041 box17503_8_gram1449_run0_eq (box17503_8_gram1449_run8_eq)

private def box17503_8_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1449_run8 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1449_left : Option (Grid 11) := box17503_8_gram1449_leftRows.map Grid.ofRows
private theorem box17503_8_gram1449_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1449_run8 0 0 8 10 (-33989491680532) false = box17503_8_gram1449_left := by decide +kernel

private def box17503_8_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1449_run8 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1449_right : Option (Grid 11) := box17503_8_gram1449_rightRows.map Grid.ofRows
private theorem box17503_8_gram1449_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1449_run8 0 0 8 10 (-33989491680532) true = box17503_8_gram1449_right := by decide +kernel

private def box17503_8_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1449_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram1450_run0 : Option (Grid 11) := box17503_8_gram1450_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1450_run0_eq : (box17503_8_gram1449_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram1450_run0 := by decide +kernel

private theorem box17503_8_gram1450_run : box17503_8_gram1449_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_8_gram1450_run0 :=
  box17503_8_gram1450_run0_eq

private def box17503_8_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1450_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1450_left : Option (Grid 11) := box17503_8_gram1450_leftRows.map Grid.ofRows
private theorem box17503_8_gram1450_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1450_run0 0 0 1 8 (136899671002453) false = box17503_8_gram1450_left := by decide +kernel

private def box17503_8_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1450_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1450_right : Option (Grid 11) := box17503_8_gram1450_rightRows.map Grid.ofRows
private theorem box17503_8_gram1450_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1450_run0 0 0 1 8 (136899671002453) true = box17503_8_gram1450_right := by decide +kernel

private def box17503_8_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1450_left.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1451_run0 : Option (Grid 11) := box17503_8_gram1451_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1451_run0_eq : (box17503_8_gram1450_left.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031)) = box17503_8_gram1451_run0 := by decide +kernel

private def box17503_8_gram1451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1451_run0.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a8))).map Grid.toRows)
private def box17503_8_gram1451_run8 : Option (Grid 11) := box17503_8_gram1451_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1451_run8_eq : (box17503_8_gram1451_run0.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a8)) = box17503_8_gram1451_run8 := by decide +kernel

private def box17503_8_gram1451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1451_run8.bind (run row17503Orientation.signs 7 0x9052908192a8a28592859184a943))).map Grid.toRows)
private def box17503_8_gram1451_run16 : Option (Grid 11) := box17503_8_gram1451_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1451_run16_eq : (box17503_8_gram1451_run8.bind (run row17503Orientation.signs 7 0x9052908192a8a28592859184a943)) = box17503_8_gram1451_run16 := by decide +kernel

private theorem box17503_8_gram1451_run : box17503_8_gram1450_left.bind (run row17503Orientation.signs 23 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031) = box17503_8_gram1451_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031 box17503_8_gram1451_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a8 box17503_8_gram1451_run8_eq (box17503_8_gram1451_run16_eq))

def box17503_8_gram1451 : Tree 11 := .close 23 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031
private theorem box17503_8_gram1451_checked : box17503_8_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1450_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1451_run (by decide +kernel)

private def box17503_8_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1450_right.bind (run row17503Orientation.signs 8 0x809490529285954354a182a053a851a850a8a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1452_run0 : Option (Grid 11) := box17503_8_gram1452_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1452_run0_eq : (box17503_8_gram1450_right.bind (run row17503Orientation.signs 8 0x809490529285954354a182a053a851a850a8a38193814381a0818031)) = box17503_8_gram1452_run0 := by decide +kernel

private def box17503_8_gram1452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1452_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a182a0))).map Grid.toRows)
private def box17503_8_gram1452_run8 : Option (Grid 11) := box17503_8_gram1452_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1452_run8_eq : (box17503_8_gram1452_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a182a0)) = box17503_8_gram1452_run8 := by decide +kernel

private theorem box17503_8_gram1452_run : box17503_8_gram1450_right.bind (run row17503Orientation.signs 14 0x809490529285954354a182a053a851a850a8a38193814381a0818031) = box17503_8_gram1452_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490529285954354a182a053a851a850a8a38193814381a0818031 box17503_8_gram1452_run0_eq (box17503_8_gram1452_run8_eq)

def box17503_8_gram1452 : Tree 11 := .close 14 0x809490529285954354a182a053a851a850a8a38193814381a0818031
private theorem box17503_8_gram1452_checked : box17503_8_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1450_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1452_run (by decide +kernel)

def box17503_8_gram1450 : Tree 11 := .split 1 0xa285 1 8 (136899671002453) box17503_8_gram1451 box17503_8_gram1452
private theorem box17503_8_gram1450_checked : box17503_8_gram1450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1449_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1450_run box17503_8_gram1450_left_eq box17503_8_gram1450_right_eq box17503_8_gram1451_checked box17503_8_gram1452_checked

private def box17503_8_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1449_right.bind (run row17503Orientation.signs 8 0x53a8a2859285954354a19381438182a042a0a31053a851a8a285918484a1a381a08182a0))).map Grid.toRows)
private def box17503_8_gram1453_run0 : Option (Grid 11) := box17503_8_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1453_run0_eq : (box17503_8_gram1449_right.bind (run row17503Orientation.signs 8 0x53a8a2859285954354a19381438182a042a0a31053a851a8a285918484a1a381a08182a0)) = box17503_8_gram1453_run0 := by decide +kernel

private def box17503_8_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1453_run0.bind (run row17503Orientation.signs 8 0x53a8a2859285954354a19381438182a042a0a310))).map Grid.toRows)
private def box17503_8_gram1453_run8 : Option (Grid 11) := box17503_8_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1453_run8_eq : (box17503_8_gram1453_run0.bind (run row17503Orientation.signs 8 0x53a8a2859285954354a19381438182a042a0a310)) = box17503_8_gram1453_run8 := by decide +kernel

private def box17503_8_gram1453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1453_run8.bind (run row17503Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box17503_8_gram1453_run16 : Option (Grid 11) := box17503_8_gram1453_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1453_run16_eq : (box17503_8_gram1453_run8.bind (run row17503Orientation.signs 2 0x53a8a285)) = box17503_8_gram1453_run16 := by decide +kernel

private theorem box17503_8_gram1453_run : box17503_8_gram1449_right.bind (run row17503Orientation.signs 18 0x53a8a2859285954354a19381438182a042a0a31053a851a8a285918484a1a381a08182a0) = box17503_8_gram1453_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x53a8a2859285954354a19381438182a042a0a31053a851a8a285918484a1a381a08182a0 box17503_8_gram1453_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x53a8a2859285954354a19381438182a042a0a310 box17503_8_gram1453_run8_eq (box17503_8_gram1453_run16_eq))

private def box17503_8_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1453_run16 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1453_left : Option (Grid 11) := box17503_8_gram1453_leftRows.map Grid.ofRows
private theorem box17503_8_gram1453_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1453_run16 0 0 1 8 (136899671002453) false = box17503_8_gram1453_left := by decide +kernel

private def box17503_8_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1453_run16 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1453_right : Option (Grid 11) := box17503_8_gram1453_rightRows.map Grid.ofRows
private theorem box17503_8_gram1453_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1453_run16 0 0 1 8 (136899671002453) true = box17503_8_gram1453_right := by decide +kernel

private def box17503_8_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1453_left.bind (run row17503Orientation.signs 8 0x5094954350929582905254a19081923182a021a09580324051a850a842989184908484a140a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1454_run0 : Option (Grid 11) := box17503_8_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1454_run0_eq : (box17503_8_gram1453_left.bind (run row17503Orientation.signs 8 0x5094954350929582905254a19081923182a021a09580324051a850a842989184908484a140a193814381a0818031)) = box17503_8_gram1454_run0 := by decide +kernel

private def box17503_8_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1454_run0.bind (run row17503Orientation.signs 8 0x5094954350929582905254a19081923182a021a09580324051a850a84298))).map Grid.toRows)
private def box17503_8_gram1454_run8 : Option (Grid 11) := box17503_8_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1454_run8_eq : (box17503_8_gram1454_run0.bind (run row17503Orientation.signs 8 0x5094954350929582905254a19081923182a021a09580324051a850a84298)) = box17503_8_gram1454_run8 := by decide +kernel

private def box17503_8_gram1454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1454_run8.bind (run row17503Orientation.signs 7 0x5094954350929582905254a19081))).map Grid.toRows)
private def box17503_8_gram1454_run16 : Option (Grid 11) := box17503_8_gram1454_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1454_run16_eq : (box17503_8_gram1454_run8.bind (run row17503Orientation.signs 7 0x5094954350929582905254a19081)) = box17503_8_gram1454_run16 := by decide +kernel

private theorem box17503_8_gram1454_run : box17503_8_gram1453_left.bind (run row17503Orientation.signs 23 0x5094954350929582905254a19081923182a021a09580324051a850a842989184908484a140a193814381a0818031) = box17503_8_gram1454_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x5094954350929582905254a19081923182a021a09580324051a850a842989184908484a140a193814381a0818031 box17503_8_gram1454_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x5094954350929582905254a19081923182a021a09580324051a850a84298 box17503_8_gram1454_run8_eq (box17503_8_gram1454_run16_eq))

def box17503_8_gram1454 : Tree 11 := .close 23 0x5094954350929582905254a19081923182a021a09580324051a850a842989184908484a140a193814381a0818031
private theorem box17503_8_gram1454_checked : box17503_8_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1453_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1454_run (by decide +kernel)

private def box17503_8_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1453_right.bind (run row17503Orientation.signs 8 0x431040989052438192a850a89285954384a1a9819381438140818031))).map Grid.toRows)
private def box17503_8_gram1455_run0 : Option (Grid 11) := box17503_8_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1455_run0_eq : (box17503_8_gram1453_right.bind (run row17503Orientation.signs 8 0x431040989052438192a850a89285954384a1a9819381438140818031)) = box17503_8_gram1455_run0 := by decide +kernel

private def box17503_8_gram1455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1455_run0.bind (run row17503Orientation.signs 6 0x431040989052438192a850a8))).map Grid.toRows)
private def box17503_8_gram1455_run8 : Option (Grid 11) := box17503_8_gram1455_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1455_run8_eq : (box17503_8_gram1455_run0.bind (run row17503Orientation.signs 6 0x431040989052438192a850a8)) = box17503_8_gram1455_run8 := by decide +kernel

private theorem box17503_8_gram1455_run : box17503_8_gram1453_right.bind (run row17503Orientation.signs 14 0x431040989052438192a850a89285954384a1a9819381438140818031) = box17503_8_gram1455_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x431040989052438192a850a89285954384a1a9819381438140818031 box17503_8_gram1455_run0_eq (box17503_8_gram1455_run8_eq)

def box17503_8_gram1455 : Tree 11 := .close 14 0x431040989052438192a850a89285954384a1a9819381438140818031
private theorem box17503_8_gram1455_checked : box17503_8_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1453_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1455_run (by decide +kernel)

def box17503_8_gram1453 : Tree 11 := .split 18 0x53a8a2859285954354a19381438182a042a0a31053a851a8a285918484a1a381a08182a0 1 8 (136899671002453) box17503_8_gram1454 box17503_8_gram1455
private theorem box17503_8_gram1453_checked : box17503_8_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1449_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1453_run box17503_8_gram1453_left_eq box17503_8_gram1453_right_eq box17503_8_gram1454_checked box17503_8_gram1455_checked

def box17503_8_gram1449 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a251904151a851a4918484a154a140a1a041 8 10 (-33989491680532) box17503_8_gram1450 box17503_8_gram1453
private theorem box17503_8_gram1449_checked : box17503_8_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1445_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1449_run box17503_8_gram1449_left_eq box17503_8_gram1449_right_eq box17503_8_gram1450_checked box17503_8_gram1453_checked

def box17503_8_gram1445 : Tree 11 := .split 4 0x51a451a8a0818031 1 10 (160217974637284) box17503_8_gram1446 box17503_8_gram1449
private theorem box17503_8_gram1445_checked : box17503_8_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1443_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1445_run box17503_8_gram1445_left_eq box17503_8_gram1445_right_eq box17503_8_gram1446_checked box17503_8_gram1449_checked

def box17503_8_gram1443 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1444 box17503_8_gram1445
private theorem box17503_8_gram1443_checked : box17503_8_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1442_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1443_run box17503_8_gram1443_left_eq box17503_8_gram1443_right_eq box17503_8_gram1444_checked box17503_8_gram1445_checked

private def box17503_8_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1442_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081))).map Grid.toRows)
private def box17503_8_gram1456_run0 : Option (Grid 11) := box17503_8_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1456_run0_eq : (box17503_8_gram1442_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081)) = box17503_8_gram1456_run0 := by decide +kernel

private theorem box17503_8_gram1456_run : box17503_8_gram1442_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081) = box17503_8_gram1456_run0 :=
  box17503_8_gram1456_run0_eq

private def box17503_8_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1456_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1456_left : Option (Grid 11) := box17503_8_gram1456_leftRows.map Grid.ofRows
private theorem box17503_8_gram1456_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1456_run0 0 0 1 8 (124662301298082) false = box17503_8_gram1456_left := by decide +kernel

private def box17503_8_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1456_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1456_right : Option (Grid 11) := box17503_8_gram1456_rightRows.map Grid.ofRows
private theorem box17503_8_gram1456_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1456_run0 0 0 1 8 (124662301298082) true = box17503_8_gram1456_right := by decide +kernel

private def box17503_8_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1456_left.bind (run row17503Orientation.signs 8 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a043104381403184a043104381a08140818031))).map Grid.toRows)
private def box17503_8_gram1457_run0 : Option (Grid 11) := box17503_8_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1457_run0_eq : (box17503_8_gram1456_left.bind (run row17503Orientation.signs 8 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a043104381403184a043104381a08140818031)) = box17503_8_gram1457_run0 := by decide +kernel

private def box17503_8_gram1457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1457_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a04310))).map Grid.toRows)
private def box17503_8_gram1457_run8 : Option (Grid 11) := box17503_8_gram1457_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1457_run8_eq : (box17503_8_gram1457_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a04310)) = box17503_8_gram1457_run8 := by decide +kernel

private def box17503_8_gram1457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1457_run8.bind (run row17503Orientation.signs 8 0x9052923132a09580a380a25050a8938491849084a84043108041))).map Grid.toRows)
private def box17503_8_gram1457_run16 : Option (Grid 11) := box17503_8_gram1457_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1457_run16_eq : (box17503_8_gram1457_run8.bind (run row17503Orientation.signs 8 0x9052923132a09580a380a25050a8938491849084a84043108041)) = box17503_8_gram1457_run16 := by decide +kernel

private def box17503_8_gram1457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1457_run16.bind (run row17503Orientation.signs 5 0x9052923132a09580a380))).map Grid.toRows)
private def box17503_8_gram1457_run24 : Option (Grid 11) := box17503_8_gram1457_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1457_run24_eq : (box17503_8_gram1457_run16.bind (run row17503Orientation.signs 5 0x9052923132a09580a380)) = box17503_8_gram1457_run24 := by decide +kernel

private theorem box17503_8_gram1457_run : box17503_8_gram1456_left.bind (run row17503Orientation.signs 29 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a043104381403184a043104381a08140818031) = box17503_8_gram1457_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a043104381403184a043104381a08140818031 box17503_8_gram1457_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a04310 box17503_8_gram1457_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9052923132a09580a380a25050a8938491849084a84043108041 box17503_8_gram1457_run16_eq (box17503_8_gram1457_run24_eq)))

def box17503_8_gram1457 : Tree 11 := .close 29 0x9052923132a09580a380a25050a8938491849084a840431080418431403184a043104381403184a043104381403184a043104381a08140818031
private theorem box17503_8_gram1457_checked : box17503_8_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1456_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1457_run (by decide +kernel)

private def box17503_8_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1456_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_8_gram1458_run0 : Option (Grid 11) := box17503_8_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1458_run0_eq : (box17503_8_gram1456_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_8_gram1458_run0 := by decide +kernel

private theorem box17503_8_gram1458_run : box17503_8_gram1456_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_8_gram1458_run0 :=
  box17503_8_gram1458_run0_eq

private def box17503_8_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1458_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1458_left : Option (Grid 11) := box17503_8_gram1458_leftRows.map Grid.ofRows
private theorem box17503_8_gram1458_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1458_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1458_left := by decide +kernel

private def box17503_8_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1458_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1458_right : Option (Grid 11) := box17503_8_gram1458_rightRows.map Grid.ofRows
private theorem box17503_8_gram1458_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1458_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1458_right := by decide +kernel

private def box17503_8_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1458_left.bind (run row17503Orientation.signs 1 0x54a8))).map Grid.toRows)
private def box17503_8_gram1459_run0 : Option (Grid 11) := box17503_8_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1459_run0_eq : (box17503_8_gram1458_left.bind (run row17503Orientation.signs 1 0x54a8)) = box17503_8_gram1459_run0 := by decide +kernel

private theorem box17503_8_gram1459_run : box17503_8_gram1458_left.bind (run row17503Orientation.signs 1 0x54a8) = box17503_8_gram1459_run0 :=
  box17503_8_gram1459_run0_eq

private def box17503_8_gram1459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1459_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1459_left : Option (Grid 11) := box17503_8_gram1459_leftRows.map Grid.ofRows
private theorem box17503_8_gram1459_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1459_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1459_left := by decide +kernel

private def box17503_8_gram1459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1459_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1459_right : Option (Grid 11) := box17503_8_gram1459_rightRows.map Grid.ofRows
private theorem box17503_8_gram1459_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1459_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1459_right := by decide +kernel

private def box17503_8_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1459_left.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a091844381a25184a0431051a851a440a1a081))).map Grid.toRows)
private def box17503_8_gram1460_run0 : Option (Grid 11) := box17503_8_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1460_run0_eq : (box17503_8_gram1459_left.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a091844381a25184a0431051a851a440a1a081)) = box17503_8_gram1460_run0 := by decide +kernel

private def box17503_8_gram1460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1460_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a09184))).map Grid.toRows)
private def box17503_8_gram1460_run8 : Option (Grid 11) := box17503_8_gram1460_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1460_run8_eq : (box17503_8_gram1460_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a09184)) = box17503_8_gram1460_run8 := by decide +kernel

private def box17503_8_gram1460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1460_run8.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a0))).map Grid.toRows)
private def box17503_8_gram1460_run16 : Option (Grid 11) := box17503_8_gram1460_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1460_run16_eq : (box17503_8_gram1460_run8.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a0)) = box17503_8_gram1460_run16 := by decide +kernel

private def box17503_8_gram1460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1460_run16.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_8_gram1460_run24 : Option (Grid 11) := box17503_8_gram1460_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1460_run24_eq : (box17503_8_gram1460_run16.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_8_gram1460_run24 := by decide +kernel

private theorem box17503_8_gram1460_run : box17503_8_gram1459_left.bind (run row17503Orientation.signs 26 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a091844381a25184a0431051a851a440a1a081) = box17503_8_gram1460_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a091844381a25184a0431051a851a440a1a081 box17503_8_gram1460_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a09184 box17503_8_gram1460_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490626032923121a032404298a285923182a0 box17503_8_gram1460_run16_eq (box17503_8_gram1460_run24_eq)))

def box17503_8_gram1460 : Tree 11 := .close 26 0x809490626032923121a032404298a285923182a042a032a8a28582a0a285938182a091844381a25184a0431051a851a440a1a081
private theorem box17503_8_gram1460_checked : box17503_8_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1459_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1460_run (by decide +kernel)

private def box17503_8_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1459_right.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a091844381a25184a0431051a851a440a1a041))).map Grid.toRows)
private def box17503_8_gram1461_run0 : Option (Grid 11) := box17503_8_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1461_run0_eq : (box17503_8_gram1459_right.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a091844381a25184a0431051a851a440a1a041)) = box17503_8_gram1461_run0 := by decide +kernel

private def box17503_8_gram1461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1461_run0.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a09184))).map Grid.toRows)
private def box17503_8_gram1461_run8 : Option (Grid 11) := box17503_8_gram1461_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1461_run8_eq : (box17503_8_gram1461_run0.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a09184)) = box17503_8_gram1461_run8 := by decide +kernel

private def box17503_8_gram1461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1461_run8.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a0))).map Grid.toRows)
private def box17503_8_gram1461_run16 : Option (Grid 11) := box17503_8_gram1461_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1461_run16_eq : (box17503_8_gram1461_run8.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a0)) = box17503_8_gram1461_run16 := by decide +kernel

private def box17503_8_gram1461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1461_run16.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a9829231))).map Grid.toRows)
private def box17503_8_gram1461_run24 : Option (Grid 11) := box17503_8_gram1461_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1461_run24_eq : (box17503_8_gram1461_run16.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a9829231)) = box17503_8_gram1461_run24 := by decide +kernel

private def box17503_8_gram1461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1461_run24.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a442939062603293819231))).map Grid.toRows)
private def box17503_8_gram1461_run32 : Option (Grid 11) := box17503_8_gram1461_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1461_run32_eq : (box17503_8_gram1461_run24.bind (run row17503Orientation.signs 8 0xa421a240213042103210409821a442939062603293819231)) = box17503_8_gram1461_run32 := by decide +kernel

private def box17503_8_gram1461_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1461_run32.bind (run row17503Orientation.signs 4 0xa421a24021304210))).map Grid.toRows)
private def box17503_8_gram1461_run40 : Option (Grid 11) := box17503_8_gram1461_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1461_run40_eq : (box17503_8_gram1461_run32.bind (run row17503Orientation.signs 4 0xa421a24021304210)) = box17503_8_gram1461_run40 := by decide +kernel

private theorem box17503_8_gram1461_run : box17503_8_gram1459_right.bind (run row17503Orientation.signs 44 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a091844381a25184a0431051a851a440a1a041) = box17503_8_gram1461_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a091844381a25184a0431051a851a440a1a041 box17503_8_gram1461_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a09184 box17503_8_gram1461_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a0 box17503_8_gram1461_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a9829231 box17503_8_gram1461_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa421a240213042103210409821a442939062603293819231 box17503_8_gram1461_run32_eq (box17503_8_gram1461_run40_eq)))))

def box17503_8_gram1461 : Tree 11 := .close 44 0xa421a240213042103210409821a44293906260329381923142a021a032404298a28591a4a982923182a021a032404298a285923182a042a032a8a28582a0a285a981938182a091844381a25184a0431051a851a440a1a041
private theorem box17503_8_gram1461_checked : box17503_8_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1459_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1461_run (by decide +kernel)

def box17503_8_gram1459 : Tree 11 := .split 1 0x54a8 1 10 (160217974637284) box17503_8_gram1460 box17503_8_gram1461
private theorem box17503_8_gram1459_checked : box17503_8_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1458_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1459_run box17503_8_gram1459_left_eq box17503_8_gram1459_right_eq box17503_8_gram1460_checked box17503_8_gram1461_checked

private def box17503_8_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1458_right.bind (run row17503Orientation.signs 4 0x51a454a8a285a081))).map Grid.toRows)
private def box17503_8_gram1462_run0 : Option (Grid 11) := box17503_8_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1462_run0_eq : (box17503_8_gram1458_right.bind (run row17503Orientation.signs 4 0x51a454a8a285a081)) = box17503_8_gram1462_run0 := by decide +kernel

private theorem box17503_8_gram1462_run : box17503_8_gram1458_right.bind (run row17503Orientation.signs 4 0x51a454a8a285a081) = box17503_8_gram1462_run0 :=
  box17503_8_gram1462_run0_eq

private def box17503_8_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1462_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1462_left : Option (Grid 11) := box17503_8_gram1462_leftRows.map Grid.ofRows
private theorem box17503_8_gram1462_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1462_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1462_left := by decide +kernel

private def box17503_8_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1462_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1462_right : Option (Grid 11) := box17503_8_gram1462_rightRows.map Grid.ofRows
private theorem box17503_8_gram1462_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1462_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1462_right := by decide +kernel

private def box17503_8_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1462_left.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0a380431051a850a8918440a1a08184a0))).map Grid.toRows)
private def box17503_8_gram1463_run0 : Option (Grid 11) := box17503_8_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1463_run0_eq : (box17503_8_gram1462_left.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0a380431051a850a8918440a1a08184a0)) = box17503_8_gram1463_run0 := by decide +kernel

private def box17503_8_gram1463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1463_run0.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0))).map Grid.toRows)
private def box17503_8_gram1463_run8 : Option (Grid 11) := box17503_8_gram1463_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1463_run8_eq : (box17503_8_gram1463_run0.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0)) = box17503_8_gram1463_run8 := by decide +kernel

private def box17503_8_gram1463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1463_run8.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210))).map Grid.toRows)
private def box17503_8_gram1463_run16 : Option (Grid 11) := box17503_8_gram1463_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1463_run16_eq : (box17503_8_gram1463_run8.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210)) = box17503_8_gram1463_run16 := by decide +kernel

private def box17503_8_gram1463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1463_run16.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298))).map Grid.toRows)
private def box17503_8_gram1463_run24 : Option (Grid 11) := box17503_8_gram1463_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1463_run24_eq : (box17503_8_gram1463_run16.bind (run row17503Orientation.signs 8 0x92319321213032109184219384a03240213043104298)) = box17503_8_gram1463_run24 := by decide +kernel

private def box17503_8_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1463_run24.bind (run row17503Orientation.signs 3 0x923193212130))).map Grid.toRows)
private def box17503_8_gram1463_run32 : Option (Grid 11) := box17503_8_gram1463_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1463_run32_eq : (box17503_8_gram1463_run24.bind (run row17503Orientation.signs 3 0x923193212130)) = box17503_8_gram1463_run32 := by decide +kernel

private theorem box17503_8_gram1463_run : box17503_8_gram1462_left.bind (run row17503Orientation.signs 35 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0a380431051a850a8918440a1a08184a0) = box17503_8_gram1463_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0a380431051a850a8918440a1a08184a0 box17503_8_gram1463_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0 box17503_8_gram1463_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210 box17503_8_gram1463_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x92319321213032109184219384a03240213043104298 box17503_8_gram1463_run24_eq (box17503_8_gram1463_run32_eq))))

def box17503_8_gram1463 : Tree 11 := .close 35 0x92319321213032109184219384a03240213043104298938142519231403182a032a021303210439851a491849381a25184a054a021a0a380431051a850a8918440a1a08184a0
private theorem box17503_8_gram1463_checked : box17503_8_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1462_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1463_run (by decide +kernel)

private def box17503_8_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1462_right.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a054a0a380431051a850a851a440a1a041))).map Grid.toRows)
private def box17503_8_gram1464_run0 : Option (Grid 11) := box17503_8_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1464_run0_eq : (box17503_8_gram1462_right.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a054a0a380431051a850a851a440a1a041)) = box17503_8_gram1464_run0 := by decide +kernel

private def box17503_8_gram1464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1464_run0.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a0))).map Grid.toRows)
private def box17503_8_gram1464_run8 : Option (Grid 11) := box17503_8_gram1464_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1464_run8_eq : (box17503_8_gram1464_run0.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a0)) = box17503_8_gram1464_run8 := by decide +kernel

private def box17503_8_gram1464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1464_run8.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381))).map Grid.toRows)
private def box17503_8_gram1464_run16 : Option (Grid 11) := box17503_8_gram1464_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1464_run16_eq : (box17503_8_gram1464_run8.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381)) = box17503_8_gram1464_run16 := by decide +kernel

private def box17503_8_gram1464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1464_run16.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a0))).map Grid.toRows)
private def box17503_8_gram1464_run24 : Option (Grid 11) := box17503_8_gram1464_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1464_run24_eq : (box17503_8_gram1464_run16.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a0)) = box17503_8_gram1464_run24 := by decide +kernel

private def box17503_8_gram1464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1464_run24.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a0))).map Grid.toRows)
private def box17503_8_gram1464_run32 : Option (Grid 11) := box17503_8_gram1464_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1464_run32_eq : (box17503_8_gram1464_run24.bind (run row17503Orientation.signs 8 0x8094906260323240429392313240213042984251923154a0)) = box17503_8_gram1464_run32 := by decide +kernel

private def box17503_8_gram1464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1464_run32.bind (run row17503Orientation.signs 4 0x8094906260323240))).map Grid.toRows)
private def box17503_8_gram1464_run40 : Option (Grid 11) := box17503_8_gram1464_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1464_run40_eq : (box17503_8_gram1464_run32.bind (run row17503Orientation.signs 4 0x8094906260323240)) = box17503_8_gram1464_run40 := by decide +kernel

private theorem box17503_8_gram1464_run : box17503_8_gram1462_right.bind (run row17503Orientation.signs 44 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a054a0a380431051a850a851a440a1a041) = box17503_8_gram1464_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a054a0a380431051a850a851a440a1a041 box17503_8_gram1464_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a0 box17503_8_gram1464_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381 box17503_8_gram1464_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a0 box17503_8_gram1464_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x8094906260323240429392313240213042984251923154a0 box17503_8_gram1464_run32_eq (box17503_8_gram1464_run40_eq)))))

def box17503_8_gram1464 : Tree 11 := .close 44 0x8094906260323240429392313240213042984251923154a082a0324021304298a2514251923182a032a0213050a1a25132a0213032859381a25182a053a851a491844381a25184a054a0a380431051a850a851a440a1a041
private theorem box17503_8_gram1464_checked : box17503_8_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1462_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1464_run (by decide +kernel)

def box17503_8_gram1462 : Tree 11 := .split 4 0x51a454a8a285a081 1 10 (160217974637284) box17503_8_gram1463 box17503_8_gram1464
private theorem box17503_8_gram1462_checked : box17503_8_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1458_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1462_run box17503_8_gram1462_left_eq box17503_8_gram1462_right_eq box17503_8_gram1463_checked box17503_8_gram1464_checked

def box17503_8_gram1458 : Tree 11 := .split 2 0xa0818031 8 10 (-8743795089182) box17503_8_gram1459 box17503_8_gram1462
private theorem box17503_8_gram1458_checked : box17503_8_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1456_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1458_run box17503_8_gram1458_left_eq box17503_8_gram1458_right_eq box17503_8_gram1459_checked box17503_8_gram1462_checked

def box17503_8_gram1456 : Tree 11 := .split 4 0x904184a040a1a081 1 8 (124662301298082) box17503_8_gram1457 box17503_8_gram1458
private theorem box17503_8_gram1456_checked : box17503_8_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1442_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1456_run box17503_8_gram1456_left_eq box17503_8_gram1456_right_eq box17503_8_gram1457_checked box17503_8_gram1458_checked

def box17503_8_gram1442 : Tree 11 := .split 0 0x0 8 10 (-21366643384857) box17503_8_gram1443 box17503_8_gram1456
theorem box17503_8_gram1442_checked : box17503_8_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1441_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1442_run box17503_8_gram1442_left_eq box17503_8_gram1442_right_eq box17503_8_gram1443_checked box17503_8_gram1456_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
