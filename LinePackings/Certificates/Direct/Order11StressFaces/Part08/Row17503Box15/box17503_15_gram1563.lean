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
private def box17503_15_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1549_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_15_gram1563_run0 : Option (Grid 11) := box17503_15_gram1563_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1563_run0_eq : (box17503_15_gram1549_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram1563_run0 := by decide +kernel

private theorem box17503_15_gram1563_run : box17503_15_gram1549_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram1563_run0 :=
  box17503_15_gram1563_run0_eq

private def box17503_15_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1563_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1563_left : Option (Grid 11) := box17503_15_gram1563_leftRows.map Grid.ofRows
private theorem box17503_15_gram1563_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1563_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1563_left := by decide +kernel

private def box17503_15_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1563_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1563_right : Option (Grid 11) := box17503_15_gram1563_rightRows.map Grid.ofRows
private theorem box17503_15_gram1563_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1563_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1563_right := by decide +kernel

private def box17503_15_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1563_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_15_gram1564_run0 : Option (Grid 11) := box17503_15_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1564_run0_eq : (box17503_15_gram1563_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_15_gram1564_run0 := by decide +kernel

private theorem box17503_15_gram1564_run : box17503_15_gram1563_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_15_gram1564_run0 :=
  box17503_15_gram1564_run0_eq

private def box17503_15_gram1564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1564_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1564_left : Option (Grid 11) := box17503_15_gram1564_leftRows.map Grid.ofRows
private theorem box17503_15_gram1564_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1564_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1564_left := by decide +kernel

private def box17503_15_gram1564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1564_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1564_right : Option (Grid 11) := box17503_15_gram1564_rightRows.map Grid.ofRows
private theorem box17503_15_gram1564_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1564_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1564_right := by decide +kernel

private def box17503_15_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1564_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a04381a25153a851a884a1a0818031))).map Grid.toRows)
private def box17503_15_gram1565_run0 : Option (Grid 11) := box17503_15_gram1565_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1565_run0_eq : (box17503_15_gram1564_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a04381a25153a851a884a1a0818031)) = box17503_15_gram1565_run0 := by decide +kernel

private def box17503_15_gram1565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1565_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_15_gram1565_run8 : Option (Grid 11) := box17503_15_gram1565_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1565_run8_eq : (box17503_15_gram1565_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_15_gram1565_run8 := by decide +kernel

private theorem box17503_15_gram1565_run : box17503_15_gram1564_left.bind (run row17503Orientation.signs 11 0xa28582a0a28582a04381a25153a851a884a1a0818031) = box17503_15_gram1565_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a04381a25153a851a884a1a0818031 box17503_15_gram1565_run0_eq (box17503_15_gram1565_run8_eq)

private def box17503_15_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1565_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1565_left : Option (Grid 11) := box17503_15_gram1565_leftRows.map Grid.ofRows
private theorem box17503_15_gram1565_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1565_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1565_left := by decide +kernel

private def box17503_15_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1565_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1565_right : Option (Grid 11) := box17503_15_gram1565_rightRows.map Grid.ofRows
private theorem box17503_15_gram1565_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1565_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1565_right := by decide +kernel

private def box17503_15_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1565_left.bind (run row17503Orientation.signs 8 0x8094409390a29381a9419180a285905292a182a021a050a891849084a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1566_run0 : Option (Grid 11) := box17503_15_gram1566_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1566_run0_eq : (box17503_15_gram1565_left.bind (run row17503Orientation.signs 8 0x8094409390a29381a9419180a285905292a182a021a050a891849084a943954384a154a140a1a381a081)) = box17503_15_gram1566_run0 := by decide +kernel

private def box17503_15_gram1566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1566_run0.bind (run row17503Orientation.signs 8 0x8094409390a29381a9419180a285905292a182a021a050a89184))).map Grid.toRows)
private def box17503_15_gram1566_run8 : Option (Grid 11) := box17503_15_gram1566_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1566_run8_eq : (box17503_15_gram1566_run0.bind (run row17503Orientation.signs 8 0x8094409390a29381a9419180a285905292a182a021a050a89184)) = box17503_15_gram1566_run8 := by decide +kernel

private def box17503_15_gram1566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1566_run8.bind (run row17503Orientation.signs 5 0x8094409390a29381a941))).map Grid.toRows)
private def box17503_15_gram1566_run16 : Option (Grid 11) := box17503_15_gram1566_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1566_run16_eq : (box17503_15_gram1566_run8.bind (run row17503Orientation.signs 5 0x8094409390a29381a941)) = box17503_15_gram1566_run16 := by decide +kernel

private theorem box17503_15_gram1566_run : box17503_15_gram1565_left.bind (run row17503Orientation.signs 21 0x8094409390a29381a9419180a285905292a182a021a050a891849084a943954384a154a140a1a381a081) = box17503_15_gram1566_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094409390a29381a9419180a285905292a182a021a050a891849084a943954384a154a140a1a381a081 box17503_15_gram1566_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390a29381a9419180a285905292a182a021a050a89184 box17503_15_gram1566_run8_eq (box17503_15_gram1566_run16_eq))

def box17503_15_gram1566 : Tree 11 := .close 21 0x8094409390a29381a9419180a285905292a182a021a050a891849084a943954384a154a140a1a381a081
private theorem box17503_15_gram1566_checked : box17503_15_gram1566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1565_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1566_run (by decide +kernel)

private def box17503_15_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1565_right.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a850a89184908484a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1567_run0 : Option (Grid 11) := box17503_15_gram1567_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1567_run0_eq : (box17503_15_gram1565_right.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a850a89184908484a154a140a1a381a081)) = box17503_15_gram1567_run0 := by decide +kernel

private def box17503_15_gram1567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1567_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a8))).map Grid.toRows)
private def box17503_15_gram1567_run8 : Option (Grid 11) := box17503_15_gram1567_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1567_run8_eq : (box17503_15_gram1567_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a8)) = box17503_15_gram1567_run8 := by decide +kernel

private def box17503_15_gram1567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1567_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1))).map Grid.toRows)
private def box17503_15_gram1567_run16 : Option (Grid 11) := box17503_15_gram1567_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1567_run16_eq : (box17503_15_gram1567_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1)) = box17503_15_gram1567_run16 := by decide +kernel

private def box17503_15_gram1567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1567_run16.bind (run row17503Orientation.signs 3 0x908490a240a1))).map Grid.toRows)
private def box17503_15_gram1567_run24 : Option (Grid 11) := box17503_15_gram1567_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1567_run24_eq : (box17503_15_gram1567_run16.bind (run row17503Orientation.signs 3 0x908490a240a1)) = box17503_15_gram1567_run24 := by decide +kernel

private theorem box17503_15_gram1567_run : box17503_15_gram1565_right.bind (run row17503Orientation.signs 27 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a850a89184908484a154a140a1a381a081) = box17503_15_gram1567_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a850a89184908484a154a140a1a381a081 box17503_15_gram1567_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a8 box17503_15_gram1567_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a240a1a941a04184909180409890a2905292a1 box17503_15_gram1567_run16_eq (box17503_15_gram1567_run24_eq)))

def box17503_15_gram1567 : Tree 11 := .close 27 0x908490a240a1a941a04184909180409890a2905292a121a0a285a94395439381438182a091a850a89184908484a154a140a1a381a081
private theorem box17503_15_gram1567_checked : box17503_15_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1565_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1567_run (by decide +kernel)

def box17503_15_gram1565 : Tree 11 := .split 11 0xa28582a0a28582a04381a25153a851a884a1a0818031 1 10 (121284412105608) box17503_15_gram1566 box17503_15_gram1567
private theorem box17503_15_gram1565_checked : box17503_15_gram1565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1564_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1565_run box17503_15_gram1565_left_eq box17503_15_gram1565_right_eq box17503_15_gram1566_checked box17503_15_gram1567_checked

private def box17503_15_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1564_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_15_gram1568_run0 : Option (Grid 11) := box17503_15_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1568_run0_eq : (box17503_15_gram1564_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_15_gram1568_run0 := by decide +kernel

private theorem box17503_15_gram1568_run : box17503_15_gram1564_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_15_gram1568_run0 :=
  box17503_15_gram1568_run0_eq

private def box17503_15_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1568_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1568_left : Option (Grid 11) := box17503_15_gram1568_leftRows.map Grid.ofRows
private theorem box17503_15_gram1568_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1568_run0 0 0 1 10 (121284412105608) false = box17503_15_gram1568_left := by decide +kernel

private def box17503_15_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1568_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1568_right : Option (Grid 11) := box17503_15_gram1568_rightRows.map Grid.ofRows
private theorem box17503_15_gram1568_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1568_run0 0 0 1 10 (121284412105608) true = box17503_15_gram1568_right := by decide +kernel

private def box17503_15_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1568_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251954354a1438153a851a887a3a381a081))).map Grid.toRows)
private def box17503_15_gram1569_run0 : Option (Grid 11) := box17503_15_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1569_run0_eq : (box17503_15_gram1568_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251954354a1438153a851a887a3a381a081)) = box17503_15_gram1569_run0 := by decide +kernel

private def box17503_15_gram1569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1569_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1569_run8 : Option (Grid 11) := box17503_15_gram1569_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1569_run8_eq : (box17503_15_gram1569_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_15_gram1569_run8 := by decide +kernel

private theorem box17503_15_gram1569_run : box17503_15_gram1568_left.bind (run row17503Orientation.signs 13 0xa25121a0a25121a0a251954354a1438153a851a887a3a381a081) = box17503_15_gram1569_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a251954354a1438153a851a887a3a381a081 box17503_15_gram1569_run0_eq (box17503_15_gram1569_run8_eq)

private def box17503_15_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1569_run8 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1569_left : Option (Grid 11) := box17503_15_gram1569_leftRows.map Grid.ofRows
private theorem box17503_15_gram1569_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1569_run8 0 0 8 10 (-96727131219248) false = box17503_15_gram1569_left := by decide +kernel

private def box17503_15_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1569_run8 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1569_right : Option (Grid 11) := box17503_15_gram1569_rightRows.map Grid.ofRows
private theorem box17503_15_gram1569_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1569_run8 0 0 8 10 (-96727131219248) true = box17503_15_gram1569_right := by decide +kernel

private def box17503_15_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1569_left.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1570_run0 : Option (Grid 11) := box17503_15_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run0_eq : (box17503_15_gram1569_left.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084718387a184a140a1a381a081a25121a0)) = box17503_15_gram1570_run0 := by decide +kernel

private def box17503_15_gram1570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run0.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084))).map Grid.toRows)
private def box17503_15_gram1570_run8 : Option (Grid 11) := box17503_15_gram1570_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run8_eq : (box17503_15_gram1570_run0.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084)) = box17503_15_gram1570_run8 := by decide +kernel

private def box17503_15_gram1570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run8.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a1))).map Grid.toRows)
private def box17503_15_gram1570_run16 : Option (Grid 11) := box17503_15_gram1570_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run16_eq : (box17503_15_gram1570_run8.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a1)) = box17503_15_gram1570_run16 := by decide +kernel

private def box17503_15_gram1570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run16.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a1))).map Grid.toRows)
private def box17503_15_gram1570_run24 : Option (Grid 11) := box17503_15_gram1570_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run24_eq : (box17503_15_gram1570_run16.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a1)) = box17503_15_gram1570_run24 := by decide +kernel

private def box17503_15_gram1570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run24.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a1))).map Grid.toRows)
private def box17503_15_gram1570_run32 : Option (Grid 11) := box17503_15_gram1570_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run32_eq : (box17503_15_gram1570_run24.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a1)) = box17503_15_gram1570_run32 := by decide +kernel

private def box17503_15_gram1570_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run32.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a2517251325150212130))).map Grid.toRows)
private def box17503_15_gram1570_run40 : Option (Grid 11) := box17503_15_gram1570_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run40_eq : (box17503_15_gram1570_run32.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a2517251325150212130)) = box17503_15_gram1570_run40 := by decide +kernel

private def box17503_15_gram1570_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run40.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a260729052))).map Grid.toRows)
private def box17503_15_gram1570_run48 : Option (Grid 11) := box17503_15_gram1570_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run48_eq : (box17503_15_gram1570_run40.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a260729052)) = box17503_15_gram1570_run48 := by decide +kernel

private def box17503_15_gram1570_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run48.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a94184909180))).map Grid.toRows)
private def box17503_15_gram1570_run56 : Option (Grid 11) := box17503_15_gram1570_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run56_eq : (box17503_15_gram1570_run48.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a192a14381a25172513251a94184909180)) = box17503_15_gram1570_run56 := by decide +kernel

private def box17503_15_gram1570_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1570_run56.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a1))).map Grid.toRows)
private def box17503_15_gram1570_run64 : Option (Grid 11) := box17503_15_gram1570_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1570_run64_eq : (box17503_15_gram1570_run56.bind (run row17503Orientation.signs 8 0x217661949184718364536592637287a1)) = box17503_15_gram1570_run64 := by decide +kernel

private theorem box17503_15_gram1570_run : box17503_15_gram1569_left.bind (run row17503Orientation.signs 72 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084718387a184a140a1a381a081a25121a0) = box17503_15_gram1570_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084718387a184a140a1a381a081a25121a0 box17503_15_gram1570_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084 box17503_15_gram1570_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a1 box17503_15_gram1570_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a1 box17503_15_gram1570_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a1 box17503_15_gram1570_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a2517251325150212130 box17503_15_gram1570_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a260729052 box17503_15_gram1570_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x217661949184718364536592637287a192a14381a25172513251a94184909180 box17503_15_gram1570_run56_eq (box17503_15_gram1570_run64_eq))))))))

def box17503_15_gram1570 : Tree 11 := .close 72 0x217661949184718364536592637287a192a14381a25172513251a941849091802130612032107296927690a26072905297a175a192a1a25172513251502121303210729692767183708397a187a175a192a17251325121303210718387a175a132512130321095a870a8718387a154a13251a94121a053a891a851a850a89084718387a184a140a1a381a081a25121a0
private theorem box17503_15_gram1570_checked : box17503_15_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1569_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1570_run (by decide +kernel)

private def box17503_15_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1569_right.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a850a89184908484a140a1a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1571_run0 : Option (Grid 11) := box17503_15_gram1571_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1571_run0_eq : (box17503_15_gram1569_right.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a850a89184908484a140a1a081a25121a0)) = box17503_15_gram1571_run0 := by decide +kernel

private def box17503_15_gram1571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1571_run0.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a8))).map Grid.toRows)
private def box17503_15_gram1571_run8 : Option (Grid 11) := box17503_15_gram1571_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1571_run8_eq : (box17503_15_gram1571_run0.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a8)) = box17503_15_gram1571_run8 := by decide +kernel

private def box17503_15_gram1571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1571_run8.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a091809052))).map Grid.toRows)
private def box17503_15_gram1571_run16 : Option (Grid 11) := box17503_15_gram1571_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1571_run16_eq : (box17503_15_gram1571_run8.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a091809052)) = box17503_15_gram1571_run16 := by decide +kernel

private def box17503_15_gram1571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1571_run16.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a0849091804098))).map Grid.toRows)
private def box17503_15_gram1571_run24 : Option (Grid 11) := box17503_15_gram1571_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1571_run24_eq : (box17503_15_gram1571_run16.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a0849091804098)) = box17503_15_gram1571_run24 := by decide +kernel

private def box17503_15_gram1571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1571_run24.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a098409891849084))).map Grid.toRows)
private def box17503_15_gram1571_run32 : Option (Grid 11) := box17503_15_gram1571_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1571_run32_eq : (box17503_15_gram1571_run24.bind (run row17503Orientation.signs 8 0xa940a920a21021a9a098409891849084)) = box17503_15_gram1571_run32 := by decide +kernel

private theorem box17503_15_gram1571_run : box17503_15_gram1569_right.bind (run row17503Orientation.signs 40 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a850a89184908484a140a1a081a25121a0) = box17503_15_gram1571_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a850a89184908484a140a1a081a25121a0 box17503_15_gram1571_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a8 box17503_15_gram1571_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a091809052 box17503_15_gram1571_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa940a920a21021a9a09840989184908490a2a251a941a04121a0849091804098 box17503_15_gram1571_run24_eq (box17503_15_gram1571_run32_eq))))

def box17503_15_gram1571 : Tree 11 := .close 40 0xa940a920a21021a9a09840989184908490a2a251a941a04121a084909180409890a2905292a1a251a94121a09180905292a1a251a941502121a095a891a851a850a89184908484a140a1a081a25121a0
private theorem box17503_15_gram1571_checked : box17503_15_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1569_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1571_run (by decide +kernel)

def box17503_15_gram1569 : Tree 11 := .split 13 0xa25121a0a25121a0a251954354a1438153a851a887a3a381a081 8 10 (-96727131219248) box17503_15_gram1570 box17503_15_gram1571
private theorem box17503_15_gram1569_checked : box17503_15_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1568_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1569_run box17503_15_gram1569_left_eq box17503_15_gram1569_right_eq box17503_15_gram1570_checked box17503_15_gram1571_checked

private def box17503_15_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1568_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0954354a14381a251a94153a891a851a891a4a081))).map Grid.toRows)
private def box17503_15_gram1572_run0 : Option (Grid 11) := box17503_15_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1572_run0_eq : (box17503_15_gram1568_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0954354a14381a251a94153a891a851a891a4a081)) = box17503_15_gram1572_run0 := by decide +kernel

private def box17503_15_gram1572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1572_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0954354a1))).map Grid.toRows)
private def box17503_15_gram1572_run8 : Option (Grid 11) := box17503_15_gram1572_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1572_run8_eq : (box17503_15_gram1572_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0954354a1)) = box17503_15_gram1572_run8 := by decide +kernel

private theorem box17503_15_gram1572_run : box17503_15_gram1568_right.bind (run row17503Orientation.signs 14 0xa25121a0a25121a0954354a14381a251a94153a891a851a891a4a081) = box17503_15_gram1572_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a0954354a14381a251a94153a891a851a891a4a081 box17503_15_gram1572_run0_eq (box17503_15_gram1572_run8_eq)

private def box17503_15_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1572_run8 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1572_left : Option (Grid 11) := box17503_15_gram1572_leftRows.map Grid.ofRows
private theorem box17503_15_gram1572_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1572_run8 0 0 8 10 (-96727131219248) false = box17503_15_gram1572_left := by decide +kernel

private def box17503_15_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1572_run8 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1572_right : Option (Grid 11) := box17503_15_gram1572_rightRows.map Grid.ofRows
private theorem box17503_15_gram1572_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1572_run8 0 0 8 10 (-96727131219248) true = box17503_15_gram1572_right := by decide +kernel

private def box17503_15_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1572_left.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1573_run0 : Option (Grid 11) := box17503_15_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1573_run0_eq : (box17503_15_gram1572_left.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8718387a184a140a1a381a081a25121a0)) = box17503_15_gram1573_run0 := by decide +kernel

private def box17503_15_gram1573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1573_run0.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8))).map Grid.toRows)
private def box17503_15_gram1573_run8 : Option (Grid 11) := box17503_15_gram1573_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1573_run8_eq : (box17503_15_gram1573_run0.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8)) = box17503_15_gram1573_run8 := by decide +kernel

private def box17503_15_gram1573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1573_run8.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a143819081))).map Grid.toRows)
private def box17503_15_gram1573_run16 : Option (Grid 11) := box17503_15_gram1573_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1573_run16_eq : (box17503_15_gram1573_run8.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a143819081)) = box17503_15_gram1573_run16 := by decide +kernel

private def box17503_15_gram1573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1573_run16.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130))).map Grid.toRows)
private def box17503_15_gram1573_run24 : Option (Grid 11) := box17503_15_gram1573_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1573_run24_eq : (box17503_15_gram1573_run16.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130)) = box17503_15_gram1573_run24 := by decide +kernel

private def box17503_15_gram1573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1573_run24.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a2513251))).map Grid.toRows)
private def box17503_15_gram1573_run32 : Option (Grid 11) := box17503_15_gram1573_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1573_run32_eq : (box17503_15_gram1573_run24.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a2513251)) = box17503_15_gram1573_run32 := by decide +kernel

private def box17503_15_gram1573_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1573_run32.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120))).map Grid.toRows)
private def box17503_15_gram1573_run40 : Option (Grid 11) := box17503_15_gram1573_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1573_run40_eq : (box17503_15_gram1573_run32.bind (run row17503Orientation.signs 8 0x312021766194718387a16451725132516521918021306120)) = box17503_15_gram1573_run40 := by decide +kernel

private def box17503_15_gram1573_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1573_run40.bind (run row17503Orientation.signs 4 0x3120217661947183))).map Grid.toRows)
private def box17503_15_gram1573_run48 : Option (Grid 11) := box17503_15_gram1573_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1573_run48_eq : (box17503_15_gram1573_run40.bind (run row17503Orientation.signs 4 0x3120217661947183)) = box17503_15_gram1573_run48 := by decide +kernel

private theorem box17503_15_gram1573_run : box17503_15_gram1572_left.bind (run row17503Orientation.signs 52 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8718387a184a140a1a381a081a25121a0) = box17503_15_gram1573_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8718387a184a140a1a381a081a25121a0 box17503_15_gram1573_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8 box17503_15_gram1573_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a143819081 box17503_15_gram1573_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130 box17503_15_gram1573_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a2513251 box17503_15_gram1573_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x312021766194718387a16451725132516521918021306120 box17503_15_gram1573_run40_eq (box17503_15_gram1573_run48_eq))))))

def box17503_15_gram1573 : Tree 11 := .close 52 0x312021766194718387a16451725132516521918021306120321087a56592905275a192a1a251325150212130321061947183605232512130321064a987a5504375a154a1438190813251a94121a095a853a891a851a890a8718387a184a140a1a381a081a25121a0
private theorem box17503_15_gram1573_checked : box17503_15_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1572_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1573_run (by decide +kernel)

private def box17503_15_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1572_right.bind (run row17503Orientation.signs 8 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a25121a093a853a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1574_run0 : Option (Grid 11) := box17503_15_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1574_run0_eq : (box17503_15_gram1572_right.bind (run row17503Orientation.signs 8 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a25121a093a853a851a887a384a1a381a081)) = box17503_15_gram1574_run0 := by decide +kernel

private def box17503_15_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1574_run0.bind (run row17503Orientation.signs 8 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a251))).map Grid.toRows)
private def box17503_15_gram1574_run8 : Option (Grid 11) := box17503_15_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1574_run8_eq : (box17503_15_gram1574_run0.bind (run row17503Orientation.signs 8 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a251)) = box17503_15_gram1574_run8 := by decide +kernel

private def box17503_15_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1574_run8.bind (run row17503Orientation.signs 8 0x75a132512130321093a87183a94387a1))).map Grid.toRows)
private def box17503_15_gram1574_run16 : Option (Grid 11) := box17503_15_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1574_run16_eq : (box17503_15_gram1574_run8.bind (run row17503Orientation.signs 8 0x75a132512130321093a87183a94387a1)) = box17503_15_gram1574_run16 := by decide +kernel

private theorem box17503_15_gram1574_run : box17503_15_gram1572_right.bind (run row17503Orientation.signs 24 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a25121a093a853a851a887a384a1a381a081) = box17503_15_gram1574_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a25121a093a853a851a887a384a1a381a081 box17503_15_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a251 box17503_15_gram1574_run8_eq (box17503_15_gram1574_run16_eq))

private def box17503_15_gram1574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1574_run16 0 0 1 8 (171259400323337) false).map Grid.toRows)
private def box17503_15_gram1574_left : Option (Grid 11) := box17503_15_gram1574_leftRows.map Grid.ofRows
private theorem box17503_15_gram1574_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1574_run16 0 0 1 8 (171259400323337) false = box17503_15_gram1574_left := by decide +kernel

private def box17503_15_gram1574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1574_run16 0 0 1 8 (171259400323337) true).map Grid.toRows)
private def box17503_15_gram1574_right : Option (Grid 11) := box17503_15_gram1574_rightRows.map Grid.ofRows
private theorem box17503_15_gram1574_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1574_run16 0 0 1 8 (171259400323337) true = box17503_15_gram1574_right := by decide +kernel

private def box17503_15_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1574_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381a25172512130))).map Grid.toRows)
private def box17503_15_gram1575_run0 : Option (Grid 11) := box17503_15_gram1575_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1575_run0_eq : (box17503_15_gram1574_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381a25172512130)) = box17503_15_gram1575_run0 := by decide +kernel

private def box17503_15_gram1575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1575_run0.bind (run row17503Orientation.signs 6 0x321032a921a993a892769184))).map Grid.toRows)
private def box17503_15_gram1575_run8 : Option (Grid 11) := box17503_15_gram1575_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1575_run8_eq : (box17503_15_gram1575_run0.bind (run row17503Orientation.signs 6 0x321032a921a993a892769184)) = box17503_15_gram1575_run8 := by decide +kernel

private theorem box17503_15_gram1575_run : box17503_15_gram1574_left.bind (run row17503Orientation.signs 14 0x321032a921a993a89276918497a3a94384a1a3814381a25172512130) = box17503_15_gram1575_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a89276918497a3a94384a1a3814381a25172512130 box17503_15_gram1575_run0_eq (box17503_15_gram1575_run8_eq)

def box17503_15_gram1575 : Tree 11 := .close 14 0x321032a921a993a89276918497a3a94384a1a3814381a25172512130
private theorem box17503_15_gram1575_checked : box17503_15_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1574_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1575_run (by decide +kernel)

private def box17503_15_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1574_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a2515021213032a995a893a851a850a89184a94384a140a1a3814381a081a25180312130))).map Grid.toRows)
private def box17503_15_gram1576_run0 : Option (Grid 11) := box17503_15_gram1576_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1576_run0_eq : (box17503_15_gram1574_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a2515021213032a995a893a851a850a89184a94384a140a1a3814381a081a25180312130)) = box17503_15_gram1576_run0 := by decide +kernel

private def box17503_15_gram1576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1576_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a2515021213032a995a893a851a850a89184a943))).map Grid.toRows)
private def box17503_15_gram1576_run8 : Option (Grid 11) := box17503_15_gram1576_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1576_run8_eq : (box17503_15_gram1576_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a2515021213032a995a893a851a850a89184a943)) = box17503_15_gram1576_run8 := by decide +kernel

private def box17503_15_gram1576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1576_run8.bind (run row17503Orientation.signs 6 0x80944093905292a1a2515021))).map Grid.toRows)
private def box17503_15_gram1576_run16 : Option (Grid 11) := box17503_15_gram1576_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1576_run16_eq : (box17503_15_gram1576_run8.bind (run row17503Orientation.signs 6 0x80944093905292a1a2515021)) = box17503_15_gram1576_run16 := by decide +kernel

private theorem box17503_15_gram1576_run : box17503_15_gram1574_right.bind (run row17503Orientation.signs 22 0x80944093905292a1a2515021213032a995a893a851a850a89184a94384a140a1a3814381a081a25180312130) = box17503_15_gram1576_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80944093905292a1a2515021213032a995a893a851a850a89184a94384a140a1a3814381a081a25180312130 box17503_15_gram1576_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905292a1a2515021213032a995a893a851a850a89184a943 box17503_15_gram1576_run8_eq (box17503_15_gram1576_run16_eq))

def box17503_15_gram1576 : Tree 11 := .close 22 0x80944093905292a1a2515021213032a995a893a851a850a89184a94384a140a1a3814381a081a25180312130
private theorem box17503_15_gram1576_checked : box17503_15_gram1576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1574_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1576_run (by decide +kernel)

def box17503_15_gram1574 : Tree 11 := .split 24 0x75a132512130321093a87183a94387a1325121a093a87183a94387a14381a25121a093a853a851a887a384a1a381a081 1 8 (171259400323337) box17503_15_gram1575 box17503_15_gram1576
private theorem box17503_15_gram1574_checked : box17503_15_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1572_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1574_run box17503_15_gram1574_left_eq box17503_15_gram1574_right_eq box17503_15_gram1575_checked box17503_15_gram1576_checked

def box17503_15_gram1572 : Tree 11 := .split 14 0xa25121a0a25121a0954354a14381a251a94153a891a851a891a4a081 8 10 (-96727131219248) box17503_15_gram1573 box17503_15_gram1574
private theorem box17503_15_gram1572_checked : box17503_15_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1568_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1572_run box17503_15_gram1572_left_eq box17503_15_gram1572_right_eq box17503_15_gram1573_checked box17503_15_gram1574_checked

def box17503_15_gram1568 : Tree 11 := .split 3 0xa083a3818031 1 10 (121284412105608) box17503_15_gram1569 box17503_15_gram1572
private theorem box17503_15_gram1568_checked : box17503_15_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1564_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1568_run box17503_15_gram1568_left_eq box17503_15_gram1568_right_eq box17503_15_gram1569_checked box17503_15_gram1572_checked

def box17503_15_gram1564 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (165292165390749) box17503_15_gram1565 box17503_15_gram1568
private theorem box17503_15_gram1564_checked : box17503_15_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1563_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1564_run box17503_15_gram1564_left_eq box17503_15_gram1564_right_eq box17503_15_gram1565_checked box17503_15_gram1568_checked

private def box17503_15_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1563_right.bind (run row17503Orientation.signs 6 0x90319381a251a03191a851a8))).map Grid.toRows)
private def box17503_15_gram1577_run0 : Option (Grid 11) := box17503_15_gram1577_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1577_run0_eq : (box17503_15_gram1563_right.bind (run row17503Orientation.signs 6 0x90319381a251a03191a851a8)) = box17503_15_gram1577_run0 := by decide +kernel

private theorem box17503_15_gram1577_run : box17503_15_gram1563_right.bind (run row17503Orientation.signs 6 0x90319381a251a03191a851a8) = box17503_15_gram1577_run0 :=
  box17503_15_gram1577_run0_eq

private def box17503_15_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1577_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1577_left : Option (Grid 11) := box17503_15_gram1577_leftRows.map Grid.ofRows
private theorem box17503_15_gram1577_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1577_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1577_left := by decide +kernel

private def box17503_15_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1577_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1577_right : Option (Grid 11) := box17503_15_gram1577_rightRows.map Grid.ofRows
private theorem box17503_15_gram1577_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1577_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1577_right := by decide +kernel

private def box17503_15_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1577_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285954354a19381438182a053a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram1578_run0 : Option (Grid 11) := box17503_15_gram1578_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1578_run0_eq : (box17503_15_gram1577_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285954354a19381438182a053a851a850a8918484a1a0818031)) = box17503_15_gram1578_run0 := by decide +kernel

private def box17503_15_gram1578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1578_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285954354a193814381))).map Grid.toRows)
private def box17503_15_gram1578_run8 : Option (Grid 11) := box17503_15_gram1578_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1578_run8_eq : (box17503_15_gram1578_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285954354a193814381)) = box17503_15_gram1578_run8 := by decide +kernel

private def box17503_15_gram1578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1578_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram1578_run16 : Option (Grid 11) := box17503_15_gram1578_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1578_run16_eq : (box17503_15_gram1578_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram1578_run16 := by decide +kernel

private theorem box17503_15_gram1578_run : box17503_15_gram1577_left.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a285954354a19381438182a053a851a850a8918484a1a0818031) = box17503_15_gram1578_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a285954354a19381438182a053a851a850a8918484a1a0818031 box17503_15_gram1578_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a285954354a193814381 box17503_15_gram1578_run8_eq (box17503_15_gram1578_run16_eq))

private def box17503_15_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1578_run16 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1578_left : Option (Grid 11) := box17503_15_gram1578_leftRows.map Grid.ofRows
private theorem box17503_15_gram1578_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1578_run16 0 0 1 10 (121284412105608) false = box17503_15_gram1578_left := by decide +kernel

private def box17503_15_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1578_run16 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1578_right : Option (Grid 11) := box17503_15_gram1578_rightRows.map Grid.ofRows
private theorem box17503_15_gram1578_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1578_run16 0 0 1 10 (121284412105608) true = box17503_15_gram1578_right := by decide +kernel

private def box17503_15_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1578_left.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a940a92091849084905284a192a172a140a1a981a08121a0))).map Grid.toRows)
private def box17503_15_gram1579_run0 : Option (Grid 11) := box17503_15_gram1579_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1579_run0_eq : (box17503_15_gram1578_left.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a940a92091849084905284a192a172a140a1a981a08121a0)) = box17503_15_gram1579_run0 := by decide +kernel

private def box17503_15_gram1579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1579_run0.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a940a92091849084))).map Grid.toRows)
private def box17503_15_gram1579_run8 : Option (Grid 11) := box17503_15_gram1579_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1579_run8_eq : (box17503_15_gram1579_run0.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a940a92091849084)) = box17503_15_gram1579_run8 := by decide +kernel

private def box17503_15_gram1579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1579_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_15_gram1579_run16 : Option (Grid 11) := box17503_15_gram1579_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1579_run16_eq : (box17503_15_gram1579_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_15_gram1579_run16 := by decide +kernel

private theorem box17503_15_gram1579_run : box17503_15_gram1578_left.bind (run row17503Orientation.signs 20 0x21a721977296927691a4976297a192a1a940a92091849084905284a192a172a140a1a981a08121a0) = box17503_15_gram1579_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a721977296927691a4976297a192a1a940a92091849084905284a192a172a140a1a981a08121a0 box17503_15_gram1579_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a721977296927691a4976297a192a1a940a92091849084 box17503_15_gram1579_run8_eq (box17503_15_gram1579_run16_eq))

def box17503_15_gram1579 : Tree 11 := .close 20 0x21a721977296927691a4976297a192a1a940a92091849084905284a192a172a140a1a981a08121a0
private theorem box17503_15_gram1579_checked : box17503_15_gram1579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1578_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1579_run (by decide +kernel)

private def box17503_15_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1578_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a94384a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram1580_run0 : Option (Grid 11) := box17503_15_gram1580_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1580_run0_eq : (box17503_15_gram1578_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a94384a140a1a981a381a081)) = box17503_15_gram1580_run0 := by decide +kernel

private def box17503_15_gram1580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1580_run0.bind (run row17503Orientation.signs 4 0x8410409890a29052))).map Grid.toRows)
private def box17503_15_gram1580_run8 : Option (Grid 11) := box17503_15_gram1580_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1580_run8_eq : (box17503_15_gram1580_run0.bind (run row17503Orientation.signs 4 0x8410409890a29052)) = box17503_15_gram1580_run8 := by decide +kernel

private theorem box17503_15_gram1580_run : box17503_15_gram1578_right.bind (run row17503Orientation.signs 12 0x8410409890a2905292a121a0a94384a140a1a981a381a081) = box17503_15_gram1580_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8410409890a2905292a121a0a94384a140a1a981a381a081 box17503_15_gram1580_run0_eq (box17503_15_gram1580_run8_eq)

def box17503_15_gram1580 : Tree 11 := .close 12 0x8410409890a2905292a121a0a94384a140a1a981a381a081
private theorem box17503_15_gram1580_checked : box17503_15_gram1580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1578_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1580_run (by decide +kernel)

def box17503_15_gram1578 : Tree 11 := .split 17 0xa28582a0a28582a0a285954354a19381438182a053a851a850a8918484a1a0818031 1 10 (121284412105608) box17503_15_gram1579 box17503_15_gram1580
private theorem box17503_15_gram1578_checked : box17503_15_gram1578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1577_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1578_run box17503_15_gram1578_left_eq box17503_15_gram1578_right_eq box17503_15_gram1579_checked box17503_15_gram1580_checked

private def box17503_15_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1577_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a251a94191a851a8a0818031))).map Grid.toRows)
private def box17503_15_gram1581_run0 : Option (Grid 11) := box17503_15_gram1581_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1581_run0_eq : (box17503_15_gram1577_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a251a94191a851a8a0818031)) = box17503_15_gram1581_run0 := by decide +kernel

private def box17503_15_gram1581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1581_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1581_run8 : Option (Grid 11) := box17503_15_gram1581_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1581_run8_eq : (box17503_15_gram1581_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram1581_run8 := by decide +kernel

private theorem box17503_15_gram1581_run : box17503_15_gram1577_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a25121a0a251a94191a851a8a0818031) = box17503_15_gram1581_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a25121a0a251a94191a851a8a0818031 box17503_15_gram1581_run0_eq (box17503_15_gram1581_run8_eq)

private def box17503_15_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1581_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1581_left : Option (Grid 11) := box17503_15_gram1581_leftRows.map Grid.ofRows
private theorem box17503_15_gram1581_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1581_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1581_left := by decide +kernel

private def box17503_15_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1581_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1581_right : Option (Grid 11) := box17503_15_gram1581_rightRows.map Grid.ofRows
private theorem box17503_15_gram1581_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1581_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1581_right := by decide +kernel

private def box17503_15_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1581_left.bind (run row17503Orientation.signs 8 0x905292a1a943954321a093a8a285a943504375a154a19381438182a053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1582_run0 : Option (Grid 11) := box17503_15_gram1582_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1582_run0_eq : (box17503_15_gram1581_left.bind (run row17503Orientation.signs 8 0x905292a1a943954321a093a8a285a943504375a154a19381438182a053a851a850a8918484a140a1a381a081)) = box17503_15_gram1582_run0 := by decide +kernel

private def box17503_15_gram1582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1582_run0.bind (run row17503Orientation.signs 8 0x905292a1a943954321a093a8a285a943504375a154a19381438182a0))).map Grid.toRows)
private def box17503_15_gram1582_run8 : Option (Grid 11) := box17503_15_gram1582_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1582_run8_eq : (box17503_15_gram1582_run0.bind (run row17503Orientation.signs 8 0x905292a1a943954321a093a8a285a943504375a154a19381438182a0)) = box17503_15_gram1582_run8 := by decide +kernel

private def box17503_15_gram1582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1582_run8.bind (run row17503Orientation.signs 6 0x905292a1a943954321a093a8))).map Grid.toRows)
private def box17503_15_gram1582_run16 : Option (Grid 11) := box17503_15_gram1582_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1582_run16_eq : (box17503_15_gram1582_run8.bind (run row17503Orientation.signs 6 0x905292a1a943954321a093a8)) = box17503_15_gram1582_run16 := by decide +kernel

private theorem box17503_15_gram1582_run : box17503_15_gram1581_left.bind (run row17503Orientation.signs 22 0x905292a1a943954321a093a8a285a943504375a154a19381438182a053a851a850a8918484a140a1a381a081) = box17503_15_gram1582_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a1a943954321a093a8a285a943504375a154a19381438182a053a851a850a8918484a140a1a381a081 box17503_15_gram1582_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a943954321a093a8a285a943504375a154a19381438182a0 box17503_15_gram1582_run8_eq (box17503_15_gram1582_run16_eq))

private def box17503_15_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1582_run16 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1582_left : Option (Grid 11) := box17503_15_gram1582_leftRows.map Grid.ofRows
private theorem box17503_15_gram1582_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1582_run16 0 0 8 10 (-84448490776068) false = box17503_15_gram1582_left := by decide +kernel

private def box17503_15_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1582_run16 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1582_right : Option (Grid 11) := box17503_15_gram1582_rightRows.map Grid.ofRows
private theorem box17503_15_gram1582_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1582_run16 0 0 8 10 (-84448490776068) true = box17503_15_gram1582_right := by decide +kernel

private def box17503_15_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1582_left.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0918051a8a2859184908484a140a1a081))).map Grid.toRows)
private def box17503_15_gram1583_run0 : Option (Grid 11) := box17503_15_gram1583_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1583_run0_eq : (box17503_15_gram1582_left.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0918051a8a2859184908484a140a1a081)) = box17503_15_gram1583_run0 := by decide +kernel

private def box17503_15_gram1583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1583_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0))).map Grid.toRows)
private def box17503_15_gram1583_run8 : Option (Grid 11) := box17503_15_gram1583_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1583_run8_eq : (box17503_15_gram1583_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0)) = box17503_15_gram1583_run8 := by decide +kernel

private def box17503_15_gram1583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1583_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941a321a980324091402140421040989276))).map Grid.toRows)
private def box17503_15_gram1583_run16 : Option (Grid 11) := box17503_15_gram1583_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1583_run16_eq : (box17503_15_gram1583_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941a321a980324091402140421040989276)) = box17503_15_gram1583_run16 := by decide +kernel

private def box17503_15_gram1583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1583_run16.bind (run row17503Orientation.signs 5 0xa932a2919381a251a941))).map Grid.toRows)
private def box17503_15_gram1583_run24 : Option (Grid 11) := box17503_15_gram1583_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1583_run24_eq : (box17503_15_gram1583_run16.bind (run row17503Orientation.signs 5 0xa932a2919381a251a941)) = box17503_15_gram1583_run24 := by decide +kernel

private theorem box17503_15_gram1583_run : box17503_15_gram1582_left.bind (run row17503Orientation.signs 29 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0918051a8a2859184908484a140a1a081) = box17503_15_gram1583_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0918051a8a2859184908484a140a1a081 box17503_15_gram1583_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0 box17503_15_gram1583_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a2919381a251a941a321a980324091402140421040989276 box17503_15_gram1583_run16_eq (box17503_15_gram1583_run24_eq)))

def box17503_15_gram1583 : Tree 11 := .close 29 0xa932a2919381a251a941a321a98032409140214042104098927690a297a192a142a172514251a94121a0918051a8a2859184908484a140a1a081
private theorem box17503_15_gram1583_checked : box17503_15_gram1583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1582_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1583_run (by decide +kernel)

private def box17503_15_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1582_right.bind (run row17503Orientation.signs 8 0x80944093905292a19381a94121a0918050a89184908484a140a1a081))).map Grid.toRows)
private def box17503_15_gram1584_run0 : Option (Grid 11) := box17503_15_gram1584_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1584_run0_eq : (box17503_15_gram1582_right.bind (run row17503Orientation.signs 8 0x80944093905292a19381a94121a0918050a89184908484a140a1a081)) = box17503_15_gram1584_run0 := by decide +kernel

private def box17503_15_gram1584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1584_run0.bind (run row17503Orientation.signs 6 0x80944093905292a19381a941))).map Grid.toRows)
private def box17503_15_gram1584_run8 : Option (Grid 11) := box17503_15_gram1584_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1584_run8_eq : (box17503_15_gram1584_run0.bind (run row17503Orientation.signs 6 0x80944093905292a19381a941)) = box17503_15_gram1584_run8 := by decide +kernel

private theorem box17503_15_gram1584_run : box17503_15_gram1582_right.bind (run row17503Orientation.signs 14 0x80944093905292a19381a94121a0918050a89184908484a140a1a081) = box17503_15_gram1584_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x80944093905292a19381a94121a0918050a89184908484a140a1a081 box17503_15_gram1584_run0_eq (box17503_15_gram1584_run8_eq)

def box17503_15_gram1584 : Tree 11 := .close 14 0x80944093905292a19381a94121a0918050a89184908484a140a1a081
private theorem box17503_15_gram1584_checked : box17503_15_gram1584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1582_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1584_run (by decide +kernel)

def box17503_15_gram1582 : Tree 11 := .split 22 0x905292a1a943954321a093a8a285a943504375a154a19381438182a053a851a850a8918484a140a1a381a081 8 10 (-84448490776068) box17503_15_gram1583 box17503_15_gram1584
private theorem box17503_15_gram1582_checked : box17503_15_gram1582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1581_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1582_run box17503_15_gram1582_left_eq box17503_15_gram1582_right_eq box17503_15_gram1583_checked box17503_15_gram1584_checked

private def box17503_15_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1581_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a19381438182a053a891a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1585_run0 : Option (Grid 11) := box17503_15_gram1585_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1585_run0_eq : (box17503_15_gram1581_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a19381438182a053a891a884a1a381a081)) = box17503_15_gram1585_run0 := by decide +kernel

private def box17503_15_gram1585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1585_run0.bind (run row17503Orientation.signs 6 0x93a8a94393a8a943954354a1))).map Grid.toRows)
private def box17503_15_gram1585_run8 : Option (Grid 11) := box17503_15_gram1585_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1585_run8_eq : (box17503_15_gram1585_run0.bind (run row17503Orientation.signs 6 0x93a8a94393a8a943954354a1)) = box17503_15_gram1585_run8 := by decide +kernel

private theorem box17503_15_gram1585_run : box17503_15_gram1581_right.bind (run row17503Orientation.signs 14 0x93a8a94393a8a943954354a19381438182a053a891a884a1a381a081) = box17503_15_gram1585_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a94393a8a943954354a19381438182a053a891a884a1a381a081 box17503_15_gram1585_run0_eq (box17503_15_gram1585_run8_eq)

private def box17503_15_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1585_run8 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1585_left : Option (Grid 11) := box17503_15_gram1585_leftRows.map Grid.ofRows
private theorem box17503_15_gram1585_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1585_run8 0 0 8 10 (-84448490776068) false = box17503_15_gram1585_left := by decide +kernel

private def box17503_15_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1585_run8 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1585_right : Option (Grid 11) := box17503_15_gram1585_rightRows.map Grid.ofRows
private theorem box17503_15_gram1585_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1585_run8 0 0 8 10 (-84448490776068) true = box17503_15_gram1585_right := by decide +kernel

private def box17503_15_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1585_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8a28591849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1586_run0 : Option (Grid 11) := box17503_15_gram1586_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1586_run0_eq : (box17503_15_gram1585_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8a28591849084a94384a140a1a381a081)) = box17503_15_gram1586_run0 := by decide +kernel

private def box17503_15_gram1586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1586_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1586_run8 : Option (Grid 11) := box17503_15_gram1586_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1586_run8_eq : (box17503_15_gram1586_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8)) = box17503_15_gram1586_run8 := by decide +kernel

private def box17503_15_gram1586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1586_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a091809052))).map Grid.toRows)
private def box17503_15_gram1586_run16 : Option (Grid 11) := box17503_15_gram1586_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1586_run16_eq : (box17503_15_gram1586_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a091809052)) = box17503_15_gram1586_run16 := by decide +kernel

private def box17503_15_gram1586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1586_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a941))).map Grid.toRows)
private def box17503_15_gram1586_run24 : Option (Grid 11) := box17503_15_gram1586_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1586_run24_eq : (box17503_15_gram1586_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a984a3849184849090a2a251a941)) = box17503_15_gram1586_run24 := by decide +kernel

private def box17503_15_gram1586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1586_run24.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_15_gram1586_run32 : Option (Grid 11) := box17503_15_gram1586_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1586_run32_eq : (box17503_15_gram1586_run24.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_15_gram1586_run32 := by decide +kernel

private theorem box17503_15_gram1586_run : box17503_15_gram1585_left.bind (run row17503Orientation.signs 35 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8a28591849084a94384a140a1a381a081) = box17503_15_gram1586_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8a28591849084a94384a140a1a381a081 box17503_15_gram1586_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8 box17503_15_gram1586_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a091809052 box17503_15_gram1586_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a984a3849184849090a2a251a941 box17503_15_gram1586_run24_eq (box17503_15_gram1586_run32_eq))))

def box17503_15_gram1586 : Tree 11 := .close 35 0x321032a921a993a8a984a3849184849090a2a251a9419180905292a1a941502121a09180905292a1a251502121a095a891a851a850a8a28591849084a94384a140a1a381a081
private theorem box17503_15_gram1586_checked : box17503_15_gram1586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1585_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1586_run (by decide +kernel)

private def box17503_15_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1585_right.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a28591849084a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1587_run0 : Option (Grid 11) := box17503_15_gram1587_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1587_run0_eq : (box17503_15_gram1585_right.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a28591849084a94384a140a1a381a08182a0)) = box17503_15_gram1587_run0 := by decide +kernel

private def box17503_15_gram1587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1587_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a285))).map Grid.toRows)
private def box17503_15_gram1587_run8 : Option (Grid 11) := box17503_15_gram1587_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1587_run8_eq : (box17503_15_gram1587_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a285)) = box17503_15_gram1587_run8 := by decide +kernel

private def box17503_15_gram1587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1587_run8.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2))).map Grid.toRows)
private def box17503_15_gram1587_run16 : Option (Grid 11) := box17503_15_gram1587_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1587_run16_eq : (box17503_15_gram1587_run8.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2)) = box17503_15_gram1587_run16 := by decide +kernel

private def box17503_15_gram1587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1587_run16.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a041))).map Grid.toRows)
private def box17503_15_gram1587_run24 : Option (Grid 11) := box17503_15_gram1587_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1587_run24_eq : (box17503_15_gram1587_run16.bind (run row17503Orientation.signs 8 0x908490a2a092905292a190a140a1a941a041)) = box17503_15_gram1587_run24 := by decide +kernel

private def box17503_15_gram1587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1587_run24.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_15_gram1587_run32 : Option (Grid 11) := box17503_15_gram1587_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1587_run32_eq : (box17503_15_gram1587_run24.bind (run row17503Orientation.signs 1 0x9084)) = box17503_15_gram1587_run32 := by decide +kernel

private theorem box17503_15_gram1587_run : box17503_15_gram1585_right.bind (run row17503Orientation.signs 33 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a28591849084a94384a140a1a381a08182a0) = box17503_15_gram1587_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a28591849084a94384a140a1a381a08182a0 box17503_15_gram1587_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a285 box17503_15_gram1587_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2 box17503_15_gram1587_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a2a092905292a190a140a1a941a041 box17503_15_gram1587_run24_eq (box17503_15_gram1587_run32_eq))))

def box17503_15_gram1587 : Tree 11 := .close 33 0x908490a2a092905292a190a140a1a941a04121a08490a980918095a84098a28590a2905292a1a25182a021a051a850a8a28591849084a94384a140a1a381a08182a0
private theorem box17503_15_gram1587_checked : box17503_15_gram1587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1585_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1587_run (by decide +kernel)

def box17503_15_gram1585 : Tree 11 := .split 14 0x93a8a94393a8a943954354a19381438182a053a891a884a1a381a081 8 10 (-84448490776068) box17503_15_gram1586 box17503_15_gram1587
private theorem box17503_15_gram1585_checked : box17503_15_gram1585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1581_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1585_run box17503_15_gram1585_left_eq box17503_15_gram1585_right_eq box17503_15_gram1586_checked box17503_15_gram1587_checked

def box17503_15_gram1581 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a25121a0a251a94191a851a8a0818031 1 10 (121284412105608) box17503_15_gram1582 box17503_15_gram1585
private theorem box17503_15_gram1581_checked : box17503_15_gram1581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1577_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1581_run box17503_15_gram1581_left_eq box17503_15_gram1581_right_eq box17503_15_gram1582_checked box17503_15_gram1585_checked

def box17503_15_gram1577 : Tree 11 := .split 6 0x90319381a251a03191a851a8 1 8 (165292165390749) box17503_15_gram1578 box17503_15_gram1581
private theorem box17503_15_gram1577_checked : box17503_15_gram1577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1563_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1577_run box17503_15_gram1577_left_eq box17503_15_gram1577_right_eq box17503_15_gram1578_checked box17503_15_gram1581_checked

def box17503_15_gram1563 : Tree 11 := .split 2 0x91a451a4 8 10 (-90587810997658) box17503_15_gram1564 box17503_15_gram1577
theorem box17503_15_gram1563_checked : box17503_15_gram1563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1549_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1563_run box17503_15_gram1563_left_eq box17503_15_gram1563_right_eq box17503_15_gram1564_checked box17503_15_gram1577_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
