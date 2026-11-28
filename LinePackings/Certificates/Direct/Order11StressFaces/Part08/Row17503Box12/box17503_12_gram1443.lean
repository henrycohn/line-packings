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
private theorem box17503_12_gram1443_run : box17503_12_gram1442_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1442_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1442_left

private def box17503_12_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1442_left 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1443_left : Option (Grid 11) := box17503_12_gram1443_leftRows.map Grid.ofRows
private theorem box17503_12_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1442_left 0 0 8 10 (-87961694398549) false = box17503_12_gram1443_left := by decide +kernel

private def box17503_12_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1442_left 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1443_right : Option (Grid 11) := box17503_12_gram1443_rightRows.map Grid.ofRows
private theorem box17503_12_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1442_left 0 0 8 10 (-87961694398549) true = box17503_12_gram1443_right := by decide +kernel

private def box17503_12_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1443_left.bind (run row17503Orientation.signs 6 0x9031938175a891a887a1a981))).map Grid.toRows)
private def box17503_12_gram1444_run0 : Option (Grid 11) := box17503_12_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1444_run0_eq : (box17503_12_gram1443_left.bind (run row17503Orientation.signs 6 0x9031938175a891a887a1a981)) = box17503_12_gram1444_run0 := by decide +kernel

private theorem box17503_12_gram1444_run : box17503_12_gram1443_left.bind (run row17503Orientation.signs 6 0x9031938175a891a887a1a981) = box17503_12_gram1444_run0 :=
  box17503_12_gram1444_run0_eq

private def box17503_12_gram1444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1444_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1444_left : Option (Grid 11) := box17503_12_gram1444_leftRows.map Grid.ofRows
private theorem box17503_12_gram1444_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1444_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1444_left := by decide +kernel

private def box17503_12_gram1444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1444_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1444_right : Option (Grid 11) := box17503_12_gram1444_rightRows.map Grid.ofRows
private theorem box17503_12_gram1444_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1444_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1444_right := by decide +kernel

private def box17503_12_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1444_left.bind (run row17503Orientation.signs 8 0xa285425182a0a28582a07453954375a154a14381a25153a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1445_run0 : Option (Grid 11) := box17503_12_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1445_run0_eq : (box17503_12_gram1444_left.bind (run row17503Orientation.signs 8 0xa285425182a0a28582a07453954375a154a14381a25153a851a884a1a3819381a0818031)) = box17503_12_gram1445_run0 := by decide +kernel

private def box17503_12_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1445_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a28582a07453954375a154a14381))).map Grid.toRows)
private def box17503_12_gram1445_run8 : Option (Grid 11) := box17503_12_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1445_run8_eq : (box17503_12_gram1445_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a28582a07453954375a154a14381)) = box17503_12_gram1445_run8 := by decide +kernel

private def box17503_12_gram1445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1445_run8.bind (run row17503Orientation.signs 2 0xa2854251))).map Grid.toRows)
private def box17503_12_gram1445_run16 : Option (Grid 11) := box17503_12_gram1445_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1445_run16_eq : (box17503_12_gram1445_run8.bind (run row17503Orientation.signs 2 0xa2854251)) = box17503_12_gram1445_run16 := by decide +kernel

private theorem box17503_12_gram1445_run : box17503_12_gram1444_left.bind (run row17503Orientation.signs 18 0xa285425182a0a28582a07453954375a154a14381a25153a851a884a1a3819381a0818031) = box17503_12_gram1445_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa285425182a0a28582a07453954375a154a14381a25153a851a884a1a3819381a0818031 box17503_12_gram1445_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa285425182a0a28582a07453954375a154a14381 box17503_12_gram1445_run8_eq (box17503_12_gram1445_run16_eq))

private def box17503_12_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1445_run16 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1445_left : Option (Grid 11) := box17503_12_gram1445_leftRows.map Grid.ofRows
private theorem box17503_12_gram1445_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1445_run16 0 0 1 10 (131456694272336) false = box17503_12_gram1445_left := by decide +kernel

private def box17503_12_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1445_run16 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1445_right : Option (Grid 11) := box17503_12_gram1445_rightRows.map Grid.ofRows
private theorem box17503_12_gram1445_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1445_run16 0 0 1 10 (131456694272336) true = box17503_12_gram1445_right := by decide +kernel

private def box17503_12_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1445_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1446_run0 : Option (Grid 11) := box17503_12_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1446_run0_eq : (box17503_12_gram1445_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081)) = box17503_12_gram1446_run0 := by decide +kernel

private def box17503_12_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1446_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a94393814381))).map Grid.toRows)
private def box17503_12_gram1446_run8 : Option (Grid 11) := box17503_12_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1446_run8_eq : (box17503_12_gram1446_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a94393814381)) = box17503_12_gram1446_run8 := by decide +kernel

private theorem box17503_12_gram1446_run : box17503_12_gram1445_left.bind (run row17503Orientation.signs 16 0x809490a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081) = box17503_12_gram1446_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081 box17503_12_gram1446_run0_eq (box17503_12_gram1446_run8_eq)

def box17503_12_gram1446 : Tree 11 := .close 16 0x809490a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081
private theorem box17503_12_gram1446_checked : box17503_12_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1445_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1446_run (by decide +kernel)

private def box17503_12_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1445_right.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a891a487a37183a94387a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1447_run0 : Option (Grid 11) := box17503_12_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1447_run0_eq : (box17503_12_gram1445_right.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a891a487a37183a94387a140a1a381a081)) = box17503_12_gram1447_run0 := by decide +kernel

private def box17503_12_gram1447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1447_run0.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a8))).map Grid.toRows)
private def box17503_12_gram1447_run8 : Option (Grid 11) := box17503_12_gram1447_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1447_run8_eq : (box17503_12_gram1447_run0.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a8)) = box17503_12_gram1447_run8 := by decide +kernel

private def box17503_12_gram1447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1447_run8.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a1))).map Grid.toRows)
private def box17503_12_gram1447_run16 : Option (Grid 11) := box17503_12_gram1447_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1447_run16_eq : (box17503_12_gram1447_run8.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a1)) = box17503_12_gram1447_run16 := by decide +kernel

private def box17503_12_gram1447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1447_run16.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251))).map Grid.toRows)
private def box17503_12_gram1447_run24 : Option (Grid 11) := box17503_12_gram1447_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1447_run24_eq : (box17503_12_gram1447_run16.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251)) = box17503_12_gram1447_run24 := by decide +kernel

private def box17503_12_gram1447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1447_run24.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a941849091803210))).map Grid.toRows)
private def box17503_12_gram1447_run32 : Option (Grid 11) := box17503_12_gram1447_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1447_run32_eq : (box17503_12_gram1447_run24.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a85198427643817251a941849091803210)) = box17503_12_gram1447_run32 := by decide +kernel

private def box17503_12_gram1447_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1447_run32.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a8))).map Grid.toRows)
private def box17503_12_gram1447_run40 : Option (Grid 11) := box17503_12_gram1447_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1447_run40_eq : (box17503_12_gram1447_run32.bind (run row17503Orientation.signs 8 0x321021a43254429354a13240213032a993a8)) = box17503_12_gram1447_run40 := by decide +kernel

private def box17503_12_gram1447_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1447_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram1447_run48 : Option (Grid 11) := box17503_12_gram1447_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1447_run48_eq : (box17503_12_gram1447_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram1447_run48 := by decide +kernel

private theorem box17503_12_gram1447_run : box17503_12_gram1445_right.bind (run row17503Orientation.signs 49 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a891a487a37183a94387a140a1a381a081) = box17503_12_gram1447_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a891a487a37183a94387a140a1a381a081 box17503_12_gram1447_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a8 box17503_12_gram1447_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a1 box17503_12_gram1447_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251 box17503_12_gram1447_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43254429354a13240213032a993a85198427643817251a941849091803210 box17503_12_gram1447_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43254429354a13240213032a993a8 box17503_12_gram1447_run40_eq (box17503_12_gram1447_run48_eq))))))

def box17503_12_gram1447 : Tree 11 := .close 49 0x321021a43254429354a13240213032a993a85198427643817251a94184909180321064a972969762905275a174a192a17251a94121a091807296a2857183905275a192a1908182a021a053a891a851a850a891a487a37183a94387a140a1a381a081
private theorem box17503_12_gram1447_checked : box17503_12_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1445_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1447_run (by decide +kernel)

def box17503_12_gram1445 : Tree 11 := .split 18 0xa285425182a0a28582a07453954375a154a14381a25153a851a884a1a3819381a0818031 1 10 (131456694272336) box17503_12_gram1446 box17503_12_gram1447
private theorem box17503_12_gram1445_checked : box17503_12_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1444_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1445_run box17503_12_gram1445_left_eq box17503_12_gram1445_right_eq box17503_12_gram1446_checked box17503_12_gram1447_checked

private def box17503_12_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1444_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8a3819381438184318031))).map Grid.toRows)
private def box17503_12_gram1448_run0 : Option (Grid 11) := box17503_12_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1448_run0_eq : (box17503_12_gram1444_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8a3819381438184318031)) = box17503_12_gram1448_run0 := by decide +kernel

private def box17503_12_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1448_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_12_gram1448_run8 : Option (Grid 11) := box17503_12_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1448_run8_eq : (box17503_12_gram1448_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_12_gram1448_run8 := by decide +kernel

private theorem box17503_12_gram1448_run : box17503_12_gram1444_right.bind (run row17503Orientation.signs 9 0x954354a153a851a8a3819381438184318031) = box17503_12_gram1448_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a153a851a8a3819381438184318031 box17503_12_gram1448_run0_eq (box17503_12_gram1448_run8_eq)

private def box17503_12_gram1448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1448_run8 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1448_left : Option (Grid 11) := box17503_12_gram1448_leftRows.map Grid.ofRows
private theorem box17503_12_gram1448_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1448_run8 0 0 1 10 (131456694272336) false = box17503_12_gram1448_left := by decide +kernel

private def box17503_12_gram1448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1448_run8 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1448_right : Option (Grid 11) := box17503_12_gram1448_rightRows.map Grid.ofRows
private theorem box17503_12_gram1448_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1448_run8 0 0 1 10 (131456694272336) true = box17503_12_gram1448_right := by decide +kernel

private def box17503_12_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1448_left.bind (run row17503Orientation.signs 8 0xa25121a04381a25151a884a1a081a031))).map Grid.toRows)
private def box17503_12_gram1449_run0 : Option (Grid 11) := box17503_12_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1449_run0_eq : (box17503_12_gram1448_left.bind (run row17503Orientation.signs 8 0xa25121a04381a25151a884a1a081a031)) = box17503_12_gram1449_run0 := by decide +kernel

private theorem box17503_12_gram1449_run : box17503_12_gram1448_left.bind (run row17503Orientation.signs 8 0xa25121a04381a25151a884a1a081a031) = box17503_12_gram1449_run0 :=
  box17503_12_gram1449_run0_eq

private def box17503_12_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1449_run0 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram1449_left : Option (Grid 11) := box17503_12_gram1449_leftRows.map Grid.ofRows
private theorem box17503_12_gram1449_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1449_run0 0 0 8 10 (-94175265809090) false = box17503_12_gram1449_left := by decide +kernel

private def box17503_12_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1449_run0 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram1449_right : Option (Grid 11) := box17503_12_gram1449_rightRows.map Grid.ofRows
private theorem box17503_12_gram1449_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1449_run0 0 0 8 10 (-94175265809090) true = box17503_12_gram1449_right := by decide +kernel

private def box17503_12_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1449_left.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a891a851a850a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1450_run0 : Option (Grid 11) := box17503_12_gram1450_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1450_run0_eq : (box17503_12_gram1449_left.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a891a851a850a8718387a184a1a381a081)) = box17503_12_gram1450_run0 := by decide +kernel

private def box17503_12_gram1450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1450_run0.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a8))).map Grid.toRows)
private def box17503_12_gram1450_run8 : Option (Grid 11) := box17503_12_gram1450_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1450_run8_eq : (box17503_12_gram1450_run0.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a8)) = box17503_12_gram1450_run8 := by decide +kernel

private def box17503_12_gram1450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1450_run8.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130))).map Grid.toRows)
private def box17503_12_gram1450_run16 : Option (Grid 11) := box17503_12_gram1450_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1450_run16_eq : (box17503_12_gram1450_run8.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130)) = box17503_12_gram1450_run16 := by decide +kernel

private def box17503_12_gram1450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1450_run16.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120))).map Grid.toRows)
private def box17503_12_gram1450_run24 : Option (Grid 11) := box17503_12_gram1450_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1450_run24_eq : (box17503_12_gram1450_run16.bind (run row17503Orientation.signs 8 0x2176619464536372438172617251652121306120)) = box17503_12_gram1450_run24 := by decide +kernel

private def box17503_12_gram1450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1450_run24.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_12_gram1450_run32 : Option (Grid 11) := box17503_12_gram1450_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1450_run32_eq : (box17503_12_gram1450_run24.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_12_gram1450_run32 := by decide +kernel

private theorem box17503_12_gram1450_run : box17503_12_gram1449_left.bind (run row17503Orientation.signs 34 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a891a851a850a8718387a184a1a381a081) = box17503_12_gram1450_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a891a851a850a8718387a184a1a381a081 box17503_12_gram1450_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a8 box17503_12_gram1450_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130 box17503_12_gram1450_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619464536372438172617251652121306120 box17503_12_gram1450_run24_eq (box17503_12_gram1450_run32_eq))))

def box17503_12_gram1450 : Tree 11 := .close 34 0x2176619464536372438172617251652121306120729661946592605292a1a25132512130321064a975a154a13251a94121a053a891a851a850a8718387a184a1a381a081
private theorem box17503_12_gram1450_checked : box17503_12_gram1450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1449_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1450_run (by decide +kernel)

private def box17503_12_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1449_right.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a8908487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1451_run0 : Option (Grid 11) := box17503_12_gram1451_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run0_eq : (box17503_12_gram1449_right.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a8908487a3a94384a140a1a381a081a25121a0)) = box17503_12_gram1451_run0 := by decide +kernel

private def box17503_12_gram1451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1451_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a89084))).map Grid.toRows)
private def box17503_12_gram1451_run8 : Option (Grid 11) := box17503_12_gram1451_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run8_eq : (box17503_12_gram1451_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a89084)) = box17503_12_gram1451_run8 := by decide +kernel

private def box17503_12_gram1451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1451_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a2513251))).map Grid.toRows)
private def box17503_12_gram1451_run16 : Option (Grid 11) := box17503_12_gram1451_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run16_eq : (box17503_12_gram1451_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a2513251)) = box17503_12_gram1451_run16 := by decide +kernel

private def box17503_12_gram1451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1451_run16.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8))).map Grid.toRows)
private def box17503_12_gram1451_run24 : Option (Grid 11) := box17503_12_gram1451_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run24_eq : (box17503_12_gram1451_run16.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8)) = box17503_12_gram1451_run24 := by decide +kernel

private def box17503_12_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1451_run24.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a1))).map Grid.toRows)
private def box17503_12_gram1451_run32 : Option (Grid 11) := box17503_12_gram1451_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run32_eq : (box17503_12_gram1451_run24.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a1)) = box17503_12_gram1451_run32 := by decide +kernel

private def box17503_12_gram1451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1451_run32.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a5))).map Grid.toRows)
private def box17503_12_gram1451_run40 : Option (Grid 11) := box17503_12_gram1451_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run40_eq : (box17503_12_gram1451_run32.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a5)) = box17503_12_gram1451_run40 := by decide +kernel

private def box17503_12_gram1451_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1451_run40.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251))).map Grid.toRows)
private def box17503_12_gram1451_run48 : Option (Grid 11) := box17503_12_gram1451_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run48_eq : (box17503_12_gram1451_run40.bind (run row17503Orientation.signs 8 0x21766194718391a2615287a16451a2517251)) = box17503_12_gram1451_run48 := by decide +kernel

private def box17503_12_gram1451_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1451_run48.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_12_gram1451_run56 : Option (Grid 11) := box17503_12_gram1451_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1451_run56_eq : (box17503_12_gram1451_run48.bind (run row17503Orientation.signs 1 0x2176)) = box17503_12_gram1451_run56 := by decide +kernel

private theorem box17503_12_gram1451_run : box17503_12_gram1449_right.bind (run row17503Orientation.signs 57 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a8908487a3a94384a140a1a381a081a25121a0) = box17503_12_gram1451_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a8908487a3a94384a140a1a381a081a25121a0 box17503_12_gram1451_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a89084 box17503_12_gram1451_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a2513251 box17503_12_gram1451_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8 box17503_12_gram1451_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a1 box17503_12_gram1451_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a5 box17503_12_gram1451_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194718391a2615287a16451a2517251 box17503_12_gram1451_run48_eq (box17503_12_gram1451_run56_eq)))))))

def box17503_12_gram1451 : Tree 11 := .close 57 0x21766194718391a2615287a16451a2517251a9416521918021306120321032a882a582956194718365929052605287a175a192a1a251502191802130321064a995a8a9435043905254a192a14381a251325121a095a893a853a891a851a850a8908487a3a94384a140a1a381a081a25121a0
private theorem box17503_12_gram1451_checked : box17503_12_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1449_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1451_run (by decide +kernel)

def box17503_12_gram1449 : Tree 11 := .split 8 0xa25121a04381a25151a884a1a081a031 8 10 (-94175265809090) box17503_12_gram1450 box17503_12_gram1451
private theorem box17503_12_gram1449_checked : box17503_12_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1448_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1449_run box17503_12_gram1449_left_eq box17503_12_gram1449_right_eq box17503_12_gram1450_checked box17503_12_gram1451_checked

private def box17503_12_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1448_right.bind (run row17503Orientation.signs 8 0x4081a251a94191a851a891a4718387a184a1))).map Grid.toRows)
private def box17503_12_gram1452_run0 : Option (Grid 11) := box17503_12_gram1452_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1452_run0_eq : (box17503_12_gram1448_right.bind (run row17503Orientation.signs 8 0x4081a251a94191a851a891a4718387a184a1)) = box17503_12_gram1452_run0 := by decide +kernel

private def box17503_12_gram1452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1452_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_12_gram1452_run8 : Option (Grid 11) := box17503_12_gram1452_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1452_run8_eq : (box17503_12_gram1452_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_12_gram1452_run8 := by decide +kernel

private theorem box17503_12_gram1452_run : box17503_12_gram1448_right.bind (run row17503Orientation.signs 9 0x4081a251a94191a851a891a4718387a184a1) = box17503_12_gram1452_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4081a251a94191a851a891a4718387a184a1 box17503_12_gram1452_run0_eq (box17503_12_gram1452_run8_eq)

private def box17503_12_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1452_run8 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram1452_left : Option (Grid 11) := box17503_12_gram1452_leftRows.map Grid.ofRows
private theorem box17503_12_gram1452_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1452_run8 0 0 8 10 (-94175265809090) false = box17503_12_gram1452_left := by decide +kernel

private def box17503_12_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1452_run8 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram1452_right : Option (Grid 11) := box17503_12_gram1452_rightRows.map Grid.ofRows
private theorem box17503_12_gram1452_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1452_run8 0 0 8 10 (-94175265809090) true = box17503_12_gram1452_right := by decide +kernel

private def box17503_12_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1452_left.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a851a886a7718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1453_run0 : Option (Grid 11) := box17503_12_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1453_run0_eq : (box17503_12_gram1452_left.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a851a886a7718387a184a140a1a381a081)) = box17503_12_gram1453_run0 := by decide +kernel

private def box17503_12_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1453_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a8))).map Grid.toRows)
private def box17503_12_gram1453_run8 : Option (Grid 11) := box17503_12_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1453_run8_eq : (box17503_12_gram1453_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a8)) = box17503_12_gram1453_run8 := by decide +kernel

private def box17503_12_gram1453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1453_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a1))).map Grid.toRows)
private def box17503_12_gram1453_run16 : Option (Grid 11) := box17503_12_gram1453_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1453_run16_eq : (box17503_12_gram1453_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a1)) = box17503_12_gram1453_run16 := by decide +kernel

private def box17503_12_gram1453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1453_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a1))).map Grid.toRows)
private def box17503_12_gram1453_run24 : Option (Grid 11) := box17503_12_gram1453_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1453_run24_eq : (box17503_12_gram1453_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a1)) = box17503_12_gram1453_run24 := by decide +kernel

private def box17503_12_gram1453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1453_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a2517251))).map Grid.toRows)
private def box17503_12_gram1453_run32 : Option (Grid 11) := box17503_12_gram1453_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1453_run32_eq : (box17503_12_gram1453_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a582956194615292a16571a2517251)) = box17503_12_gram1453_run32 := by decide +kernel

private def box17503_12_gram1453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1453_run32.bind (run row17503Orientation.signs 3 0x321032a82176))).map Grid.toRows)
private def box17503_12_gram1453_run40 : Option (Grid 11) := box17503_12_gram1453_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1453_run40_eq : (box17503_12_gram1453_run32.bind (run row17503Orientation.signs 3 0x321032a82176)) = box17503_12_gram1453_run40 := by decide +kernel

private theorem box17503_12_gram1453_run : box17503_12_gram1452_left.bind (run row17503Orientation.signs 43 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a851a886a7718387a184a140a1a381a081) = box17503_12_gram1453_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a851a886a7718387a184a140a1a381a081 box17503_12_gram1453_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a8 box17503_12_gram1453_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a1 box17503_12_gram1453_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a1 box17503_12_gram1453_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a8217682a582956194615292a16571a2517251 box17503_12_gram1453_run32_eq (box17503_12_gram1453_run40_eq)))))

def box17503_12_gram1453 : Tree 11 := .close 43 0x321032a8217682a582956194615292a16571a251725164802130321032a88295605275a192a16571a251215095a851986194504375a154a14381a94164a995a853a891a861a851a886a7718387a184a140a1a381a081
private theorem box17503_12_gram1453_checked : box17503_12_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1452_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1453_run (by decide +kernel)

private def box17503_12_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1452_right.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a095a893a853a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1454_run0 : Option (Grid 11) := box17503_12_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run0_eq : (box17503_12_gram1452_right.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a095a893a853a851a884a140a1a381a081)) = box17503_12_gram1454_run0 := by decide +kernel

private def box17503_12_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1454_run0.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a0))).map Grid.toRows)
private def box17503_12_gram1454_run8 : Option (Grid 11) := box17503_12_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run8_eq : (box17503_12_gram1454_run0.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a0)) = box17503_12_gram1454_run8 := by decide +kernel

private def box17503_12_gram1454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1454_run8.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943))).map Grid.toRows)
private def box17503_12_gram1454_run16 : Option (Grid 11) := box17503_12_gram1454_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run16_eq : (box17503_12_gram1454_run8.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943)) = box17503_12_gram1454_run16 := by decide +kernel

private def box17503_12_gram1454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1454_run16.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130))).map Grid.toRows)
private def box17503_12_gram1454_run24 : Option (Grid 11) := box17503_12_gram1454_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run24_eq : (box17503_12_gram1454_run16.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130)) = box17503_12_gram1454_run24 := by decide +kernel

private def box17503_12_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1454_run24.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a5))).map Grid.toRows)
private def box17503_12_gram1454_run32 : Option (Grid 11) := box17503_12_gram1454_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run32_eq : (box17503_12_gram1454_run24.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a5)) = box17503_12_gram1454_run32 := by decide +kernel

private def box17503_12_gram1454_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1454_run32.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021))).map Grid.toRows)
private def box17503_12_gram1454_run40 : Option (Grid 11) := box17503_12_gram1454_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run40_eq : (box17503_12_gram1454_run32.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021)) = box17503_12_gram1454_run40 := by decide +kernel

private def box17503_12_gram1454_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1454_run40.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a271))).map Grid.toRows)
private def box17503_12_gram1454_run48 : Option (Grid 11) := box17503_12_gram1454_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run48_eq : (box17503_12_gram1454_run40.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a142a190816571a271)) = box17503_12_gram1454_run48 := by decide +kernel

private def box17503_12_gram1454_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1454_run48.bind (run row17503Orientation.signs 4 0x8064409386926092))).map Grid.toRows)
private def box17503_12_gram1454_run56 : Option (Grid 11) := box17503_12_gram1454_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1454_run56_eq : (box17503_12_gram1454_run48.bind (run row17503Orientation.signs 4 0x8064409386926092)) = box17503_12_gram1454_run56 := by decide +kernel

private theorem box17503_12_gram1454_run : box17503_12_gram1452_right.bind (run row17503Orientation.signs 60 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a095a893a853a851a884a140a1a381a081) = box17503_12_gram1454_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a095a893a853a851a884a140a1a381a081 box17503_12_gram1454_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a0 box17503_12_gram1454_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943 box17503_12_gram1454_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130 box17503_12_gram1454_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a5 box17503_12_gram1454_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021 box17503_12_gram1454_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x806440938692609264529052605292a142a190816571a271 box17503_12_gram1454_run48_eq (box17503_12_gram1454_run56_eq)))))))

def box17503_12_gram1454 : Tree 11 := .close 60 0x806440938692609264529052605292a142a190816571a2717261a25172514251a941823165215021918021306120321093a832a8429682a58295619471839052605292a1a2512130321064a995a832a887a582a58295a943504375a154a192a143819081a25121a095a893a853a851a884a140a1a381a081
private theorem box17503_12_gram1454_checked : box17503_12_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1452_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1454_run (by decide +kernel)

def box17503_12_gram1452 : Tree 11 := .split 9 0x4081a251a94191a851a891a4718387a184a1 8 10 (-94175265809090) box17503_12_gram1453 box17503_12_gram1454
private theorem box17503_12_gram1452_checked : box17503_12_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1448_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1452_run box17503_12_gram1452_left_eq box17503_12_gram1452_right_eq box17503_12_gram1453_checked box17503_12_gram1454_checked

def box17503_12_gram1448 : Tree 11 := .split 9 0x954354a153a851a8a3819381438184318031 1 10 (131456694272336) box17503_12_gram1449 box17503_12_gram1452
private theorem box17503_12_gram1448_checked : box17503_12_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1444_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1448_run box17503_12_gram1448_left_eq box17503_12_gram1448_right_eq box17503_12_gram1449_checked box17503_12_gram1452_checked

def box17503_12_gram1444 : Tree 11 := .split 6 0x9031938175a891a887a1a981 1 8 (163608991697155) box17503_12_gram1445 box17503_12_gram1448
private theorem box17503_12_gram1444_checked : box17503_12_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1443_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1444_run box17503_12_gram1444_left_eq box17503_12_gram1444_right_eq box17503_12_gram1445_checked box17503_12_gram1448_checked

private def box17503_12_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1443_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_12_gram1455_run0 : Option (Grid 11) := box17503_12_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1455_run0_eq : (box17503_12_gram1443_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_12_gram1455_run0 := by decide +kernel

private theorem box17503_12_gram1455_run : box17503_12_gram1443_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_12_gram1455_run0 :=
  box17503_12_gram1455_run0_eq

private def box17503_12_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1455_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1455_left : Option (Grid 11) := box17503_12_gram1455_leftRows.map Grid.ofRows
private theorem box17503_12_gram1455_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1455_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1455_left := by decide +kernel

private def box17503_12_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1455_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1455_right : Option (Grid 11) := box17503_12_gram1455_rightRows.map Grid.ofRows
private theorem box17503_12_gram1455_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1455_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1455_right := by decide +kernel

private def box17503_12_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1455_left.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081a25153a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1456_run0 : Option (Grid 11) := box17503_12_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1456_run0_eq : (box17503_12_gram1455_left.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081a25153a851a850a884a1a381a0818031)) = box17503_12_gram1456_run0 := by decide +kernel

private def box17503_12_gram1456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1456_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_12_gram1456_run8 : Option (Grid 11) := box17503_12_gram1456_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1456_run8_eq : (box17503_12_gram1456_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081)) = box17503_12_gram1456_run8 := by decide +kernel

private def box17503_12_gram1456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1456_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a8))).map Grid.toRows)
private def box17503_12_gram1456_run16 : Option (Grid 11) := box17503_12_gram1456_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1456_run16_eq : (box17503_12_gram1456_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a8)) = box17503_12_gram1456_run16 := by decide +kernel

private def box17503_12_gram1456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1456_run16.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0))).map Grid.toRows)
private def box17503_12_gram1456_run24 : Option (Grid 11) := box17503_12_gram1456_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1456_run24_eq : (box17503_12_gram1456_run16.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905221a0)) = box17503_12_gram1456_run24 := by decide +kernel

private theorem box17503_12_gram1456_run : box17503_12_gram1455_left.bind (run row17503Orientation.signs 32 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081a25153a851a850a884a1a381a0818031) = box17503_12_gram1456_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081a25153a851a850a884a1a381a0818031 box17503_12_gram1456_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081 box17503_12_gram1456_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a8 box17503_12_gram1456_run16_eq (box17503_12_gram1456_run24_eq)))

def box17503_12_gram1456 : Tree 11 := .close 32 0x809490a292a1a941918091a2905221a0a285928582a095a8a285a94382a093a89084a943954354a1a981938143814081a25153a851a850a884a1a381a0818031
private theorem box17503_12_gram1456_checked : box17503_12_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1455_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1456_run (by decide +kernel)

private def box17503_12_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1455_right.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0954354a193814381a25153a891a851a8a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1457_run0 : Option (Grid 11) := box17503_12_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1457_run0_eq : (box17503_12_gram1455_right.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0954354a193814381a25153a891a851a8a981a381a0818031)) = box17503_12_gram1457_run0 := by decide +kernel

private def box17503_12_gram1457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1457_run0.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0954354a193814381))).map Grid.toRows)
private def box17503_12_gram1457_run8 : Option (Grid 11) := box17503_12_gram1457_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1457_run8_eq : (box17503_12_gram1457_run0.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0954354a193814381)) = box17503_12_gram1457_run8 := by decide +kernel

private theorem box17503_12_gram1457_run : box17503_12_gram1455_right.bind (run row17503Orientation.signs 16 0xa28582a0a25121a0954354a193814381a25153a891a851a8a981a381a0818031) = box17503_12_gram1457_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a25121a0954354a193814381a25153a891a851a8a981a381a0818031 box17503_12_gram1457_run0_eq (box17503_12_gram1457_run8_eq)

private def box17503_12_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1457_run8 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1457_left : Option (Grid 11) := box17503_12_gram1457_leftRows.map Grid.ofRows
private theorem box17503_12_gram1457_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1457_run8 0 0 8 10 (-81748122988008) false = box17503_12_gram1457_left := by decide +kernel

private def box17503_12_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1457_run8 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1457_right : Option (Grid 11) := box17503_12_gram1457_rightRows.map Grid.ofRows
private theorem box17503_12_gram1457_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1457_run8 0 0 8 10 (-81748122988008) true = box17503_12_gram1457_right := by decide +kernel

private def box17503_12_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1457_left.bind (run row17503Orientation.signs 8 0x95a893a8a94393a8a285a943438182a091a851a850a8a28587a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1458_run0 : Option (Grid 11) := box17503_12_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1458_run0_eq : (box17503_12_gram1457_left.bind (run row17503Orientation.signs 8 0x95a893a8a94393a8a285a943438182a091a851a850a8a28587a184a1a381a081)) = box17503_12_gram1458_run0 := by decide +kernel

private def box17503_12_gram1458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1458_run0.bind (run row17503Orientation.signs 8 0x95a893a8a94393a8a285a943438182a0))).map Grid.toRows)
private def box17503_12_gram1458_run8 : Option (Grid 11) := box17503_12_gram1458_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1458_run8_eq : (box17503_12_gram1458_run0.bind (run row17503Orientation.signs 8 0x95a893a8a94393a8a285a943438182a0)) = box17503_12_gram1458_run8 := by decide +kernel

private theorem box17503_12_gram1458_run : box17503_12_gram1457_left.bind (run row17503Orientation.signs 16 0x95a893a8a94393a8a285a943438182a091a851a850a8a28587a184a1a381a081) = box17503_12_gram1458_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x95a893a8a94393a8a285a943438182a091a851a850a8a28587a184a1a381a081 box17503_12_gram1458_run0_eq (box17503_12_gram1458_run8_eq)

private def box17503_12_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1458_run8 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1458_left : Option (Grid 11) := box17503_12_gram1458_leftRows.map Grid.ofRows
private theorem box17503_12_gram1458_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1458_run8 0 0 1 10 (131456694272336) false = box17503_12_gram1458_left := by decide +kernel

private def box17503_12_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1458_run8 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1458_right : Option (Grid 11) := box17503_12_gram1458_rightRows.map Grid.ofRows
private theorem box17503_12_gram1458_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1458_run8 0 0 1 10 (131456694272336) true = box17503_12_gram1458_right := by decide +kernel

private def box17503_12_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1458_left.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943905284a192a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1459_run0 : Option (Grid 11) := box17503_12_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1459_run0_eq : (box17503_12_gram1458_left.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943905284a192a140a1a381a081a25121a0)) = box17503_12_gram1459_run0 := by decide +kernel

private def box17503_12_gram1459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1459_run0.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943))).map Grid.toRows)
private def box17503_12_gram1459_run8 : Option (Grid 11) := box17503_12_gram1459_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1459_run8_eq : (box17503_12_gram1459_run0.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943)) = box17503_12_gram1459_run8 := by decide +kernel

private def box17503_12_gram1459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1459_run8.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a8))).map Grid.toRows)
private def box17503_12_gram1459_run16 : Option (Grid 11) := box17503_12_gram1459_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1459_run16_eq : (box17503_12_gram1459_run8.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a8)) = box17503_12_gram1459_run16 := by decide +kernel

private def box17503_12_gram1459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1459_run16.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381))).map Grid.toRows)
private def box17503_12_gram1459_run24 : Option (Grid 11) := box17503_12_gram1459_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1459_run24_eq : (box17503_12_gram1459_run16.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381)) = box17503_12_gram1459_run24 := by decide +kernel

private def box17503_12_gram1459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1459_run24.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083))).map Grid.toRows)
private def box17503_12_gram1459_run32 : Option (Grid 11) := box17503_12_gram1459_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1459_run32_eq : (box17503_12_gram1459_run24.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083)) = box17503_12_gram1459_run32 := by decide +kernel

private def box17503_12_gram1459_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1459_run32.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a8))).map Grid.toRows)
private def box17503_12_gram1459_run40 : Option (Grid 11) := box17503_12_gram1459_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1459_run40_eq : (box17503_12_gram1459_run32.bind (run row17503Orientation.signs 8 0x1073719270929762973292a1a2517251a941918032402130321032a993a8)) = box17503_12_gram1459_run40 := by decide +kernel

private def box17503_12_gram1459_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1459_run40.bind (run row17503Orientation.signs 7 0x1073719270929762973292a1a251))).map Grid.toRows)
private def box17503_12_gram1459_run48 : Option (Grid 11) := box17503_12_gram1459_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1459_run48_eq : (box17503_12_gram1459_run40.bind (run row17503Orientation.signs 7 0x1073719270929762973292a1a251)) = box17503_12_gram1459_run48 := by decide +kernel

private theorem box17503_12_gram1459_run : box17503_12_gram1458_left.bind (run row17503Orientation.signs 55 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943905284a192a140a1a381a081a25121a0) = box17503_12_gram1459_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943905284a192a140a1a381a081a25121a0 box17503_12_gram1459_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943 box17503_12_gram1459_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a8 box17503_12_gram1459_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381 box17503_12_gram1459_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083 box17503_12_gram1459_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x1073719270929762973292a1a2517251a941918032402130321032a993a8 box17503_12_gram1459_run40_eq (box17503_12_gram1459_run48_eq))))))

def box17503_12_gram1459 : Tree 11 := .close 55 0x1073719270929762973292a1a2517251a941918032402130321032a993a842984098729692768295a28571837083a94395439762905275a154a192a14381a251725182a021a0918097a895a875a893a853a851a872969184908487a3a943905284a192a140a1a381a081a25121a0
private theorem box17503_12_gram1459_checked : box17503_12_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1458_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1459_run (by decide +kernel)

private def box17503_12_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1458_right.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4908487a3a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1460_run0 : Option (Grid 11) := box17503_12_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1460_run0_eq : (box17503_12_gram1458_right.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4908487a3a94387a184a140a1a381a081)) = box17503_12_gram1460_run0 := by decide +kernel

private def box17503_12_gram1460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1460_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4))).map Grid.toRows)
private def box17503_12_gram1460_run8 : Option (Grid 11) := box17503_12_gram1460_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1460_run8_eq : (box17503_12_gram1460_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4)) = box17503_12_gram1460_run8 := by decide +kernel

private def box17503_12_gram1460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1460_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381))).map Grid.toRows)
private def box17503_12_gram1460_run16 : Option (Grid 11) := box17503_12_gram1460_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1460_run16_eq : (box17503_12_gram1460_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381)) = box17503_12_gram1460_run16 := by decide +kernel

private def box17503_12_gram1460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1460_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a25121303210))).map Grid.toRows)
private def box17503_12_gram1460_run24 : Option (Grid 11) := box17503_12_gram1460_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1460_run24_eq : (box17503_12_gram1460_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a25121303210)) = box17503_12_gram1460_run24 := by decide +kernel

private def box17503_12_gram1460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1460_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5))).map Grid.toRows)
private def box17503_12_gram1460_run32 : Option (Grid 11) := box17503_12_gram1460_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1460_run32_eq : (box17503_12_gram1460_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28091802130321082a932a882a5)) = box17503_12_gram1460_run32 := by decide +kernel

private def box17503_12_gram1460_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1460_run32.bind (run row17503Orientation.signs 3 0xa291a2717261))).map Grid.toRows)
private def box17503_12_gram1460_run40 : Option (Grid 11) := box17503_12_gram1460_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1460_run40_eq : (box17503_12_gram1460_run32.bind (run row17503Orientation.signs 3 0xa291a2717261)) = box17503_12_gram1460_run40 := by decide +kernel

private theorem box17503_12_gram1460_run : box17503_12_gram1458_right.bind (run row17503Orientation.signs 43 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4908487a3a94387a184a140a1a381a081) = box17503_12_gram1460_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4908487a3a94387a184a140a1a381a081 box17503_12_gram1460_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4 box17503_12_gram1460_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381 box17503_12_gram1460_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a25121303210 box17503_12_gram1460_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a2717261a921a28091802130321082a932a882a5 box17503_12_gram1460_run32_eq (box17503_12_gram1460_run40_eq)))))

def box17503_12_gram1460 : Tree 11 := .close 43 0xa291a2717261a921a28091802130321082a932a882a5829561946152905292a1a2512130321064a995a832a882957183a94392a14381a25182a021a095a893a891a851a891a4908487a3a94387a184a140a1a381a081
private theorem box17503_12_gram1460_checked : box17503_12_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1458_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1460_run (by decide +kernel)

def box17503_12_gram1458 : Tree 11 := .split 16 0x95a893a8a94393a8a285a943438182a091a851a850a8a28587a184a1a381a081 1 10 (131456694272336) box17503_12_gram1459 box17503_12_gram1460
private theorem box17503_12_gram1458_checked : box17503_12_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1457_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1458_run box17503_12_gram1458_left_eq box17503_12_gram1458_right_eq box17503_12_gram1459_checked box17503_12_gram1460_checked

private def box17503_12_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1457_right.bind (run row17503Orientation.signs 8 0x90529285321095a893a8a94321a093a8a285a943438182a050a8a28584a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1461_run0 : Option (Grid 11) := box17503_12_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1461_run0_eq : (box17503_12_gram1457_right.bind (run row17503Orientation.signs 8 0x90529285321095a893a8a94321a093a8a285a943438182a050a8a28584a1a381a08182a0)) = box17503_12_gram1461_run0 := by decide +kernel

private def box17503_12_gram1461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1461_run0.bind (run row17503Orientation.signs 8 0x90529285321095a893a8a94321a093a8a285a943))).map Grid.toRows)
private def box17503_12_gram1461_run8 : Option (Grid 11) := box17503_12_gram1461_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1461_run8_eq : (box17503_12_gram1461_run0.bind (run row17503Orientation.signs 8 0x90529285321095a893a8a94321a093a8a285a943)) = box17503_12_gram1461_run8 := by decide +kernel

private def box17503_12_gram1461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1461_run8.bind (run row17503Orientation.signs 2 0x90529285))).map Grid.toRows)
private def box17503_12_gram1461_run16 : Option (Grid 11) := box17503_12_gram1461_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1461_run16_eq : (box17503_12_gram1461_run8.bind (run row17503Orientation.signs 2 0x90529285)) = box17503_12_gram1461_run16 := by decide +kernel

private theorem box17503_12_gram1461_run : box17503_12_gram1457_right.bind (run row17503Orientation.signs 18 0x90529285321095a893a8a94321a093a8a285a943438182a050a8a28584a1a381a08182a0) = box17503_12_gram1461_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90529285321095a893a8a94321a093a8a285a943438182a050a8a28584a1a381a08182a0 box17503_12_gram1461_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90529285321095a893a8a94321a093a8a285a943 box17503_12_gram1461_run8_eq (box17503_12_gram1461_run16_eq))

private def box17503_12_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1461_run16 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1461_left : Option (Grid 11) := box17503_12_gram1461_leftRows.map Grid.ofRows
private theorem box17503_12_gram1461_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1461_run16 0 0 1 10 (131456694272336) false = box17503_12_gram1461_left := by decide +kernel

private def box17503_12_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1461_run16 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1461_right : Option (Grid 11) := box17503_12_gram1461_rightRows.map Grid.ofRows
private theorem box17503_12_gram1461_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1461_run16 0 0 1 10 (131456694272336) true = box17503_12_gram1461_right := by decide +kernel

private def box17503_12_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1461_left.bind (run row17503Orientation.signs 8 0x809490a292a1a251a94121a0918051a89184908484a140a1a081))).map Grid.toRows)
private def box17503_12_gram1462_run0 : Option (Grid 11) := box17503_12_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1462_run0_eq : (box17503_12_gram1461_left.bind (run row17503Orientation.signs 8 0x809490a292a1a251a94121a0918051a89184908484a140a1a081)) = box17503_12_gram1462_run0 := by decide +kernel

private def box17503_12_gram1462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1462_run0.bind (run row17503Orientation.signs 5 0x809490a292a1a251a941))).map Grid.toRows)
private def box17503_12_gram1462_run8 : Option (Grid 11) := box17503_12_gram1462_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1462_run8_eq : (box17503_12_gram1462_run0.bind (run row17503Orientation.signs 5 0x809490a292a1a251a941)) = box17503_12_gram1462_run8 := by decide +kernel

private theorem box17503_12_gram1462_run : box17503_12_gram1461_left.bind (run row17503Orientation.signs 13 0x809490a292a1a251a94121a0918051a89184908484a140a1a081) = box17503_12_gram1462_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a292a1a251a94121a0918051a89184908484a140a1a081 box17503_12_gram1462_run0_eq (box17503_12_gram1462_run8_eq)

def box17503_12_gram1462 : Tree 11 := .close 13 0x809490a292a1a251a94121a0918051a89184908484a140a1a081
private theorem box17503_12_gram1462_checked : box17503_12_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1461_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1462_run (by decide +kernel)

private def box17503_12_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1461_right.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a1a251a9419180213032a993a851a891849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1463_run0 : Option (Grid 11) := box17503_12_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1463_run0_eq : (box17503_12_gram1461_right.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a1a251a9419180213032a993a851a891849084a94384a140a1a381a081)) = box17503_12_gram1463_run0 := by decide +kernel

private def box17503_12_gram1463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1463_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a1a251a9419180213032a993a8))).map Grid.toRows)
private def box17503_12_gram1463_run8 : Option (Grid 11) := box17503_12_gram1463_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1463_run8_eq : (box17503_12_gram1463_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a1a251a9419180213032a993a8)) = box17503_12_gram1463_run8 := by decide +kernel

private def box17503_12_gram1463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1463_run8.bind (run row17503Orientation.signs 4 0x40988094409390a2))).map Grid.toRows)
private def box17503_12_gram1463_run16 : Option (Grid 11) := box17503_12_gram1463_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1463_run16_eq : (box17503_12_gram1463_run8.bind (run row17503Orientation.signs 4 0x40988094409390a2)) = box17503_12_gram1463_run16 := by decide +kernel

private theorem box17503_12_gram1463_run : box17503_12_gram1461_right.bind (run row17503Orientation.signs 20 0x40988094409390a2905292a1a251a9419180213032a993a851a891849084a94384a140a1a381a081) = box17503_12_gram1463_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x40988094409390a2905292a1a251a9419180213032a993a851a891849084a94384a140a1a381a081 box17503_12_gram1463_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094409390a2905292a1a251a9419180213032a993a8 box17503_12_gram1463_run8_eq (box17503_12_gram1463_run16_eq))

def box17503_12_gram1463 : Tree 11 := .close 20 0x40988094409390a2905292a1a251a9419180213032a993a851a891849084a94384a140a1a381a081
private theorem box17503_12_gram1463_checked : box17503_12_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1461_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1463_run (by decide +kernel)

def box17503_12_gram1461 : Tree 11 := .split 18 0x90529285321095a893a8a94321a093a8a285a943438182a050a8a28584a1a381a08182a0 1 10 (131456694272336) box17503_12_gram1462 box17503_12_gram1463
private theorem box17503_12_gram1461_checked : box17503_12_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1457_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1461_run box17503_12_gram1461_left_eq box17503_12_gram1461_right_eq box17503_12_gram1462_checked box17503_12_gram1463_checked

def box17503_12_gram1457 : Tree 11 := .split 16 0xa28582a0a25121a0954354a193814381a25153a891a851a8a981a381a0818031 8 10 (-81748122988008) box17503_12_gram1458 box17503_12_gram1461
private theorem box17503_12_gram1457_checked : box17503_12_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1455_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1457_run box17503_12_gram1457_left_eq box17503_12_gram1457_right_eq box17503_12_gram1458_checked box17503_12_gram1461_checked

def box17503_12_gram1455 : Tree 11 := .split 3 0x9031938191a8 1 8 (163608991697155) box17503_12_gram1456 box17503_12_gram1457
private theorem box17503_12_gram1455_checked : box17503_12_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1443_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1455_run box17503_12_gram1455_left_eq box17503_12_gram1455_right_eq box17503_12_gram1456_checked box17503_12_gram1457_checked

def box17503_12_gram1443 : Tree 11 := .split 0 0x0 8 10 (-87961694398549) box17503_12_gram1444 box17503_12_gram1455
theorem box17503_12_gram1443_checked : box17503_12_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1442_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1443_run box17503_12_gram1443_left_eq box17503_12_gram1443_right_eq box17503_12_gram1444_checked box17503_12_gram1455_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
