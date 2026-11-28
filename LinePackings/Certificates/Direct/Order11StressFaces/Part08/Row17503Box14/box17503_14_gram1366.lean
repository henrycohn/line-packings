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
private theorem box17503_14_gram1366_run : box17503_14_gram1365_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1365_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1365_left

private def box17503_14_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1365_left 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram1366_left : Option (Grid 11) := box17503_14_gram1366_leftRows.map Grid.ofRows
private theorem box17503_14_gram1366_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1365_left 0 0 8 10 (-77382656350752) false = box17503_14_gram1366_left := by decide +kernel

private def box17503_14_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1365_left 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram1366_right : Option (Grid 11) := box17503_14_gram1366_rightRows.map Grid.ofRows
private theorem box17503_14_gram1366_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1365_left 0 0 8 10 (-77382656350752) true = box17503_14_gram1366_right := by decide +kernel

private theorem box17503_14_gram1367_run : box17503_14_gram1366_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1366_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1366_left

private def box17503_14_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1366_left 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1367_left : Option (Grid 11) := box17503_14_gram1367_leftRows.map Grid.ofRows
private theorem box17503_14_gram1367_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1366_left 0 0 1 8 (128795131357800) false = box17503_14_gram1367_left := by decide +kernel

private def box17503_14_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1366_left 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1367_right : Option (Grid 11) := box17503_14_gram1367_rightRows.map Grid.ofRows
private theorem box17503_14_gram1367_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1366_left 0 0 1 8 (128795131357800) true = box17503_14_gram1367_right := by decide +kernel

private def box17503_14_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1367_left.bind (run row17503Orientation.signs 8 0x9041918484a05183a081408153a8a08384a1a38187318031))).map Grid.toRows)
private def box17503_14_gram1368_run0 : Option (Grid 11) := box17503_14_gram1368_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1368_run0_eq : (box17503_14_gram1367_left.bind (run row17503Orientation.signs 8 0x9041918484a05183a081408153a8a08384a1a38187318031)) = box17503_14_gram1368_run0 := by decide +kernel

private def box17503_14_gram1368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1368_run0.bind (run row17503Orientation.signs 4 0x9041918484a05183))).map Grid.toRows)
private def box17503_14_gram1368_run8 : Option (Grid 11) := box17503_14_gram1368_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1368_run8_eq : (box17503_14_gram1368_run0.bind (run row17503Orientation.signs 4 0x9041918484a05183)) = box17503_14_gram1368_run8 := by decide +kernel

private theorem box17503_14_gram1368_run : box17503_14_gram1367_left.bind (run row17503Orientation.signs 12 0x9041918484a05183a081408153a8a08384a1a38187318031) = box17503_14_gram1368_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9041918484a05183a081408153a8a08384a1a38187318031 box17503_14_gram1368_run0_eq (box17503_14_gram1368_run8_eq)

private def box17503_14_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1368_run8 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1368_left : Option (Grid 11) := box17503_14_gram1368_leftRows.map Grid.ofRows
private theorem box17503_14_gram1368_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1368_run8 0 0 1 10 (114367572421611) false = box17503_14_gram1368_left := by decide +kernel

private def box17503_14_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1368_run8 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1368_right : Option (Grid 11) := box17503_14_gram1368_rightRows.map Grid.ofRows
private theorem box17503_14_gram1368_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1368_run8 0 0 1 10 (114367572421611) true = box17503_14_gram1368_right := by decide +kernel

private def box17503_14_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1368_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a08791847183708387a14081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1369_run0 : Option (Grid 11) := box17503_14_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1369_run0_eq : (box17503_14_gram1368_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a08791847183708387a14081a25151a887a384a1a381a081)) = box17503_14_gram1369_run0 := by decide +kernel

private def box17503_14_gram1369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1369_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a087918471837083))).map Grid.toRows)
private def box17503_14_gram1369_run8 : Option (Grid 11) := box17503_14_gram1369_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1369_run8_eq : (box17503_14_gram1369_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a087918471837083)) = box17503_14_gram1369_run8 := by decide +kernel

private def box17503_14_gram1369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1369_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981))).map Grid.toRows)
private def box17503_14_gram1369_run16 : Option (Grid 11) := box17503_14_gram1369_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1369_run16_eq : (box17503_14_gram1369_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981)) = box17503_14_gram1369_run16 := by decide +kernel

private def box17503_14_gram1369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1369_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a9))).map Grid.toRows)
private def box17503_14_gram1369_run24 : Option (Grid 11) := box17503_14_gram1369_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1369_run24_eq : (box17503_14_gram1369_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92195802130321021a9)) = box17503_14_gram1369_run24 := by decide +kernel

private theorem box17503_14_gram1369_run : box17503_14_gram1368_left.bind (run row17503Orientation.signs 32 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a08791847183708387a14081a25151a887a384a1a381a081) = box17503_14_gram1369_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a08791847183708387a14081a25151a887a384a1a381a081 box17503_14_gram1369_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a087918471837083 box17503_14_gram1369_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981 box17503_14_gram1369_run16_eq (box17503_14_gram1369_run24_eq)))

def box17503_14_gram1369 : Tree 11 := .close 32 0x905295a192a1a92195802130321021a950a89276a28572859184908475a1a981978184a082a075a8a08791847183708387a14081a25151a887a384a1a381a081
private theorem box17503_14_gram1369_checked : box17503_14_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1368_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1369_run (by decide +kernel)

private def box17503_14_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1368_right.bind (run row17503Orientation.signs 3 0x408184a1a041))).map Grid.toRows)
private def box17503_14_gram1370_run0 : Option (Grid 11) := box17503_14_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1370_run0_eq : (box17503_14_gram1368_right.bind (run row17503Orientation.signs 3 0x408184a1a041)) = box17503_14_gram1370_run0 := by decide +kernel

private theorem box17503_14_gram1370_run : box17503_14_gram1368_right.bind (run row17503Orientation.signs 3 0x408184a1a041) = box17503_14_gram1370_run0 :=
  box17503_14_gram1370_run0_eq

private def box17503_14_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1370_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1370_left : Option (Grid 11) := box17503_14_gram1370_leftRows.map Grid.ofRows
private theorem box17503_14_gram1370_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1370_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1370_left := by decide +kernel

private def box17503_14_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1370_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1370_right : Option (Grid 11) := box17503_14_gram1370_rightRows.map Grid.ofRows
private theorem box17503_14_gram1370_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1370_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1370_right := by decide +kernel

private def box17503_14_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1370_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a09184718387a1a25184a051a887a3a381408184a0))).map Grid.toRows)
private def box17503_14_gram1371_run0 : Option (Grid 11) := box17503_14_gram1371_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1371_run0_eq : (box17503_14_gram1370_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a09184718387a1a25184a051a887a3a381408184a0)) = box17503_14_gram1371_run0 := by decide +kernel

private def box17503_14_gram1371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1371_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a091847183))).map Grid.toRows)
private def box17503_14_gram1371_run8 : Option (Grid 11) := box17503_14_gram1371_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1371_run8_eq : (box17503_14_gram1371_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a091847183)) = box17503_14_gram1371_run8 := by decide +kernel

private def box17503_14_gram1371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1371_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a1a981978182a0))).map Grid.toRows)
private def box17503_14_gram1371_run16 : Option (Grid 11) := box17503_14_gram1371_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1371_run16_eq : (box17503_14_gram1371_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a1a981978182a0)) = box17503_14_gram1371_run16 := by decide +kernel

private def box17503_14_gram1371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1371_run16.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_14_gram1371_run24 : Option (Grid 11) := box17503_14_gram1371_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1371_run24_eq : (box17503_14_gram1371_run16.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_14_gram1371_run24 := by decide +kernel

private theorem box17503_14_gram1371_run : box17503_14_gram1370_left.bind (run row17503Orientation.signs 27 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a09184718387a1a25184a051a887a3a381408184a0) = box17503_14_gram1371_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a09184718387a1a25184a051a887a3a381408184a0 box17503_14_gram1371_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a091847183 box17503_14_gram1371_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a772969276a28592a172a1a981978182a0 box17503_14_gram1371_run16_eq (box17503_14_gram1371_run24_eq)))

def box17503_14_gram1371 : Tree 11 := .close 27 0x429882a742a772969276a28592a172a1a981978182a042a021a0a28574a1748182a09184718387a1a25184a051a887a3a381408184a0
private theorem box17503_14_gram1371_checked : box17503_14_gram1371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1370_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1371_run (by decide +kernel)

private def box17503_14_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1370_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a25184a051a8918487a3a381a081408184a0))).map Grid.toRows)
private def box17503_14_gram1372_run0 : Option (Grid 11) := box17503_14_gram1372_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1372_run0_eq : (box17503_14_gram1370_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a25184a051a8918487a3a381a081408184a0)) = box17503_14_gram1372_run0 := by decide +kernel

private def box17503_14_gram1372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1372_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a251))).map Grid.toRows)
private def box17503_14_gram1372_run8 : Option (Grid 11) := box17503_14_gram1372_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1372_run8_eq : (box17503_14_gram1372_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a251)) = box17503_14_gram1372_run8 := by decide +kernel

private def box17503_14_gram1372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1372_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781873184a082a0))).map Grid.toRows)
private def box17503_14_gram1372_run16 : Option (Grid 11) := box17503_14_gram1372_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1372_run16_eq : (box17503_14_gram1372_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781873184a082a0)) = box17503_14_gram1372_run16 := by decide +kernel

private def box17503_14_gram1372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1372_run16.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_14_gram1372_run24 : Option (Grid 11) := box17503_14_gram1372_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1372_run24_eq : (box17503_14_gram1372_run16.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_14_gram1372_run24 := by decide +kernel

private theorem box17503_14_gram1372_run : box17503_14_gram1370_right.bind (run row17503Orientation.signs 27 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a25184a051a8918487a3a381a081408184a0) = box17503_14_gram1372_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a25184a051a8918487a3a381a081408184a0 box17503_14_gram1372_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a251 box17503_14_gram1372_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276a28572859184a9819781873184a082a0 box17503_14_gram1372_run16_eq (box17503_14_gram1372_run24_eq)))

def box17503_14_gram1372 : Tree 11 := .close 27 0x312021a99276a28572859184a9819781873184a082a075a891a49184718387a1a9814081a25184a051a8918487a3a381a081408184a0
private theorem box17503_14_gram1372_checked : box17503_14_gram1372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1370_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1372_run (by decide +kernel)

def box17503_14_gram1370 : Tree 11 := .split 3 0x408184a1a041 8 10 (-89710961707705) box17503_14_gram1371 box17503_14_gram1372
private theorem box17503_14_gram1370_checked : box17503_14_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1368_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1370_run box17503_14_gram1370_left_eq box17503_14_gram1370_right_eq box17503_14_gram1371_checked box17503_14_gram1372_checked

def box17503_14_gram1368 : Tree 11 := .split 12 0x9041918484a05183a081408153a8a08384a1a38187318031 1 10 (114367572421611) box17503_14_gram1369 box17503_14_gram1370
private theorem box17503_14_gram1368_checked : box17503_14_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1367_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1368_run box17503_14_gram1368_left_eq box17503_14_gram1368_right_eq box17503_14_gram1369_checked box17503_14_gram1370_checked

private def box17503_14_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1367_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_14_gram1373_run0 : Option (Grid 11) := box17503_14_gram1373_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1373_run0_eq : (box17503_14_gram1367_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_14_gram1373_run0 := by decide +kernel

private theorem box17503_14_gram1373_run : box17503_14_gram1367_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_14_gram1373_run0 :=
  box17503_14_gram1373_run0_eq

private def box17503_14_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1373_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1373_left : Option (Grid 11) := box17503_14_gram1373_leftRows.map Grid.ofRows
private theorem box17503_14_gram1373_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1373_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1373_left := by decide +kernel

private def box17503_14_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1373_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1373_right : Option (Grid 11) := box17503_14_gram1373_rightRows.map Grid.ofRows
private theorem box17503_14_gram1373_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1373_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1373_right := by decide +kernel

private def box17503_14_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1373_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_14_gram1374_run0 : Option (Grid 11) := box17503_14_gram1374_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1374_run0_eq : (box17503_14_gram1373_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram1374_run0 := by decide +kernel

private theorem box17503_14_gram1374_run : box17503_14_gram1373_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram1374_run0 :=
  box17503_14_gram1374_run0_eq

private def box17503_14_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1374_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1374_left : Option (Grid 11) := box17503_14_gram1374_leftRows.map Grid.ofRows
private theorem box17503_14_gram1374_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1374_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1374_left := by decide +kernel

private def box17503_14_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1374_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1374_right : Option (Grid 11) := box17503_14_gram1374_rightRows.map Grid.ofRows
private theorem box17503_14_gram1374_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1374_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1374_right := by decide +kernel

private def box17503_14_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1374_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a575a14081a25184a075a851a8a0814081))).map Grid.toRows)
private def box17503_14_gram1375_run0 : Option (Grid 11) := box17503_14_gram1375_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1375_run0_eq : (box17503_14_gram1374_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a575a14081a25184a075a851a8a0814081)) = box17503_14_gram1375_run0 := by decide +kernel

private def box17503_14_gram1375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1375_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a5))).map Grid.toRows)
private def box17503_14_gram1375_run8 : Option (Grid 11) := box17503_14_gram1375_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1375_run8_eq : (box17503_14_gram1375_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a5)) = box17503_14_gram1375_run8 := by decide +kernel

private def box17503_14_gram1375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1375_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1375_run16 : Option (Grid 11) := box17503_14_gram1375_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1375_run16_eq : (box17503_14_gram1375_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_14_gram1375_run16 := by decide +kernel

private theorem box17503_14_gram1375_run : box17503_14_gram1374_left.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a575a14081a25184a075a851a8a0814081) = box17503_14_gram1375_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a575a14081a25184a075a851a8a0814081 box17503_14_gram1375_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a5 box17503_14_gram1375_run8_eq (box17503_14_gram1375_run16_eq))

private def box17503_14_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1375_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1375_left : Option (Grid 11) := box17503_14_gram1375_leftRows.map Grid.ofRows
private theorem box17503_14_gram1375_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1375_run16 0 0 1 8 (140773561118213) false = box17503_14_gram1375_left := by decide +kernel

private def box17503_14_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1375_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1375_right : Option (Grid 11) := box17503_14_gram1375_rightRows.map Grid.ofRows
private theorem box17503_14_gram1375_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1375_run16 0 0 1 8 (140773561118213) true = box17503_14_gram1375_right := by decide +kernel

private def box17503_14_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1375_left.bind (run row17503Orientation.signs 8 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a172a1a98197814381a0814081803121a0))).map Grid.toRows)
private def box17503_14_gram1376_run0 : Option (Grid 11) := box17503_14_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1376_run0_eq : (box17503_14_gram1375_left.bind (run row17503Orientation.signs 8 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a172a1a98197814381a0814081803121a0)) = box17503_14_gram1376_run0 := by decide +kernel

private def box17503_14_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1376_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a1))).map Grid.toRows)
private def box17503_14_gram1376_run8 : Option (Grid 11) := box17503_14_gram1376_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1376_run8_eq : (box17503_14_gram1376_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a1)) = box17503_14_gram1376_run8 := by decide +kernel

private def box17503_14_gram1376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1376_run8.bind (run row17503Orientation.signs 7 0x9142913292a142a1a9819381a921))).map Grid.toRows)
private def box17503_14_gram1376_run16 : Option (Grid 11) := box17503_14_gram1376_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1376_run16_eq : (box17503_14_gram1376_run8.bind (run row17503Orientation.signs 7 0x9142913292a142a1a9819381a921)) = box17503_14_gram1376_run16 := by decide +kernel

private theorem box17503_14_gram1376_run : box17503_14_gram1375_left.bind (run row17503Orientation.signs 23 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a172a1a98197814381a0814081803121a0) = box17503_14_gram1376_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a172a1a98197814381a0814081803121a0 box17503_14_gram1376_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a1 box17503_14_gram1376_run8_eq (box17503_14_gram1376_run16_eq))

def box17503_14_gram1376 : Tree 11 := .close 23 0x9142913292a142a1a9819381a92121a0324021a942989276918484a192a172a1a98197814381a0814081803121a0
private theorem box17503_14_gram1376_checked : box17503_14_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1375_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1376_run (by decide +kernel)

private def box17503_14_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1375_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981978121a0918491a284a1a981a08121a0))).map Grid.toRows)
private def box17503_14_gram1377_run0 : Option (Grid 11) := box17503_14_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1377_run0_eq : (box17503_14_gram1375_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981978121a0918491a284a1a981a08121a0)) = box17503_14_gram1377_run0 := by decide +kernel

private def box17503_14_gram1377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1377_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981))).map Grid.toRows)
private def box17503_14_gram1377_run8 : Option (Grid 11) := box17503_14_gram1377_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1377_run8_eq : (box17503_14_gram1377_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981)) = box17503_14_gram1377_run8 := by decide +kernel

private theorem box17503_14_gram1377_run : box17503_14_gram1375_right.bind (run row17503Orientation.signs 13 0x927697a192a172a1a981978121a0918491a284a1a981a08121a0) = box17503_14_gram1377_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a981978121a0918491a284a1a981a08121a0 box17503_14_gram1377_run0_eq (box17503_14_gram1377_run8_eq)

def box17503_14_gram1377 : Tree 11 := .close 13 0x927697a192a172a1a981978121a0918491a284a1a981a08121a0
private theorem box17503_14_gram1377_checked : box17503_14_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1375_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1377_run (by decide +kernel)

def box17503_14_gram1375 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a042a0a285918487a184a082a087a582a575a14081a25184a075a851a8a0814081 1 8 (140773561118213) box17503_14_gram1376 box17503_14_gram1377
private theorem box17503_14_gram1375_checked : box17503_14_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1374_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1375_run box17503_14_gram1375_left_eq box17503_14_gram1375_right_eq box17503_14_gram1376_checked box17503_14_gram1377_checked

private def box17503_14_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1374_right.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a14081a25151a870a887a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1378_run0 : Option (Grid 11) := box17503_14_gram1378_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1378_run0_eq : (box17503_14_gram1374_right.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a14081a25151a870a887a384a1a381a081)) = box17503_14_gram1378_run0 := by decide +kernel

private def box17503_14_gram1378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1378_run0.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a1))).map Grid.toRows)
private def box17503_14_gram1378_run8 : Option (Grid 11) := box17503_14_gram1378_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1378_run8_eq : (box17503_14_gram1378_run0.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a1)) = box17503_14_gram1378_run8 := by decide +kernel

private def box17503_14_gram1378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1378_run8.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0))).map Grid.toRows)
private def box17503_14_gram1378_run16 : Option (Grid 11) := box17503_14_gram1378_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1378_run16_eq : (box17503_14_gram1378_run8.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0)) = box17503_14_gram1378_run16 := by decide +kernel

private def box17503_14_gram1378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1378_run16.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a1))).map Grid.toRows)
private def box17503_14_gram1378_run24 : Option (Grid 11) := box17503_14_gram1378_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1378_run24_eq : (box17503_14_gram1378_run16.bind (run row17503Orientation.signs 8 0x81949183934232404298927692a172a1)) = box17503_14_gram1378_run24 := by decide +kernel

private theorem box17503_14_gram1378_run : box17503_14_gram1374_right.bind (run row17503Orientation.signs 32 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a14081a25151a870a887a384a1a381a081) = box17503_14_gram1378_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a14081a25151a870a887a384a1a381a081 box17503_14_gram1378_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a1 box17503_14_gram1378_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0 box17503_14_gram1378_run16_eq (box17503_14_gram1378_run24_eq)))

def box17503_14_gram1378 : Tree 11 := .close 32 0x81949183934232404298927692a172a142a1a98197814381408182a042a021a0a28582a0a285918484a082a0a08787a14081a25151a870a887a384a1a381a081
private theorem box17503_14_gram1378_checked : box17503_14_gram1378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1374_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1378_run (by decide +kernel)

def box17503_14_gram1374 : Tree 11 := .split 1 0x84a1 8 10 (-89710961707705) box17503_14_gram1375 box17503_14_gram1378
private theorem box17503_14_gram1374_checked : box17503_14_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1373_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1374_run box17503_14_gram1374_left_eq box17503_14_gram1374_right_eq box17503_14_gram1375_checked box17503_14_gram1378_checked

private def box17503_14_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1373_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_14_gram1379_run0 : Option (Grid 11) := box17503_14_gram1379_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1379_run0_eq : (box17503_14_gram1373_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_14_gram1379_run0 := by decide +kernel

private theorem box17503_14_gram1379_run : box17503_14_gram1373_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_14_gram1379_run0 :=
  box17503_14_gram1379_run0_eq

private def box17503_14_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1379_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1379_left : Option (Grid 11) := box17503_14_gram1379_leftRows.map Grid.ofRows
private theorem box17503_14_gram1379_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1379_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1379_left := by decide +kernel

private def box17503_14_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1379_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1379_right : Option (Grid 11) := box17503_14_gram1379_rightRows.map Grid.ofRows
private theorem box17503_14_gram1379_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1379_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1379_right := by decide +kernel

private def box17503_14_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1379_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a082a554a1a25153a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1380_run0 : Option (Grid 11) := box17503_14_gram1380_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1380_run0_eq : (box17503_14_gram1379_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a082a554a1a25153a891a851a884a1a381a081)) = box17503_14_gram1380_run0 := by decide +kernel

private def box17503_14_gram1380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1380_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a082a5))).map Grid.toRows)
private def box17503_14_gram1380_run8 : Option (Grid 11) := box17503_14_gram1380_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1380_run8_eq : (box17503_14_gram1380_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a082a5)) = box17503_14_gram1380_run8 := by decide +kernel

private def box17503_14_gram1380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1380_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1380_run16 : Option (Grid 11) := box17503_14_gram1380_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1380_run16_eq : (box17503_14_gram1380_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1380_run16 := by decide +kernel

private theorem box17503_14_gram1380_run : box17503_14_gram1379_left.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a082a554a1a25153a891a851a884a1a381a081) = box17503_14_gram1380_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a082a554a1a25153a891a851a884a1a381a081 box17503_14_gram1380_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a082a5 box17503_14_gram1380_run8_eq (box17503_14_gram1380_run16_eq))

private def box17503_14_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1380_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1380_left : Option (Grid 11) := box17503_14_gram1380_leftRows.map Grid.ofRows
private theorem box17503_14_gram1380_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1380_run16 0 0 1 8 (140773561118213) false = box17503_14_gram1380_left := by decide +kernel

private def box17503_14_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1380_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1380_right : Option (Grid 11) := box17503_14_gram1380_rightRows.map Grid.ofRows
private theorem box17503_14_gram1380_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1380_run16 0 0 1 8 (140773561118213) true = box17503_14_gram1380_right := by decide +kernel

private def box17503_14_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1380_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram1381_run0 : Option (Grid 11) := box17503_14_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1381_run0_eq : (box17503_14_gram1380_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_14_gram1381_run0 := by decide +kernel

private def box17503_14_gram1381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1381_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_14_gram1381_run8 : Option (Grid 11) := box17503_14_gram1381_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1381_run8_eq : (box17503_14_gram1381_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_14_gram1381_run8 := by decide +kernel

private theorem box17503_14_gram1381_run : box17503_14_gram1380_left.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031) = box17503_14_gram1381_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031 box17503_14_gram1381_run0_eq (box17503_14_gram1381_run8_eq)

def box17503_14_gram1381 : Tree 11 := .close 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_14_gram1381_checked : box17503_14_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1380_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1381_run (by decide +kernel)

private def box17503_14_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1380_right.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a981903121a091a850a89184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_14_gram1382_run0 : Option (Grid 11) := box17503_14_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1382_run0_eq : (box17503_14_gram1380_right.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a981903121a091a850a89184954384a193814381a08140818031)) = box17503_14_gram1382_run0 := by decide +kernel

private def box17503_14_gram1382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1382_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a981903121a091a850a8))).map Grid.toRows)
private def box17503_14_gram1382_run8 : Option (Grid 11) := box17503_14_gram1382_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1382_run8_eq : (box17503_14_gram1382_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a981903121a091a850a8)) = box17503_14_gram1382_run8 := by decide +kernel

private def box17503_14_gram1382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1382_run8.bind (run row17503Orientation.signs 3 0xa84084104098))).map Grid.toRows)
private def box17503_14_gram1382_run16 : Option (Grid 11) := box17503_14_gram1382_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1382_run16_eq : (box17503_14_gram1382_run8.bind (run row17503Orientation.signs 3 0xa84084104098)) = box17503_14_gram1382_run16 := by decide +kernel

private theorem box17503_14_gram1382_run : box17503_14_gram1380_right.bind (run row17503Orientation.signs 19 0xa8408410409890a2905292a1a981903121a091a850a89184954384a193814381a08140818031) = box17503_14_gram1382_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa8408410409890a2905292a1a981903121a091a850a89184954384a193814381a08140818031 box17503_14_gram1382_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa8408410409890a2905292a1a981903121a091a850a8 box17503_14_gram1382_run8_eq (box17503_14_gram1382_run16_eq))

def box17503_14_gram1382 : Tree 11 := .close 19 0xa8408410409890a2905292a1a981903121a091a850a89184954384a193814381a08140818031
private theorem box17503_14_gram1382_checked : box17503_14_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1380_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1382_run (by decide +kernel)

def box17503_14_gram1380 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a082a554a1a25153a891a851a884a1a381a081 1 8 (140773561118213) box17503_14_gram1381 box17503_14_gram1382
private theorem box17503_14_gram1380_checked : box17503_14_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1379_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1380_run box17503_14_gram1380_left_eq box17503_14_gram1380_right_eq box17503_14_gram1381_checked box17503_14_gram1382_checked

private def box17503_14_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1379_right.bind (run row17503Orientation.signs 8 0xa285904182a0a285918482a0a285408182a0a25151a884a1a081))).map Grid.toRows)
private def box17503_14_gram1383_run0 : Option (Grid 11) := box17503_14_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1383_run0_eq : (box17503_14_gram1379_right.bind (run row17503Orientation.signs 8 0xa285904182a0a285918482a0a285408182a0a25151a884a1a081)) = box17503_14_gram1383_run0 := by decide +kernel

private def box17503_14_gram1383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1383_run0.bind (run row17503Orientation.signs 5 0xa285904182a0a2859184))).map Grid.toRows)
private def box17503_14_gram1383_run8 : Option (Grid 11) := box17503_14_gram1383_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1383_run8_eq : (box17503_14_gram1383_run0.bind (run row17503Orientation.signs 5 0xa285904182a0a2859184)) = box17503_14_gram1383_run8 := by decide +kernel

private theorem box17503_14_gram1383_run : box17503_14_gram1379_right.bind (run row17503Orientation.signs 13 0xa285904182a0a285918482a0a285408182a0a25151a884a1a081) = box17503_14_gram1383_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa285904182a0a285918482a0a285408182a0a25151a884a1a081 box17503_14_gram1383_run0_eq (box17503_14_gram1383_run8_eq)

private def box17503_14_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1383_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1383_left : Option (Grid 11) := box17503_14_gram1383_leftRows.map Grid.ofRows
private theorem box17503_14_gram1383_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1383_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1383_left := by decide +kernel

private def box17503_14_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1383_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1383_right : Option (Grid 11) := box17503_14_gram1383_rightRows.map Grid.ofRows
private theorem box17503_14_gram1383_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1383_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1383_right := by decide +kernel

private def box17503_14_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1383_left.bind (run row17503Orientation.signs 8 0x409890a2905292a1a981408121a0958050a8a2859184908484a1a081803182a0))).map Grid.toRows)
private def box17503_14_gram1384_run0 : Option (Grid 11) := box17503_14_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1384_run0_eq : (box17503_14_gram1383_left.bind (run row17503Orientation.signs 8 0x409890a2905292a1a981408121a0958050a8a2859184908484a1a081803182a0)) = box17503_14_gram1384_run0 := by decide +kernel

private def box17503_14_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1384_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a981408121a09580))).map Grid.toRows)
private def box17503_14_gram1384_run8 : Option (Grid 11) := box17503_14_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1384_run8_eq : (box17503_14_gram1384_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a981408121a09580)) = box17503_14_gram1384_run8 := by decide +kernel

private theorem box17503_14_gram1384_run : box17503_14_gram1383_left.bind (run row17503Orientation.signs 16 0x409890a2905292a1a981408121a0958050a8a2859184908484a1a081803182a0) = box17503_14_gram1384_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x409890a2905292a1a981408121a0958050a8a2859184908484a1a081803182a0 box17503_14_gram1384_run0_eq (box17503_14_gram1384_run8_eq)

def box17503_14_gram1384 : Tree 11 := .close 16 0x409890a2905292a1a981408121a0958050a8a2859184908484a1a081803182a0
private theorem box17503_14_gram1384_checked : box17503_14_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1383_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1384_run (by decide +kernel)

private def box17503_14_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1383_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a081803182a0))).map Grid.toRows)
private def box17503_14_gram1385_run0 : Option (Grid 11) := box17503_14_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1385_run0_eq : (box17503_14_gram1383_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a081803182a0)) = box17503_14_gram1385_run0 := by decide +kernel

private def box17503_14_gram1385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1385_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a09580))).map Grid.toRows)
private def box17503_14_gram1385_run8 : Option (Grid 11) := box17503_14_gram1385_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1385_run8_eq : (box17503_14_gram1385_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a09580)) = box17503_14_gram1385_run8 := by decide +kernel

private theorem box17503_14_gram1385_run : box17503_14_gram1383_right.bind (run row17503Orientation.signs 16 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a081803182a0) = box17503_14_gram1385_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a081803182a0 box17503_14_gram1385_run0_eq (box17503_14_gram1385_run8_eq)

def box17503_14_gram1385 : Tree 11 := .close 16 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a081803182a0
private theorem box17503_14_gram1385_checked : box17503_14_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1383_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1385_run (by decide +kernel)

def box17503_14_gram1383 : Tree 11 := .split 13 0xa285904182a0a285918482a0a285408182a0a25151a884a1a081 1 8 (140773561118213) box17503_14_gram1384 box17503_14_gram1385
private theorem box17503_14_gram1383_checked : box17503_14_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1379_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1383_run box17503_14_gram1383_left_eq box17503_14_gram1383_right_eq box17503_14_gram1384_checked box17503_14_gram1385_checked

def box17503_14_gram1379 : Tree 11 := .split 2 0x91a451a4 8 10 (-89710961707705) box17503_14_gram1380 box17503_14_gram1383
private theorem box17503_14_gram1379_checked : box17503_14_gram1379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1373_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1379_run box17503_14_gram1379_left_eq box17503_14_gram1379_right_eq box17503_14_gram1380_checked box17503_14_gram1383_checked

def box17503_14_gram1373 : Tree 11 := .split 3 0xa083a3818031 1 10 (114367572421611) box17503_14_gram1374 box17503_14_gram1379
private theorem box17503_14_gram1373_checked : box17503_14_gram1373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1367_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1373_run box17503_14_gram1373_left_eq box17503_14_gram1373_right_eq box17503_14_gram1374_checked box17503_14_gram1379_checked

def box17503_14_gram1367 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram1368 box17503_14_gram1373
private theorem box17503_14_gram1367_checked : box17503_14_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1366_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1367_run box17503_14_gram1367_left_eq box17503_14_gram1367_right_eq box17503_14_gram1368_checked box17503_14_gram1373_checked

private theorem box17503_14_gram1386_run : box17503_14_gram1366_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1366_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1366_right

private def box17503_14_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1366_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1386_left : Option (Grid 11) := box17503_14_gram1386_leftRows.map Grid.ofRows
private theorem box17503_14_gram1386_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1366_right 0 0 1 8 (128795131357800) false = box17503_14_gram1386_left := by decide +kernel

private def box17503_14_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1366_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1386_right : Option (Grid 11) := box17503_14_gram1386_rightRows.map Grid.ofRows
private theorem box17503_14_gram1386_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1366_right 0 0 1 8 (128795131357800) true = box17503_14_gram1386_right := by decide +kernel

private def box17503_14_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1386_left.bind (run row17503Orientation.signs 8 0x904191845183408153a884a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1387_run0 : Option (Grid 11) := box17503_14_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1387_run0_eq : (box17503_14_gram1386_left.bind (run row17503Orientation.signs 8 0x904191845183408153a884a1a381a0818031)) = box17503_14_gram1387_run0 := by decide +kernel

private def box17503_14_gram1387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1387_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_14_gram1387_run8 : Option (Grid 11) := box17503_14_gram1387_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1387_run8_eq : (box17503_14_gram1387_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_14_gram1387_run8 := by decide +kernel

private theorem box17503_14_gram1387_run : box17503_14_gram1386_left.bind (run row17503Orientation.signs 9 0x904191845183408153a884a1a381a0818031) = box17503_14_gram1387_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x904191845183408153a884a1a381a0818031 box17503_14_gram1387_run0_eq (box17503_14_gram1387_run8_eq)

private def box17503_14_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1387_run8 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1387_left : Option (Grid 11) := box17503_14_gram1387_leftRows.map Grid.ofRows
private theorem box17503_14_gram1387_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1387_run8 0 0 1 10 (114367572421611) false = box17503_14_gram1387_left := by decide +kernel

private def box17503_14_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1387_run8 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1387_right : Option (Grid 11) := box17503_14_gram1387_rightRows.map Grid.ofRows
private theorem box17503_14_gram1387_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1387_run8 0 0 1 10 (114367572421611) true = box17503_14_gram1387_right := by decide +kernel

private def box17503_14_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1387_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251873175a853a851a8918487a384a1a381))).map Grid.toRows)
private def box17503_14_gram1388_run0 : Option (Grid 11) := box17503_14_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1388_run0_eq : (box17503_14_gram1387_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251873175a853a851a8918487a384a1a381)) = box17503_14_gram1388_run0 := by decide +kernel

private def box17503_14_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1388_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251))).map Grid.toRows)
private def box17503_14_gram1388_run8 : Option (Grid 11) := box17503_14_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1388_run8_eq : (box17503_14_gram1388_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251)) = box17503_14_gram1388_run8 := by decide +kernel

private def box17503_14_gram1388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1388_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a05187))).map Grid.toRows)
private def box17503_14_gram1388_run16 : Option (Grid 11) := box17503_14_gram1388_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1388_run16_eq : (box17503_14_gram1388_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a05187)) = box17503_14_gram1388_run16 := by decide +kernel

private def box17503_14_gram1388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1388_run16.bind (run row17503Orientation.signs 5 0x927692857285954375a1))).map Grid.toRows)
private def box17503_14_gram1388_run24 : Option (Grid 11) := box17503_14_gram1388_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1388_run24_eq : (box17503_14_gram1388_run16.bind (run row17503Orientation.signs 5 0x927692857285954375a1)) = box17503_14_gram1388_run24 := by decide +kernel

private theorem box17503_14_gram1388_run : box17503_14_gram1387_left.bind (run row17503Orientation.signs 29 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251873175a853a851a8918487a384a1a381) = box17503_14_gram1388_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251873175a853a851a8918487a384a1a381 box17503_14_gram1388_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251 box17503_14_gram1388_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x927692857285954375a154a1978193814381537184a082a05187 box17503_14_gram1388_run16_eq (box17503_14_gram1388_run24_eq)))

def box17503_14_gram1388 : Tree 11 := .close 29 0x927692857285954375a154a1978193814381537184a082a05187a08771837083817387a175a14081a251873175a853a851a8918487a384a1a381
private theorem box17503_14_gram1388_checked : box17503_14_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1387_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1388_run (by decide +kernel)

private def box17503_14_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1387_right.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a28582a090844081a25184a021a051a8a041))).map Grid.toRows)
private def box17503_14_gram1389_run0 : Option (Grid 11) := box17503_14_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1389_run0_eq : (box17503_14_gram1387_right.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a28582a090844081a25184a021a051a8a041)) = box17503_14_gram1389_run0 := by decide +kernel

private def box17503_14_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1389_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a285))).map Grid.toRows)
private def box17503_14_gram1389_run8 : Option (Grid 11) := box17503_14_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1389_run8_eq : (box17503_14_gram1389_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a285)) = box17503_14_gram1389_run8 := by decide +kernel

private def box17503_14_gram1389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1389_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a981438190814081))).map Grid.toRows)
private def box17503_14_gram1389_run16 : Option (Grid 11) := box17503_14_gram1389_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1389_run16_eq : (box17503_14_gram1389_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a981438190814081)) = box17503_14_gram1389_run16 := by decide +kernel

private def box17503_14_gram1389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1389_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a0))).map Grid.toRows)
private def box17503_14_gram1389_run24 : Option (Grid 11) := box17503_14_gram1389_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1389_run24_eq : (box17503_14_gram1389_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a0)) = box17503_14_gram1389_run24 := by decide +kernel

private def box17503_14_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1389_run24.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a1))).map Grid.toRows)
private def box17503_14_gram1389_run32 : Option (Grid 11) := box17503_14_gram1389_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1389_run32_eq : (box17503_14_gram1389_run24.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a1)) = box17503_14_gram1389_run32 := by decide +kernel

private def box17503_14_gram1389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1389_run32.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940))).map Grid.toRows)
private def box17503_14_gram1389_run40 : Option (Grid 11) := box17503_14_gram1389_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1389_run40_eq : (box17503_14_gram1389_run32.bind (run row17503Orientation.signs 8 0x4210409821a442939062603292a142a1938121a09180a940)) = box17503_14_gram1389_run40 := by decide +kernel

private def box17503_14_gram1389_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1389_run40.bind (run row17503Orientation.signs 4 0x4210409821a44293))).map Grid.toRows)
private def box17503_14_gram1389_run48 : Option (Grid 11) := box17503_14_gram1389_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1389_run48_eq : (box17503_14_gram1389_run40.bind (run row17503Orientation.signs 4 0x4210409821a44293)) = box17503_14_gram1389_run48 := by decide +kernel

private theorem box17503_14_gram1389_run : box17503_14_gram1387_right.bind (run row17503Orientation.signs 52 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a28582a090844081a25184a021a051a8a041) = box17503_14_gram1389_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a28582a090844081a25184a021a051a8a041 box17503_14_gram1389_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a285 box17503_14_gram1389_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a981438190814081 box17503_14_gram1389_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a0 box17503_14_gram1389_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a1 box17503_14_gram1389_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x4210409821a442939062603292a142a1938121a09180a940 box17503_14_gram1389_run40_eq (box17503_14_gram1389_run48_eq))))))

def box17503_14_gram1389 : Tree 11 := .close 52 0x4210409821a442939062603292a142a1938121a09180a940a9203210a28521a491849062603292a182a021a0324043104298a28584a082a042a0a285918492a1a98143819081408184a082a0a2859184408184a082a0a28582a090844081a25184a021a051a8a041
private theorem box17503_14_gram1389_checked : box17503_14_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1387_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1389_run (by decide +kernel)

def box17503_14_gram1387 : Tree 11 := .split 9 0x904191845183408153a884a1a381a0818031 1 10 (114367572421611) box17503_14_gram1388 box17503_14_gram1389
private theorem box17503_14_gram1387_checked : box17503_14_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1386_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1387_run box17503_14_gram1387_left_eq box17503_14_gram1387_right_eq box17503_14_gram1388_checked box17503_14_gram1389_checked

private def box17503_14_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1386_right.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_14_gram1390_run0 : Option (Grid 11) := box17503_14_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1390_run0_eq : (box17503_14_gram1386_right.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031)) = box17503_14_gram1390_run0 := by decide +kernel

private theorem box17503_14_gram1390_run : box17503_14_gram1386_right.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031) = box17503_14_gram1390_run0 :=
  box17503_14_gram1390_run0_eq

private def box17503_14_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1390_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1390_left : Option (Grid 11) := box17503_14_gram1390_leftRows.map Grid.ofRows
private theorem box17503_14_gram1390_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1390_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1390_left := by decide +kernel

private def box17503_14_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1390_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1390_right : Option (Grid 11) := box17503_14_gram1390_rightRows.map Grid.ofRows
private theorem box17503_14_gram1390_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1390_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1390_right := by decide +kernel

private def box17503_14_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1390_left.bind (run row17503Orientation.signs 4 0x9041918484a1a081))).map Grid.toRows)
private def box17503_14_gram1391_run0 : Option (Grid 11) := box17503_14_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1391_run0_eq : (box17503_14_gram1390_left.bind (run row17503Orientation.signs 4 0x9041918484a1a081)) = box17503_14_gram1391_run0 := by decide +kernel

private theorem box17503_14_gram1391_run : box17503_14_gram1390_left.bind (run row17503Orientation.signs 4 0x9041918484a1a081) = box17503_14_gram1391_run0 :=
  box17503_14_gram1391_run0_eq

private def box17503_14_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1391_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1391_left : Option (Grid 11) := box17503_14_gram1391_leftRows.map Grid.ofRows
private theorem box17503_14_gram1391_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1391_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1391_left := by decide +kernel

private def box17503_14_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1391_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1391_right : Option (Grid 11) := box17503_14_gram1391_rightRows.map Grid.ofRows
private theorem box17503_14_gram1391_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1391_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1391_right := by decide +kernel

private def box17503_14_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1391_left.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a0877183708387a14081a25151a887a3a381))).map Grid.toRows)
private def box17503_14_gram1392_run0 : Option (Grid 11) := box17503_14_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1392_run0_eq : (box17503_14_gram1391_left.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a0877183708387a14081a25151a887a3a381)) = box17503_14_gram1392_run0 := by decide +kernel

private def box17503_14_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1392_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a087))).map Grid.toRows)
private def box17503_14_gram1392_run8 : Option (Grid 11) := box17503_14_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1392_run8_eq : (box17503_14_gram1392_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a087)) = box17503_14_gram1392_run8 := by decide +kernel

private def box17503_14_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1392_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92195802130321021a950a89276a285728591849084))).map Grid.toRows)
private def box17503_14_gram1392_run16 : Option (Grid 11) := box17503_14_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1392_run16_eq : (box17503_14_gram1392_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92195802130321021a950a89276a285728591849084)) = box17503_14_gram1392_run16 := by decide +kernel

private def box17503_14_gram1392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1392_run16.bind (run row17503Orientation.signs 7 0x905295a192a1a981a92195802130))).map Grid.toRows)
private def box17503_14_gram1392_run24 : Option (Grid 11) := box17503_14_gram1392_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1392_run24_eq : (box17503_14_gram1392_run16.bind (run row17503Orientation.signs 7 0x905295a192a1a981a92195802130)) = box17503_14_gram1392_run24 := by decide +kernel

private theorem box17503_14_gram1392_run : box17503_14_gram1391_left.bind (run row17503Orientation.signs 31 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a0877183708387a14081a25151a887a3a381) = box17503_14_gram1392_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a0877183708387a14081a25151a887a3a381 box17503_14_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a087 box17503_14_gram1392_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a192a1a981a92195802130321021a950a89276a285728591849084 box17503_14_gram1392_run16_eq (box17503_14_gram1392_run24_eq)))

def box17503_14_gram1392 : Tree 11 := .close 31 0x905295a192a1a981a92195802130321021a950a89276a28572859184908475a1a9819781408184a082a075a8a0877183708387a14081a25151a887a3a381
private theorem box17503_14_gram1392_checked : box17503_14_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1391_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1392_run (by decide +kernel)

private def box17503_14_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1391_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a087918487a1a25175a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1393_run0 : Option (Grid 11) := box17503_14_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1393_run0_eq : (box17503_14_gram1391_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a087918487a1a25175a851a887a384a1a381a081)) = box17503_14_gram1393_run0 := by decide +kernel

private def box17503_14_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1393_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a0879184))).map Grid.toRows)
private def box17503_14_gram1393_run8 : Option (Grid 11) := box17503_14_gram1393_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1393_run8_eq : (box17503_14_gram1393_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a0879184)) = box17503_14_gram1393_run8 := by decide +kernel

private def box17503_14_gram1393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1393_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184))).map Grid.toRows)
private def box17503_14_gram1393_run16 : Option (Grid 11) := box17503_14_gram1393_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1393_run16_eq : (box17503_14_gram1393_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184)) = box17503_14_gram1393_run16 := by decide +kernel

private theorem box17503_14_gram1393_run : box17503_14_gram1391_right.bind (run row17503Orientation.signs 24 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a087918487a1a25175a851a887a384a1a381a081) = box17503_14_gram1393_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a087918487a1a25175a851a887a384a1a381a081 box17503_14_gram1393_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a0879184 box17503_14_gram1393_run8_eq (box17503_14_gram1393_run16_eq))

def box17503_14_gram1393 : Tree 11 := .close 24 0x93212130321021a99276a2857285918475a1a9819781938184a082a0a087918487a1a25175a851a887a384a1a381a081
private theorem box17503_14_gram1393_checked : box17503_14_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1391_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1393_run (by decide +kernel)

def box17503_14_gram1391 : Tree 11 := .split 4 0x9041918484a1a081 8 10 (-65054350993799) box17503_14_gram1392 box17503_14_gram1393
private theorem box17503_14_gram1391_checked : box17503_14_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1390_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1391_run box17503_14_gram1391_left_eq box17503_14_gram1391_right_eq box17503_14_gram1392_checked box17503_14_gram1393_checked

private def box17503_14_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1390_right.bind (run row17503Orientation.signs 5 0x904151a4918484a1a041))).map Grid.toRows)
private def box17503_14_gram1394_run0 : Option (Grid 11) := box17503_14_gram1394_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1394_run0_eq : (box17503_14_gram1390_right.bind (run row17503Orientation.signs 5 0x904151a4918484a1a041)) = box17503_14_gram1394_run0 := by decide +kernel

private theorem box17503_14_gram1394_run : box17503_14_gram1390_right.bind (run row17503Orientation.signs 5 0x904151a4918484a1a041) = box17503_14_gram1394_run0 :=
  box17503_14_gram1394_run0_eq

private def box17503_14_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1394_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1394_left : Option (Grid 11) := box17503_14_gram1394_leftRows.map Grid.ofRows
private theorem box17503_14_gram1394_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1394_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1394_left := by decide +kernel

private def box17503_14_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1394_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1394_right : Option (Grid 11) := box17503_14_gram1394_rightRows.map Grid.ofRows
private theorem box17503_14_gram1394_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1394_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1394_right := by decide +kernel

private def box17503_14_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1394_left.bind (run row17503Orientation.signs 8 0xa28582a0a28584a082a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_14_gram1395_run0 : Option (Grid 11) := box17503_14_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1395_run0_eq : (box17503_14_gram1394_left.bind (run row17503Orientation.signs 8 0xa28582a0a28584a082a0a28582a0a25151a8)) = box17503_14_gram1395_run0 := by decide +kernel

private def box17503_14_gram1395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1395_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1395_run8 : Option (Grid 11) := box17503_14_gram1395_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1395_run8_eq : (box17503_14_gram1395_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1395_run8 := by decide +kernel

private theorem box17503_14_gram1395_run : box17503_14_gram1394_left.bind (run row17503Orientation.signs 9 0xa28582a0a28584a082a0a28582a0a25151a8) = box17503_14_gram1395_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28584a082a0a28582a0a25151a8 box17503_14_gram1395_run0_eq (box17503_14_gram1395_run8_eq)

private def box17503_14_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1395_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1395_left : Option (Grid 11) := box17503_14_gram1395_leftRows.map Grid.ofRows
private theorem box17503_14_gram1395_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1395_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1395_left := by decide +kernel

private def box17503_14_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1395_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1395_right : Option (Grid 11) := box17503_14_gram1395_rightRows.map Grid.ofRows
private theorem box17503_14_gram1395_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1395_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1395_right := by decide +kernel

private def box17503_14_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1395_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8a285918487a384a1a381a081803182a0))).map Grid.toRows)
private def box17503_14_gram1396_run0 : Option (Grid 11) := box17503_14_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1396_run0_eq : (box17503_14_gram1395_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8a285918487a384a1a381a081803182a0)) = box17503_14_gram1396_run0 := by decide +kernel

private def box17503_14_gram1396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1396_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8))).map Grid.toRows)
private def box17503_14_gram1396_run8 : Option (Grid 11) := box17503_14_gram1396_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1396_run8_eq : (box17503_14_gram1396_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8)) = box17503_14_gram1396_run8 := by decide +kernel

private def box17503_14_gram1396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1396_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981))).map Grid.toRows)
private def box17503_14_gram1396_run16 : Option (Grid 11) := box17503_14_gram1396_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1396_run16_eq : (box17503_14_gram1396_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981)) = box17503_14_gram1396_run16 := by decide +kernel

private def box17503_14_gram1396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1396_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_14_gram1396_run24 : Option (Grid 11) := box17503_14_gram1396_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1396_run24_eq : (box17503_14_gram1396_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_14_gram1396_run24 := by decide +kernel

private theorem box17503_14_gram1396_run : box17503_14_gram1395_left.bind (run row17503Orientation.signs 31 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8a285918487a384a1a381a081803182a0) = box17503_14_gram1396_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8a285918487a384a1a381a081803182a0 box17503_14_gram1396_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8 box17503_14_gram1396_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981 box17503_14_gram1396_run16_eq (box17503_14_gram1396_run24_eq)))

def box17503_14_gram1396 : Tree 11 := .close 31 0x429882a742a772969276a28592859543976287a174a154a192a172a1a981978174819381438182a042a021a053a8a285918487a384a1a381a081803182a0
private theorem box17503_14_gram1396_checked : box17503_14_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1395_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1396_run (by decide +kernel)

private def box17503_14_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1395_right.bind (run row17503Orientation.signs 8 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8a2859184908484a1a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1397_run0 : Option (Grid 11) := box17503_14_gram1397_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1397_run0_eq : (box17503_14_gram1395_right.bind (run row17503Orientation.signs 8 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8a2859184908484a1a0814081803182a0)) = box17503_14_gram1397_run0 := by decide +kernel

private def box17503_14_gram1397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1397_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8))).map Grid.toRows)
private def box17503_14_gram1397_run8 : Option (Grid 11) := box17503_14_gram1397_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1397_run8_eq : (box17503_14_gram1397_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8)) = box17503_14_gram1397_run8 := by decide +kernel

private def box17503_14_gram1397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1397_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a9419180a2859184908491a29052))).map Grid.toRows)
private def box17503_14_gram1397_run16 : Option (Grid 11) := box17503_14_gram1397_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1397_run16_eq : (box17503_14_gram1397_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a9419180a2859184908491a29052)) = box17503_14_gram1397_run16 := by decide +kernel

private def box17503_14_gram1397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1397_run16.bind (run row17503Orientation.signs 2 0xa09292a1))).map Grid.toRows)
private def box17503_14_gram1397_run24 : Option (Grid 11) := box17503_14_gram1397_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1397_run24_eq : (box17503_14_gram1397_run16.bind (run row17503Orientation.signs 2 0xa09292a1)) = box17503_14_gram1397_run24 := by decide +kernel

private theorem box17503_14_gram1397_run : box17503_14_gram1395_right.bind (run row17503Orientation.signs 26 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8a2859184908484a1a0814081803182a0) = box17503_14_gram1397_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8a2859184908484a1a0814081803182a0 box17503_14_gram1397_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8 box17503_14_gram1397_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa09292a19081a9419180a2859184908491a29052 box17503_14_gram1397_run16_eq (box17503_14_gram1397_run24_eq)))

def box17503_14_gram1397 : Tree 11 := .close 26 0xa09292a19081a9419180a2859184908491a2905292a1a981408184a082a021a0958050a8a2859184908484a1a0814081803182a0
private theorem box17503_14_gram1397_checked : box17503_14_gram1397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1395_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1397_run (by decide +kernel)

def box17503_14_gram1395 : Tree 11 := .split 9 0xa28582a0a28584a082a0a28582a0a25151a8 1 8 (140773561118213) box17503_14_gram1396 box17503_14_gram1397
private theorem box17503_14_gram1395_checked : box17503_14_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1394_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1395_run box17503_14_gram1395_left_eq box17503_14_gram1395_right_eq box17503_14_gram1396_checked box17503_14_gram1397_checked

private def box17503_14_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1394_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408184a082a0a25151a884a1a081))).map Grid.toRows)
private def box17503_14_gram1398_run0 : Option (Grid 11) := box17503_14_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1398_run0_eq : (box17503_14_gram1394_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408184a082a0a25151a884a1a081)) = box17503_14_gram1398_run0 := by decide +kernel

private def box17503_14_gram1398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1398_run0.bind (run row17503Orientation.signs 3 0xa28584a082a0))).map Grid.toRows)
private def box17503_14_gram1398_run8 : Option (Grid 11) := box17503_14_gram1398_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1398_run8_eq : (box17503_14_gram1398_run0.bind (run row17503Orientation.signs 3 0xa28584a082a0)) = box17503_14_gram1398_run8 := by decide +kernel

private theorem box17503_14_gram1398_run : box17503_14_gram1394_right.bind (run row17503Orientation.signs 11 0xa28584a082a0a285408184a082a0a25151a884a1a081) = box17503_14_gram1398_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28584a082a0a285408184a082a0a25151a884a1a081 box17503_14_gram1398_run0_eq (box17503_14_gram1398_run8_eq)

private def box17503_14_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1398_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1398_left : Option (Grid 11) := box17503_14_gram1398_leftRows.map Grid.ofRows
private theorem box17503_14_gram1398_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1398_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1398_left := by decide +kernel

private def box17503_14_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1398_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1398_right : Option (Grid 11) := box17503_14_gram1398_rightRows.map Grid.ofRows
private theorem box17503_14_gram1398_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1398_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1398_right := by decide +kernel

private def box17503_14_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1398_left.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a285918487a384a1a381a08140818731803182a0))).map Grid.toRows)
private def box17503_14_gram1399_run0 : Option (Grid 11) := box17503_14_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1399_run0_eq : (box17503_14_gram1398_left.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a285918487a384a1a381a08140818731803182a0)) = box17503_14_gram1399_run0 := by decide +kernel

private def box17503_14_gram1399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1399_run0.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a2859184))).map Grid.toRows)
private def box17503_14_gram1399_run8 : Option (Grid 11) := box17503_14_gram1399_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1399_run8_eq : (box17503_14_gram1399_run0.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a2859184)) = box17503_14_gram1399_run8 := by decide +kernel

private def box17503_14_gram1399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1399_run8.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954387a175a154a1978193814381))).map Grid.toRows)
private def box17503_14_gram1399_run16 : Option (Grid 11) := box17503_14_gram1399_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1399_run16_eq : (box17503_14_gram1399_run8.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954387a175a154a1978193814381)) = box17503_14_gram1399_run16 := by decide +kernel

private def box17503_14_gram1399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1399_run16.bind (run row17503Orientation.signs 5 0xa28772969276a2859285))).map Grid.toRows)
private def box17503_14_gram1399_run24 : Option (Grid 11) := box17503_14_gram1399_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1399_run24_eq : (box17503_14_gram1399_run16.bind (run row17503Orientation.signs 5 0xa28772969276a2859285)) = box17503_14_gram1399_run24 := by decide +kernel

private theorem box17503_14_gram1399_run : box17503_14_gram1398_left.bind (run row17503Orientation.signs 29 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a285918487a384a1a381a08140818731803182a0) = box17503_14_gram1399_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a285918487a384a1a381a08140818731803182a0 box17503_14_gram1399_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a2859184 box17503_14_gram1399_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28772969276a28592857285954387a175a154a1978193814381 box17503_14_gram1399_run16_eq (box17503_14_gram1399_run24_eq)))

def box17503_14_gram1399 : Tree 11 := .close 29 0xa28772969276a28592857285954387a175a154a197819381438184a082a075a853a871a851a8a285918487a384a1a381a08140818731803182a0
private theorem box17503_14_gram1399_checked : box17503_14_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1398_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1399_run (by decide +kernel)

private def box17503_14_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1398_right.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1400_run0 : Option (Grid 11) := box17503_14_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1400_run0_eq : (box17503_14_gram1398_right.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_14_gram1400_run0 := by decide +kernel

private def box17503_14_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1400_run0.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram1400_run8 : Option (Grid 11) := box17503_14_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1400_run8_eq : (box17503_14_gram1400_run0.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8)) = box17503_14_gram1400_run8 := by decide +kernel

private def box17503_14_gram1400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1400_run8.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a192a1a9819381))).map Grid.toRows)
private def box17503_14_gram1400_run16 : Option (Grid 11) := box17503_14_gram1400_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1400_run16_eq : (box17503_14_gram1400_run8.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a192a1a9819381)) = box17503_14_gram1400_run16 := by decide +kernel

private def box17503_14_gram1400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1400_run16.bind (run row17503Orientation.signs 3 0x809490524081))).map Grid.toRows)
private def box17503_14_gram1400_run24 : Option (Grid 11) := box17503_14_gram1400_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1400_run24_eq : (box17503_14_gram1400_run16.bind (run row17503Orientation.signs 3 0x809490524081)) = box17503_14_gram1400_run24 := by decide +kernel

private theorem box17503_14_gram1400_run : box17503_14_gram1398_right.bind (run row17503Orientation.signs 27 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_14_gram1400_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8a285918484a1a381a0814081803182a0 box17503_14_gram1400_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8 box17503_14_gram1400_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052408184a092859543958254a192a1a9819381 box17503_14_gram1400_run16_eq (box17503_14_gram1400_run24_eq)))

def box17503_14_gram1400 : Tree 11 := .close 27 0x80949052408184a092859543958254a192a1a98193814381408184a082a021a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_14_gram1400_checked : box17503_14_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1398_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1400_run (by decide +kernel)

def box17503_14_gram1398 : Tree 11 := .split 11 0xa28584a082a0a285408184a082a0a25151a884a1a081 1 8 (140773561118213) box17503_14_gram1399 box17503_14_gram1400
private theorem box17503_14_gram1398_checked : box17503_14_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1394_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1398_run box17503_14_gram1398_left_eq box17503_14_gram1398_right_eq box17503_14_gram1399_checked box17503_14_gram1400_checked

def box17503_14_gram1394 : Tree 11 := .split 5 0x904151a4918484a1a041 8 10 (-65054350993799) box17503_14_gram1395 box17503_14_gram1398
private theorem box17503_14_gram1394_checked : box17503_14_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1390_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1394_run box17503_14_gram1394_left_eq box17503_14_gram1394_right_eq box17503_14_gram1395_checked box17503_14_gram1398_checked

def box17503_14_gram1390 : Tree 11 := .split 6 0xa0814081a08384a1a3818031 1 10 (114367572421611) box17503_14_gram1391 box17503_14_gram1394
private theorem box17503_14_gram1390_checked : box17503_14_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1386_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1390_run box17503_14_gram1390_left_eq box17503_14_gram1390_right_eq box17503_14_gram1391_checked box17503_14_gram1394_checked

def box17503_14_gram1386 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram1387 box17503_14_gram1390
private theorem box17503_14_gram1386_checked : box17503_14_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1366_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1386_run box17503_14_gram1386_left_eq box17503_14_gram1386_right_eq box17503_14_gram1387_checked box17503_14_gram1390_checked

def box17503_14_gram1366 : Tree 11 := .split 0 0x0 8 10 (-77382656350752) box17503_14_gram1367 box17503_14_gram1386
theorem box17503_14_gram1366_checked : box17503_14_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1365_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1366_run box17503_14_gram1366_left_eq box17503_14_gram1366_right_eq box17503_14_gram1367_checked box17503_14_gram1386_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
