module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram1009_run : box17503_3_gram1008_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1008_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1008_left

private def box17503_3_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1008_left 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram1009_left : Option (Grid 11) := box17503_3_gram1009_leftRows.map Grid.ofRows
private theorem box17503_3_gram1009_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1008_left 0 0 1 10 (170209619367749) false = box17503_3_gram1009_left := by decide +kernel

private def box17503_3_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1008_left 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram1009_right : Option (Grid 11) := box17503_3_gram1009_rightRows.map Grid.ofRows
private theorem box17503_3_gram1009_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1008_left 0 0 1 10 (170209619367749) true = box17503_3_gram1009_right := by decide +kernel

private theorem box17503_3_gram1010_run : box17503_3_gram1009_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1009_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1009_left

private def box17503_3_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1009_left 0 0 8 10 (-15844170408248) false).map Grid.toRows)
private def box17503_3_gram1010_left : Option (Grid 11) := box17503_3_gram1010_leftRows.map Grid.ofRows
private theorem box17503_3_gram1010_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1009_left 0 0 8 10 (-15844170408248) false = box17503_3_gram1010_left := by decide +kernel

private def box17503_3_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1009_left 0 0 8 10 (-15844170408248) true).map Grid.toRows)
private def box17503_3_gram1010_right : Option (Grid 11) := box17503_3_gram1010_rightRows.map Grid.ofRows
private theorem box17503_3_gram1010_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1009_left 0 0 8 10 (-15844170408248) true = box17503_3_gram1010_right := by decide +kernel

private theorem box17503_3_gram1011_run : box17503_3_gram1010_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1010_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1010_left

private def box17503_3_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1010_left 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram1011_left : Option (Grid 11) := box17503_3_gram1011_leftRows.map Grid.ofRows
private theorem box17503_3_gram1011_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1010_left 0 0 1 8 (121256414159129) false = box17503_3_gram1011_left := by decide +kernel

private def box17503_3_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1010_left 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram1011_right : Option (Grid 11) := box17503_3_gram1011_rightRows.map Grid.ofRows
private theorem box17503_3_gram1011_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1010_left 0 0 1 8 (121256414159129) true = box17503_3_gram1011_right := by decide +kernel

private def box17503_3_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1011_left.bind (run row17503Orientation.signs 8 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310431050a891a490a440a1a981a0818031))).map Grid.toRows)
private def box17503_3_gram1012_run0 : Option (Grid 11) := box17503_3_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1012_run0_eq : (box17503_3_gram1011_left.bind (run row17503Orientation.signs 8 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310431050a891a490a440a1a981a0818031)) = box17503_3_gram1012_run0 := by decide +kernel

private def box17503_3_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1012_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310))).map Grid.toRows)
private def box17503_3_gram1012_run8 : Option (Grid 11) := box17503_3_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1012_run8_eq : (box17503_3_gram1012_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310)) = box17503_3_gram1012_run8 := by decide +kernel

private def box17503_3_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1012_run8.bind (run row17503Orientation.signs 8 0x809490529231403132a021a0958021a8a285))).map Grid.toRows)
private def box17503_3_gram1012_run16 : Option (Grid 11) := box17503_3_gram1012_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1012_run16_eq : (box17503_3_gram1012_run8.bind (run row17503Orientation.signs 8 0x809490529231403132a021a0958021a8a285)) = box17503_3_gram1012_run16 := by decide +kernel

private def box17503_3_gram1012_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1012_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_3_gram1012_run24 : Option (Grid 11) := box17503_3_gram1012_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1012_run24_eq : (box17503_3_gram1012_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_3_gram1012_run24 := by decide +kernel

private theorem box17503_3_gram1012_run : box17503_3_gram1011_left.bind (run row17503Orientation.signs 25 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310431050a891a490a440a1a981a0818031) = box17503_3_gram1012_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310431050a891a490a440a1a981a0818031 box17503_3_gram1012_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310 box17503_3_gram1012_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529231403132a021a0958021a8a285 box17503_3_gram1012_run16_eq (box17503_3_gram1012_run24_eq)))

def box17503_3_gram1012 : Tree 11 := .close 25 0x809490529231403132a021a0958021a8a285918490849381438184a082a0a250a310431050a891a490a440a1a981a0818031
private theorem box17503_3_gram1012_checked : box17503_3_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1011_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1012_run (by decide +kernel)

private def box17503_3_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1011_right.bind (run row17503Orientation.signs 7 0x51a49031918484a19381a0818031))).map Grid.toRows)
private def box17503_3_gram1013_run0 : Option (Grid 11) := box17503_3_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1013_run0_eq : (box17503_3_gram1011_right.bind (run row17503Orientation.signs 7 0x51a49031918484a19381a0818031)) = box17503_3_gram1013_run0 := by decide +kernel

private theorem box17503_3_gram1013_run : box17503_3_gram1011_right.bind (run row17503Orientation.signs 7 0x51a49031918484a19381a0818031) = box17503_3_gram1013_run0 :=
  box17503_3_gram1013_run0_eq

private def box17503_3_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1013_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram1013_left : Option (Grid 11) := box17503_3_gram1013_leftRows.map Grid.ofRows
private theorem box17503_3_gram1013_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1013_run0 0 0 1 10 (157345831954457) false = box17503_3_gram1013_left := by decide +kernel

private def box17503_3_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1013_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram1013_right : Option (Grid 11) := box17503_3_gram1013_rightRows.map Grid.ofRows
private theorem box17503_3_gram1013_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1013_run0 0 0 1 10 (157345831954457) true = box17503_3_gram1013_right := by decide +kernel

private def box17503_3_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1013_left.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a09580918490844381a25184a0431051a850a840a1a081))).map Grid.toRows)
private def box17503_3_gram1014_run0 : Option (Grid 11) := box17503_3_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1014_run0_eq : (box17503_3_gram1013_left.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a09580918490844381a25184a0431051a850a840a1a081)) = box17503_3_gram1014_run0 := by decide +kernel

private def box17503_3_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1014_run0.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a0958091849084))).map Grid.toRows)
private def box17503_3_gram1014_run8 : Option (Grid 11) := box17503_3_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1014_run8_eq : (box17503_3_gram1014_run0.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a0958091849084)) = box17503_3_gram1014_run8 := by decide +kernel

private def box17503_3_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1014_run8.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a032404298a2859285))).map Grid.toRows)
private def box17503_3_gram1014_run16 : Option (Grid 11) := box17503_3_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1014_run16_eq : (box17503_3_gram1014_run8.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a032404298a2859285)) = box17503_3_gram1014_run16 := by decide +kernel

private def box17503_3_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1014_run16.bind (run row17503Orientation.signs 3 0x321021a43294))).map Grid.toRows)
private def box17503_3_gram1014_run24 : Option (Grid 11) := box17503_3_gram1014_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1014_run24_eq : (box17503_3_gram1014_run16.bind (run row17503Orientation.signs 3 0x321021a43294)) = box17503_3_gram1014_run24 := by decide +kernel

private theorem box17503_3_gram1014_run : box17503_3_gram1013_left.bind (run row17503Orientation.signs 27 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a09580918490844381a25184a0431051a850a840a1a081) = box17503_3_gram1014_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a09580918490844381a25184a0431051a850a840a1a081 box17503_3_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a0958091849084 box17503_3_gram1014_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a432944293924342a021a032404298a2859285 box17503_3_gram1014_run16_eq (box17503_3_gram1014_run24_eq)))

def box17503_3_gram1014 : Tree 11 := .close 27 0x321021a432944293924342a021a032404298a285928582a042a0a285938182a09580918490844381a25184a0431051a850a840a1a081
private theorem box17503_3_gram1014_checked : box17503_3_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1013_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1014_run (by decide +kernel)

private def box17503_3_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1013_right.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a851a49184908484a154a140a1a381a041))).map Grid.toRows)
private def box17503_3_gram1015_run0 : Option (Grid 11) := box17503_3_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1015_run0_eq : (box17503_3_gram1013_right.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a851a49184908484a154a140a1a381a041)) = box17503_3_gram1015_run0 := by decide +kernel

private def box17503_3_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1015_run0.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a8))).map Grid.toRows)
private def box17503_3_gram1015_run8 : Option (Grid 11) := box17503_3_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1015_run8_eq : (box17503_3_gram1015_run0.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a8)) = box17503_3_gram1015_run8 := by decide +kernel

private def box17503_3_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1015_run8.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0))).map Grid.toRows)
private def box17503_3_gram1015_run16 : Option (Grid 11) := box17503_3_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1015_run16_eq : (box17503_3_gram1015_run8.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0)) = box17503_3_gram1015_run16 := by decide +kernel

private def box17503_3_gram1015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1015_run16.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a03240))).map Grid.toRows)
private def box17503_3_gram1015_run24 : Option (Grid 11) := box17503_3_gram1015_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1015_run24_eq : (box17503_3_gram1015_run16.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a03240)) = box17503_3_gram1015_run24 := by decide +kernel

private def box17503_3_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1015_run24.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a0))).map Grid.toRows)
private def box17503_3_gram1015_run32 : Option (Grid 11) := box17503_3_gram1015_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1015_run32_eq : (box17503_3_gram1015_run24.bind (run row17503Orientation.signs 8 0x321021a43294429342a193819231321091a421a4a98221a0)) = box17503_3_gram1015_run32 := by decide +kernel

private def box17503_3_gram1015_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1015_run32.bind (run row17503Orientation.signs 4 0x321021a432944293))).map Grid.toRows)
private def box17503_3_gram1015_run40 : Option (Grid 11) := box17503_3_gram1015_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1015_run40_eq : (box17503_3_gram1015_run32.bind (run row17503Orientation.signs 4 0x321021a432944293)) = box17503_3_gram1015_run40 := by decide +kernel

private theorem box17503_3_gram1015_run : box17503_3_gram1013_right.bind (run row17503Orientation.signs 44 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a851a49184908484a154a140a1a381a041) = box17503_3_gram1015_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a851a49184908484a154a140a1a381a041 box17503_3_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a8 box17503_3_gram1015_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0 box17503_3_gram1015_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a03240 box17503_3_gram1015_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a43294429342a193819231321091a421a4a98221a0 box17503_3_gram1015_run32_eq (box17503_3_gram1015_run40_eq)))))

def box17503_3_gram1015 : Tree 11 := .close 44 0x321021a43294429342a193819231321091a421a4a98221a04298a2859243923182a042a021a0324032a84298a285928582a042a0a28582a0958050a850a1a98193814381a25151a851a49184908484a154a140a1a381a041
private theorem box17503_3_gram1015_checked : box17503_3_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1013_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1015_run (by decide +kernel)

def box17503_3_gram1013 : Tree 11 := .split 7 0x51a49031918484a19381a0818031 1 10 (157345831954457) box17503_3_gram1014 box17503_3_gram1015
private theorem box17503_3_gram1013_checked : box17503_3_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1011_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1013_run box17503_3_gram1013_left_eq box17503_3_gram1013_right_eq box17503_3_gram1014_checked box17503_3_gram1015_checked

def box17503_3_gram1011 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram1012 box17503_3_gram1013
private theorem box17503_3_gram1011_checked : box17503_3_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1010_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1011_run box17503_3_gram1011_left_eq box17503_3_gram1011_right_eq box17503_3_gram1012_checked box17503_3_gram1013_checked

private def box17503_3_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1010_right.bind (run row17503Orientation.signs 3 0x40a1a081a083))).map Grid.toRows)
private def box17503_3_gram1016_run0 : Option (Grid 11) := box17503_3_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1016_run0_eq : (box17503_3_gram1010_right.bind (run row17503Orientation.signs 3 0x40a1a081a083)) = box17503_3_gram1016_run0 := by decide +kernel

private theorem box17503_3_gram1016_run : box17503_3_gram1010_right.bind (run row17503Orientation.signs 3 0x40a1a081a083) = box17503_3_gram1016_run0 :=
  box17503_3_gram1016_run0_eq

private def box17503_3_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1016_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram1016_left : Option (Grid 11) := box17503_3_gram1016_leftRows.map Grid.ofRows
private theorem box17503_3_gram1016_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1016_run0 0 0 1 8 (121256414159129) false = box17503_3_gram1016_left := by decide +kernel

private def box17503_3_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1016_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram1016_right : Option (Grid 11) := box17503_3_gram1016_rightRows.map Grid.ofRows
private theorem box17503_3_gram1016_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1016_run0 0 0 1 8 (121256414159129) true = box17503_3_gram1016_right := by decide +kernel

private def box17503_3_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1016_left.bind (run row17503Orientation.signs 8 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840a3104310a2104381a0814081803184a0))).map Grid.toRows)
private def box17503_3_gram1017_run0 : Option (Grid 11) := box17503_3_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1017_run0_eq : (box17503_3_gram1016_left.bind (run row17503Orientation.signs 8 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840a3104310a2104381a0814081803184a0)) = box17503_3_gram1017_run0 := by decide +kernel

private def box17503_3_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1017_run0.bind (run row17503Orientation.signs 8 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840))).map Grid.toRows)
private def box17503_3_gram1017_run8 : Option (Grid 11) := box17503_3_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1017_run8_eq : (box17503_3_gram1017_run0.bind (run row17503Orientation.signs 8 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840)) = box17503_3_gram1017_run8 := by decide +kernel

private def box17503_3_gram1017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1017_run8.bind (run row17503Orientation.signs 8 0x60736392609290629041923132a02130321070a8a2859384918487a3))).map Grid.toRows)
private def box17503_3_gram1017_run16 : Option (Grid 11) := box17503_3_gram1017_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1017_run16_eq : (box17503_3_gram1017_run8.bind (run row17503Orientation.signs 8 0x60736392609290629041923132a02130321070a8a2859384918487a3)) = box17503_3_gram1017_run16 := by decide +kernel

private def box17503_3_gram1017_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1017_run16.bind (run row17503Orientation.signs 6 0x607363926092906290419231))).map Grid.toRows)
private def box17503_3_gram1017_run24 : Option (Grid 11) := box17503_3_gram1017_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1017_run24_eq : (box17503_3_gram1017_run16.bind (run row17503Orientation.signs 6 0x607363926092906290419231)) = box17503_3_gram1017_run24 := by decide +kernel

private theorem box17503_3_gram1017_run : box17503_3_gram1016_left.bind (run row17503Orientation.signs 30 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840a3104310a2104381a0814081803184a0) = box17503_3_gram1017_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840a3104310a2104381a0814081803184a0 box17503_3_gram1017_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840 box17503_3_gram1017_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x60736392609290629041923132a02130321070a8a2859384918487a3 box17503_3_gram1017_run16_eq (box17503_3_gram1017_run24_eq)))

def box17503_3_gram1017 : Tree 11 := .close 30 0x60736392609290629041923132a02130321070a8a2859384918487a34381403184a082a021a0a380a180a840a3104310a2104381a0814081803184a0
private theorem box17503_3_gram1017_checked : box17503_3_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1016_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1017_run (by decide +kernel)

private def box17503_3_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1016_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_3_gram1018_run0 : Option (Grid 11) := box17503_3_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1018_run0_eq : (box17503_3_gram1016_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_3_gram1018_run0 := by decide +kernel

private theorem box17503_3_gram1018_run : box17503_3_gram1016_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_3_gram1018_run0 :=
  box17503_3_gram1018_run0_eq

private def box17503_3_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1018_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram1018_left : Option (Grid 11) := box17503_3_gram1018_leftRows.map Grid.ofRows
private theorem box17503_3_gram1018_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1018_run0 0 0 1 10 (157345831954457) false = box17503_3_gram1018_left := by decide +kernel

private def box17503_3_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1018_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram1018_right : Option (Grid 11) := box17503_3_gram1018_rightRows.map Grid.ofRows
private theorem box17503_3_gram1018_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1018_run0 0 0 1 10 (157345831954457) true = box17503_3_gram1018_right := by decide +kernel

private def box17503_3_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1018_left.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380a840a3104310918440a1a981a08184a0))).map Grid.toRows)
private def box17503_3_gram1019_run0 : Option (Grid 11) := box17503_3_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1019_run0_eq : (box17503_3_gram1018_left.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380a840a3104310918440a1a981a08184a0)) = box17503_3_gram1019_run0 := by decide +kernel

private def box17503_3_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1019_run0.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380))).map Grid.toRows)
private def box17503_3_gram1019_run8 : Option (Grid 11) := box17503_3_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1019_run8_eq : (box17503_3_gram1019_run0.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380)) = box17503_3_gram1019_run8 := by decide +kernel

private def box17503_3_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1019_run8.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341))).map Grid.toRows)
private def box17503_3_gram1019_run16 : Option (Grid 11) := box17503_3_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1019_run16_eq : (box17503_3_gram1019_run8.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341)) = box17503_3_gram1019_run16 := by decide +kernel

private def box17503_3_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1019_run16.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231))).map Grid.toRows)
private def box17503_3_gram1019_run24 : Option (Grid 11) := box17503_3_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1019_run24_eq : (box17503_3_gram1019_run16.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231)) = box17503_3_gram1019_run24 := by decide +kernel

private def box17503_3_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1019_run24.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a840))).map Grid.toRows)
private def box17503_3_gram1019_run32 : Option (Grid 11) := box17503_3_gram1019_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1019_run32_eq : (box17503_3_gram1019_run24.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a82187729697837183a94387a193819271a941a840)) = box17503_3_gram1019_run32 := by decide +kernel

private def box17503_3_gram1019_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1019_run32.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a821877296))).map Grid.toRows)
private def box17503_3_gram1019_run40 : Option (Grid 11) := box17503_3_gram1019_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1019_run40_eq : (box17503_3_gram1019_run32.bind (run row17503Orientation.signs 8 0x90626032329190312130321093a821877296)) = box17503_3_gram1019_run40 := by decide +kernel

private def box17503_3_gram1019_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1019_run40.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_3_gram1019_run48 : Option (Grid 11) := box17503_3_gram1019_run48Rows.map Grid.ofRows
private theorem box17503_3_gram1019_run48_eq : (box17503_3_gram1019_run40.bind (run row17503Orientation.signs 1 0x9062)) = box17503_3_gram1019_run48 := by decide +kernel

private theorem box17503_3_gram1019_run : box17503_3_gram1018_left.bind (run row17503Orientation.signs 49 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380a840a3104310918440a1a981a08184a0) = box17503_3_gram1019_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380a840a3104310918440a1a981a08184a0 box17503_3_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380 box17503_3_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341 box17503_3_gram1019_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231 box17503_3_gram1019_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x90626032329190312130321093a82187729697837183a94387a193819271a941a840 box17503_3_gram1019_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x90626032329190312130321093a821877296 box17503_3_gram1019_run40_eq (box17503_3_gram1019_run48_eq))))))

def box17503_3_gram1019 : Tree 11 := .close 49 0x90626032329190312130321093a82187729697837183a94387a193819271a941a84043107296918487a397819271a3419231403184a04310729687a397819381a341923140314398918487a3938184a0a380a840a3104310918440a1a981a08184a0
private theorem box17503_3_gram1019_checked : box17503_3_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1018_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1019_run (by decide +kernel)

private def box17503_3_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1018_right.bind (run row17503Orientation.signs 8 0x9381a25151a49184438184a0431054a851a840a1a04184a0))).map Grid.toRows)
private def box17503_3_gram1020_run0 : Option (Grid 11) := box17503_3_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1020_run0_eq : (box17503_3_gram1018_right.bind (run row17503Orientation.signs 8 0x9381a25151a49184438184a0431054a851a840a1a04184a0)) = box17503_3_gram1020_run0 := by decide +kernel

private def box17503_3_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1020_run0.bind (run row17503Orientation.signs 4 0x9381a25151a49184))).map Grid.toRows)
private def box17503_3_gram1020_run8 : Option (Grid 11) := box17503_3_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1020_run8_eq : (box17503_3_gram1020_run0.bind (run row17503Orientation.signs 4 0x9381a25151a49184)) = box17503_3_gram1020_run8 := by decide +kernel

private theorem box17503_3_gram1020_run : box17503_3_gram1018_right.bind (run row17503Orientation.signs 12 0x9381a25151a49184438184a0431054a851a840a1a04184a0) = box17503_3_gram1020_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9381a25151a49184438184a0431054a851a840a1a04184a0 box17503_3_gram1020_run0_eq (box17503_3_gram1020_run8_eq)

private def box17503_3_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1020_run8 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1020_left : Option (Grid 11) := box17503_3_gram1020_leftRows.map Grid.ofRows
private theorem box17503_3_gram1020_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1020_run8 0 0 8 10 (-2980382994956) false = box17503_3_gram1020_left := by decide +kernel

private def box17503_3_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1020_run8 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1020_right : Option (Grid 11) := box17503_3_gram1020_rightRows.map Grid.ofRows
private theorem box17503_3_gram1020_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1020_run8 0 0 8 10 (-2980382994956) true = box17503_3_gram1020_right := by decide +kernel

private def box17503_3_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1020_left.bind (run row17503Orientation.signs 8 0x60736392609290626032923121a032404298a2859231903182a042a032a070a8a28587a3a38182a0a380))).map Grid.toRows)
private def box17503_3_gram1021_run0 : Option (Grid 11) := box17503_3_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1021_run0_eq : (box17503_3_gram1020_left.bind (run row17503Orientation.signs 8 0x60736392609290626032923121a032404298a2859231903182a042a032a070a8a28587a3a38182a0a380)) = box17503_3_gram1021_run0 := by decide +kernel

private def box17503_3_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1021_run0.bind (run row17503Orientation.signs 8 0x60736392609290626032923121a032404298a2859231903182a0))).map Grid.toRows)
private def box17503_3_gram1021_run8 : Option (Grid 11) := box17503_3_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1021_run8_eq : (box17503_3_gram1021_run0.bind (run row17503Orientation.signs 8 0x60736392609290626032923121a032404298a2859231903182a0)) = box17503_3_gram1021_run8 := by decide +kernel

private def box17503_3_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1021_run8.bind (run row17503Orientation.signs 5 0x60736392609290626032))).map Grid.toRows)
private def box17503_3_gram1021_run16 : Option (Grid 11) := box17503_3_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1021_run16_eq : (box17503_3_gram1021_run8.bind (run row17503Orientation.signs 5 0x60736392609290626032)) = box17503_3_gram1021_run16 := by decide +kernel

private theorem box17503_3_gram1021_run : box17503_3_gram1020_left.bind (run row17503Orientation.signs 21 0x60736392609290626032923121a032404298a2859231903182a042a032a070a8a28587a3a38182a0a380) = box17503_3_gram1021_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x60736392609290626032923121a032404298a2859231903182a042a032a070a8a28587a3a38182a0a380 box17503_3_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x60736392609290626032923121a032404298a2859231903182a0 box17503_3_gram1021_run8_eq (box17503_3_gram1021_run16_eq))

def box17503_3_gram1021 : Tree 11 := .close 21 0x60736392609290626032923121a032404298a2859231903182a042a032a070a8a28587a3a38182a0a380
private theorem box17503_3_gram1021_checked : box17503_3_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1020_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1021_run (by decide +kernel)

private def box17503_3_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1020_right.bind (run row17503Orientation.signs 8 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a082a0a380a840431051a850a840a8a081))).map Grid.toRows)
private def box17503_3_gram1022_run0 : Option (Grid 11) := box17503_3_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1022_run0_eq : (box17503_3_gram1020_right.bind (run row17503Orientation.signs 8 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a082a0a380a840431051a850a840a8a081)) = box17503_3_gram1022_run0 := by decide +kernel

private def box17503_3_gram1022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1022_run0.bind (run row17503Orientation.signs 8 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a0))).map Grid.toRows)
private def box17503_3_gram1022_run8 : Option (Grid 11) := box17503_3_gram1022_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1022_run8_eq : (box17503_3_gram1022_run0.bind (run row17503Orientation.signs 8 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a0)) = box17503_3_gram1022_run8 := by decide +kernel

private def box17503_3_gram1022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1022_run8.bind (run row17503Orientation.signs 8 0x905295a192a095a890a8928595a451a450a4))).map Grid.toRows)
private def box17503_3_gram1022_run16 : Option (Grid 11) := box17503_3_gram1022_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1022_run16_eq : (box17503_3_gram1022_run8.bind (run row17503Orientation.signs 8 0x905295a192a095a890a8928595a451a450a4)) = box17503_3_gram1022_run16 := by decide +kernel

private def box17503_3_gram1022_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1022_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_3_gram1022_run24 : Option (Grid 11) := box17503_3_gram1022_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1022_run24_eq : (box17503_3_gram1022_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_3_gram1022_run24 := by decide +kernel

private theorem box17503_3_gram1022_run : box17503_3_gram1020_right.bind (run row17503Orientation.signs 25 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a082a0a380a840431051a850a840a8a081) = box17503_3_gram1022_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a082a0a380a840431051a850a840a8a081 box17503_3_gram1022_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a0 box17503_3_gram1022_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a095a890a8928595a451a450a4 box17503_3_gram1022_run16_eq (box17503_3_gram1022_run24_eq)))

def box17503_3_gram1022 : Tree 11 := .close 25 0x905295a192a095a890a8928595a451a450a4a9849184a943a981a251903184a054a082a0a380a840431051a850a840a8a081
private theorem box17503_3_gram1022_checked : box17503_3_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1020_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1022_run (by decide +kernel)

def box17503_3_gram1020 : Tree 11 := .split 12 0x9381a25151a49184438184a0431054a851a840a1a04184a0 8 10 (-2980382994956) box17503_3_gram1021 box17503_3_gram1022
private theorem box17503_3_gram1020_checked : box17503_3_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1018_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1020_run box17503_3_gram1020_left_eq box17503_3_gram1020_right_eq box17503_3_gram1021_checked box17503_3_gram1022_checked

def box17503_3_gram1018 : Tree 11 := .split 2 0xa0818031 1 10 (157345831954457) box17503_3_gram1019 box17503_3_gram1020
private theorem box17503_3_gram1018_checked : box17503_3_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1016_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1018_run box17503_3_gram1018_left_eq box17503_3_gram1018_right_eq box17503_3_gram1019_checked box17503_3_gram1020_checked

def box17503_3_gram1016 : Tree 11 := .split 3 0x40a1a081a083 1 8 (121256414159129) box17503_3_gram1017 box17503_3_gram1018
private theorem box17503_3_gram1016_checked : box17503_3_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1010_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1016_run box17503_3_gram1016_left_eq box17503_3_gram1016_right_eq box17503_3_gram1017_checked box17503_3_gram1018_checked

def box17503_3_gram1010 : Tree 11 := .split 0 0x0 8 10 (-15844170408248) box17503_3_gram1011 box17503_3_gram1016
private theorem box17503_3_gram1010_checked : box17503_3_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1009_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1010_run box17503_3_gram1010_left_eq box17503_3_gram1010_right_eq box17503_3_gram1011_checked box17503_3_gram1016_checked

private def box17503_3_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1009_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram1023_run0 : Option (Grid 11) := box17503_3_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1023_run0_eq : (box17503_3_gram1009_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram1023_run0 := by decide +kernel

private theorem box17503_3_gram1023_run : box17503_3_gram1009_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram1023_run0 :=
  box17503_3_gram1023_run0_eq

private def box17503_3_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1023_run0 0 0 8 10 (-15844170408248) false).map Grid.toRows)
private def box17503_3_gram1023_left : Option (Grid 11) := box17503_3_gram1023_leftRows.map Grid.ofRows
private theorem box17503_3_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1023_run0 0 0 8 10 (-15844170408248) false = box17503_3_gram1023_left := by decide +kernel

private def box17503_3_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1023_run0 0 0 8 10 (-15844170408248) true).map Grid.toRows)
private def box17503_3_gram1023_right : Option (Grid 11) := box17503_3_gram1023_rightRows.map Grid.ofRows
private theorem box17503_3_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1023_run0 0 0 8 10 (-15844170408248) true = box17503_3_gram1023_right := by decide +kernel

private theorem box17503_3_gram1024_run : box17503_3_gram1023_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1023_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1023_left

private def box17503_3_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1023_left 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram1024_left : Option (Grid 11) := box17503_3_gram1024_leftRows.map Grid.ofRows
private theorem box17503_3_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1023_left 0 0 1 8 (121256414159129) false = box17503_3_gram1024_left := by decide +kernel

private def box17503_3_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1023_left 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram1024_right : Option (Grid 11) := box17503_3_gram1024_rightRows.map Grid.ofRows
private theorem box17503_3_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1023_left 0 0 1 8 (121256414159129) true = box17503_3_gram1024_right := by decide +kernel

private def box17503_3_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1024_left.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081904184a082a0918484a1a08140818031))).map Grid.toRows)
private def box17503_3_gram1025_run0 : Option (Grid 11) := box17503_3_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1025_run0_eq : (box17503_3_gram1024_left.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081904184a082a0918484a1a08140818031)) = box17503_3_gram1025_run0 := by decide +kernel

private def box17503_3_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1025_run0.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081))).map Grid.toRows)
private def box17503_3_gram1025_run8 : Option (Grid 11) := box17503_3_gram1025_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1025_run8_eq : (box17503_3_gram1025_run0.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081)) = box17503_3_gram1025_run8 := by decide +kernel

private def box17503_3_gram1025_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1025_run8.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a29582938143819081923182a042a021a0))).map Grid.toRows)
private def box17503_3_gram1025_run16 : Option (Grid 11) := box17503_3_gram1025_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1025_run16_eq : (box17503_3_gram1025_run8.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a29582938143819081923182a042a021a0)) = box17503_3_gram1025_run16 := by decide +kernel

private def box17503_3_gram1025_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1025_run16.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a2))).map Grid.toRows)
private def box17503_3_gram1025_run24 : Option (Grid 11) := box17503_3_gram1025_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1025_run24_eq : (box17503_3_gram1025_run16.bind (run row17503Orientation.signs 8 0x8094905292319580324050a8429850a2)) = box17503_3_gram1025_run24 := by decide +kernel

private theorem box17503_3_gram1025_run : box17503_3_gram1024_left.bind (run row17503Orientation.signs 32 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081904184a082a0918484a1a08140818031) = box17503_3_gram1025_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081904184a082a0918484a1a08140818031 box17503_3_gram1025_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081 box17503_3_gram1025_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292319580324050a8429850a29582938143819081923182a042a021a0 box17503_3_gram1025_run16_eq (box17503_3_gram1025_run24_eq)))

def box17503_3_gram1025 : Tree 11 := .close 32 0x8094905292319580324050a8429850a29582938143819081923182a042a021a03280a28582a0a2859184908493814081904184a082a0918484a1a08140818031
private theorem box17503_3_gram1025_checked : box17503_3_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1024_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1025_run (by decide +kernel)

private def box17503_3_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1024_right.bind (run row17503Orientation.signs 5 0x51a484a051a8a0818031))).map Grid.toRows)
private def box17503_3_gram1026_run0 : Option (Grid 11) := box17503_3_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1026_run0_eq : (box17503_3_gram1024_right.bind (run row17503Orientation.signs 5 0x51a484a051a8a0818031)) = box17503_3_gram1026_run0 := by decide +kernel

private theorem box17503_3_gram1026_run : box17503_3_gram1024_right.bind (run row17503Orientation.signs 5 0x51a484a051a8a0818031) = box17503_3_gram1026_run0 :=
  box17503_3_gram1026_run0_eq

private def box17503_3_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1026_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram1026_left : Option (Grid 11) := box17503_3_gram1026_leftRows.map Grid.ofRows
private theorem box17503_3_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1026_run0 0 0 1 10 (183073406781041) false = box17503_3_gram1026_left := by decide +kernel

private def box17503_3_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1026_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram1026_right : Option (Grid 11) := box17503_3_gram1026_rightRows.map Grid.ofRows
private theorem box17503_3_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1026_run0 0 0 1 10 (183073406781041) true = box17503_3_gram1026_right := by decide +kernel

private def box17503_3_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1026_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a193814381904182a0a31051a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_3_gram1027_run0 : Option (Grid 11) := box17503_3_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1027_run0_eq : (box17503_3_gram1026_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a193814381904182a0a31051a851a4918484a154a140a1a081)) = box17503_3_gram1027_run0 := by decide +kernel

private def box17503_3_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1027_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a193814381904182a0))).map Grid.toRows)
private def box17503_3_gram1027_run8 : Option (Grid 11) := box17503_3_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1027_run8_eq : (box17503_3_gram1027_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a193814381904182a0)) = box17503_3_gram1027_run8 := by decide +kernel

private def box17503_3_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1027_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_3_gram1027_run16 : Option (Grid 11) := box17503_3_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1027_run16_eq : (box17503_3_gram1027_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_3_gram1027_run16 := by decide +kernel

private theorem box17503_3_gram1027_run : box17503_3_gram1026_left.bind (run row17503Orientation.signs 17 0x82a0a28582a0a28550a193814381904182a0a31051a851a4918484a154a140a1a081) = box17503_3_gram1027_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a0a28582a0a28550a193814381904182a0a31051a851a4918484a154a140a1a081 box17503_3_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a0a28582a0a28550a193814381904182a0 box17503_3_gram1027_run8_eq (box17503_3_gram1027_run16_eq))

private def box17503_3_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1027_run16 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1027_left : Option (Grid 11) := box17503_3_gram1027_leftRows.map Grid.ofRows
private theorem box17503_3_gram1027_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1027_run16 0 0 8 10 (-28707957821540) false = box17503_3_gram1027_left := by decide +kernel

private def box17503_3_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1027_run16 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1027_right : Option (Grid 11) := box17503_3_gram1027_rightRows.map Grid.ofRows
private theorem box17503_3_gram1027_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1027_run16 0 0 8 10 (-28707957821540) true = box17503_3_gram1027_right := by decide +kernel

private def box17503_3_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1027_left.bind (run row17503Orientation.signs 8 0x84104098905292a892859543a981938191a4a98090529285954354a153a851a850a8a285a981))).map Grid.toRows)
private def box17503_3_gram1028_run0 : Option (Grid 11) := box17503_3_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1028_run0_eq : (box17503_3_gram1027_left.bind (run row17503Orientation.signs 8 0x84104098905292a892859543a981938191a4a98090529285954354a153a851a850a8a285a981)) = box17503_3_gram1028_run0 := by decide +kernel

private def box17503_3_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1028_run0.bind (run row17503Orientation.signs 8 0x84104098905292a892859543a981938191a4a9809052))).map Grid.toRows)
private def box17503_3_gram1028_run8 : Option (Grid 11) := box17503_3_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1028_run8_eq : (box17503_3_gram1028_run0.bind (run row17503Orientation.signs 8 0x84104098905292a892859543a981938191a4a9809052)) = box17503_3_gram1028_run8 := by decide +kernel

private def box17503_3_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1028_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_3_gram1028_run16 : Option (Grid 11) := box17503_3_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1028_run16_eq : (box17503_3_gram1028_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_3_gram1028_run16 := by decide +kernel

private theorem box17503_3_gram1028_run : box17503_3_gram1027_left.bind (run row17503Orientation.signs 19 0x84104098905292a892859543a981938191a4a98090529285954354a153a851a850a8a285a981) = box17503_3_gram1028_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x84104098905292a892859543a981938191a4a98090529285954354a153a851a850a8a285a981 box17503_3_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098905292a892859543a981938191a4a9809052 box17503_3_gram1028_run8_eq (box17503_3_gram1028_run16_eq))

def box17503_3_gram1028 : Tree 11 := .close 19 0x84104098905292a892859543a981938191a4a98090529285954354a153a851a850a8a285a981
private theorem box17503_3_gram1028_checked : box17503_3_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1027_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1028_run (by decide +kernel)

private def box17503_3_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1027_right.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a0431053a851a850a884a140a1a081))).map Grid.toRows)
private def box17503_3_gram1029_run0 : Option (Grid 11) := box17503_3_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1029_run0_eq : (box17503_3_gram1027_right.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a0431053a851a850a884a140a1a081)) = box17503_3_gram1029_run0 := by decide +kernel

private def box17503_3_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1029_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a14381))).map Grid.toRows)
private def box17503_3_gram1029_run8 : Option (Grid 11) := box17503_3_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1029_run8_eq : (box17503_3_gram1029_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a14381)) = box17503_3_gram1029_run8 := by decide +kernel

private theorem box17503_3_gram1029_run : box17503_3_gram1027_right.bind (run row17503Orientation.signs 14 0x809490529285954354a1438182a0431053a851a850a884a140a1a081) = box17503_3_gram1029_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490529285954354a1438182a0431053a851a850a884a140a1a081 box17503_3_gram1029_run0_eq (box17503_3_gram1029_run8_eq)

def box17503_3_gram1029 : Tree 11 := .close 14 0x809490529285954354a1438182a0431053a851a850a884a140a1a081
private theorem box17503_3_gram1029_checked : box17503_3_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1027_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1029_run (by decide +kernel)

def box17503_3_gram1027 : Tree 11 := .split 17 0x82a0a28582a0a28550a193814381904182a0a31051a851a4918484a154a140a1a081 8 10 (-28707957821540) box17503_3_gram1028 box17503_3_gram1029
private theorem box17503_3_gram1027_checked : box17503_3_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1026_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1027_run box17503_3_gram1027_left_eq box17503_3_gram1027_right_eq box17503_3_gram1028_checked box17503_3_gram1029_checked

private def box17503_3_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1026_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a051a4918484a154a1a041a310))).map Grid.toRows)
private def box17503_3_gram1030_run0 : Option (Grid 11) := box17503_3_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1030_run0_eq : (box17503_3_gram1026_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a051a4918484a154a1a041a310)) = box17503_3_gram1030_run0 := by decide +kernel

private def box17503_3_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1030_run0.bind (run row17503Orientation.signs 3 0x82a0a28582a0))).map Grid.toRows)
private def box17503_3_gram1030_run8 : Option (Grid 11) := box17503_3_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1030_run8_eq : (box17503_3_gram1030_run0.bind (run row17503Orientation.signs 3 0x82a0a28582a0)) = box17503_3_gram1030_run8 := by decide +kernel

private theorem box17503_3_gram1030_run : box17503_3_gram1026_right.bind (run row17503Orientation.signs 11 0x82a0a28582a0a28582a051a4918484a154a1a041a310) = box17503_3_gram1030_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a0a28582a0a28582a051a4918484a154a1a041a310 box17503_3_gram1030_run0_eq (box17503_3_gram1030_run8_eq)

private def box17503_3_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1030_run8 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1030_left : Option (Grid 11) := box17503_3_gram1030_leftRows.map Grid.ofRows
private theorem box17503_3_gram1030_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1030_run8 0 0 8 10 (-28707957821540) false = box17503_3_gram1030_left := by decide +kernel

private def box17503_3_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1030_run8 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1030_right : Option (Grid 11) := box17503_3_gram1030_rightRows.map Grid.ofRows
private theorem box17503_3_gram1030_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1030_run8 0 0 8 10 (-28707957821540) true = box17503_3_gram1030_right := by decide +kernel

private def box17503_3_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1030_left.bind (run row17503Orientation.signs 4 0x50a153a851a8a285))).map Grid.toRows)
private def box17503_3_gram1031_run0 : Option (Grid 11) := box17503_3_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1031_run0_eq : (box17503_3_gram1030_left.bind (run row17503Orientation.signs 4 0x50a153a851a8a285)) = box17503_3_gram1031_run0 := by decide +kernel

private theorem box17503_3_gram1031_run : box17503_3_gram1030_left.bind (run row17503Orientation.signs 4 0x50a153a851a8a285) = box17503_3_gram1031_run0 :=
  box17503_3_gram1031_run0_eq

private def box17503_3_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1031_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram1031_left : Option (Grid 11) := box17503_3_gram1031_leftRows.map Grid.ofRows
private theorem box17503_3_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1031_run0 0 0 1 8 (133703210831663) false = box17503_3_gram1031_left := by decide +kernel

private def box17503_3_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1031_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram1031_right : Option (Grid 11) := box17503_3_gram1031_rightRows.map Grid.ofRows
private theorem box17503_3_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1031_run0 0 0 1 8 (133703210831663) true = box17503_3_gram1031_right := by decide +kernel

private def box17503_3_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1031_left.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a9819381438182a09184a381a0818031))).map Grid.toRows)
private def box17503_3_gram1032_run0 : Option (Grid 11) := box17503_3_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1032_run0_eq : (box17503_3_gram1031_left.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a9819381438182a09184a381a0818031)) = box17503_3_gram1032_run0 := by decide +kernel

private def box17503_3_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1032_run0.bind (run row17503Orientation.signs 5 0x82a992a8a28592a3a943))).map Grid.toRows)
private def box17503_3_gram1032_run8 : Option (Grid 11) := box17503_3_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1032_run8_eq : (box17503_3_gram1032_run0.bind (run row17503Orientation.signs 5 0x82a992a8a28592a3a943)) = box17503_3_gram1032_run8 := by decide +kernel

private theorem box17503_3_gram1032_run : box17503_3_gram1031_left.bind (run row17503Orientation.signs 13 0x82a992a8a28592a3a943a9819381438182a09184a381a0818031) = box17503_3_gram1032_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a992a8a28592a3a943a9819381438182a09184a381a0818031 box17503_3_gram1032_run0_eq (box17503_3_gram1032_run8_eq)

def box17503_3_gram1032 : Tree 11 := .close 13 0x82a992a8a28592a3a943a9819381438182a09184a381a0818031
private theorem box17503_3_gram1032_checked : box17503_3_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1031_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1032_run (by decide +kernel)

private def box17503_3_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1031_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a8928590a495a3a94384a140a1a981a38193814381))).map Grid.toRows)
private def box17503_3_gram1033_run0 : Option (Grid 11) := box17503_3_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1033_run0_eq : (box17503_3_gram1031_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a8928590a495a3a94384a140a1a981a38193814381)) = box17503_3_gram1033_run0 := by decide +kernel

private def box17503_3_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1033_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a8928590a4))).map Grid.toRows)
private def box17503_3_gram1033_run8 : Option (Grid 11) := box17503_3_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1033_run8_eq : (box17503_3_gram1033_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a8928590a4)) = box17503_3_gram1033_run8 := by decide +kernel

private def box17503_3_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1033_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_3_gram1033_run16 : Option (Grid 11) := box17503_3_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1033_run16_eq : (box17503_3_gram1033_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_3_gram1033_run16 := by decide +kernel

private theorem box17503_3_gram1033_run : box17503_3_gram1031_right.bind (run row17503Orientation.signs 17 0x80944093905293a892a890a850a8928590a495a3a94384a140a1a981a38193814381) = box17503_3_gram1033_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80944093905293a892a890a850a8928590a495a3a94384a140a1a981a38193814381 box17503_3_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905293a892a890a850a8928590a4 box17503_3_gram1033_run8_eq (box17503_3_gram1033_run16_eq))

def box17503_3_gram1033 : Tree 11 := .close 17 0x80944093905293a892a890a850a8928590a495a3a94384a140a1a981a38193814381
private theorem box17503_3_gram1033_checked : box17503_3_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1031_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1033_run (by decide +kernel)

def box17503_3_gram1031 : Tree 11 := .split 4 0x50a153a851a8a285 1 8 (133703210831663) box17503_3_gram1032 box17503_3_gram1033
private theorem box17503_3_gram1031_checked : box17503_3_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1030_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1031_run box17503_3_gram1031_left_eq box17503_3_gram1031_right_eq box17503_3_gram1032_checked box17503_3_gram1033_checked

private def box17503_3_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1030_right.bind (run row17503Orientation.signs 7 0x53a8a28582a0a310918484a1a081))).map Grid.toRows)
private def box17503_3_gram1034_run0 : Option (Grid 11) := box17503_3_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1034_run0_eq : (box17503_3_gram1030_right.bind (run row17503Orientation.signs 7 0x53a8a28582a0a310918484a1a081)) = box17503_3_gram1034_run0 := by decide +kernel

private theorem box17503_3_gram1034_run : box17503_3_gram1030_right.bind (run row17503Orientation.signs 7 0x53a8a28582a0a310918484a1a081) = box17503_3_gram1034_run0 :=
  box17503_3_gram1034_run0_eq

private def box17503_3_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1034_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram1034_left : Option (Grid 11) := box17503_3_gram1034_leftRows.map Grid.ofRows
private theorem box17503_3_gram1034_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1034_run0 0 0 1 8 (133703210831663) false = box17503_3_gram1034_left := by decide +kernel

private def box17503_3_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1034_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram1034_right : Option (Grid 11) := box17503_3_gram1034_rightRows.map Grid.ofRows
private theorem box17503_3_gram1034_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1034_run0 0 0 1 8 (133703210831663) true = box17503_3_gram1034_right := by decide +kernel

private def box17503_3_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1034_left.bind (run row17503Orientation.signs 8 0x932132402130432032a993a842989285918495a3a94384a140a1a981a38193814381a081))).map Grid.toRows)
private def box17503_3_gram1035_run0 : Option (Grid 11) := box17503_3_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1035_run0_eq : (box17503_3_gram1034_left.bind (run row17503Orientation.signs 8 0x932132402130432032a993a842989285918495a3a94384a140a1a981a38193814381a081)) = box17503_3_gram1035_run0 := by decide +kernel

private def box17503_3_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1035_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a842989285918495a3))).map Grid.toRows)
private def box17503_3_gram1035_run8 : Option (Grid 11) := box17503_3_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1035_run8_eq : (box17503_3_gram1035_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a842989285918495a3)) = box17503_3_gram1035_run8 := by decide +kernel

private def box17503_3_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1035_run8.bind (run row17503Orientation.signs 2 0x93213240))).map Grid.toRows)
private def box17503_3_gram1035_run16 : Option (Grid 11) := box17503_3_gram1035_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1035_run16_eq : (box17503_3_gram1035_run8.bind (run row17503Orientation.signs 2 0x93213240)) = box17503_3_gram1035_run16 := by decide +kernel

private theorem box17503_3_gram1035_run : box17503_3_gram1034_left.bind (run row17503Orientation.signs 18 0x932132402130432032a993a842989285918495a3a94384a140a1a981a38193814381a081) = box17503_3_gram1035_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x932132402130432032a993a842989285918495a3a94384a140a1a981a38193814381a081 box17503_3_gram1035_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x932132402130432032a993a842989285918495a3 box17503_3_gram1035_run8_eq (box17503_3_gram1035_run16_eq))

def box17503_3_gram1035 : Tree 11 := .close 18 0x932132402130432032a993a842989285918495a3a94384a140a1a981a38193814381a081
private theorem box17503_3_gram1035_checked : box17503_3_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1034_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1035_run (by decide +kernel)

private def box17503_3_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1034_right.bind (run row17503Orientation.signs 8 0x432032a993a84298928595a3a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram1036_run0 : Option (Grid 11) := box17503_3_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1036_run0_eq : (box17503_3_gram1034_right.bind (run row17503Orientation.signs 8 0x432032a993a84298928595a3a94384a140a1a981a38193814381a0818031)) = box17503_3_gram1036_run0 := by decide +kernel

private def box17503_3_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1036_run0.bind (run row17503Orientation.signs 7 0x432032a993a84298928595a3a943))).map Grid.toRows)
private def box17503_3_gram1036_run8 : Option (Grid 11) := box17503_3_gram1036_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1036_run8_eq : (box17503_3_gram1036_run0.bind (run row17503Orientation.signs 7 0x432032a993a84298928595a3a943)) = box17503_3_gram1036_run8 := by decide +kernel

private theorem box17503_3_gram1036_run : box17503_3_gram1034_right.bind (run row17503Orientation.signs 15 0x432032a993a84298928595a3a94384a140a1a981a38193814381a0818031) = box17503_3_gram1036_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x432032a993a84298928595a3a94384a140a1a981a38193814381a0818031 box17503_3_gram1036_run0_eq (box17503_3_gram1036_run8_eq)

def box17503_3_gram1036 : Tree 11 := .close 15 0x432032a993a84298928595a3a94384a140a1a981a38193814381a0818031
private theorem box17503_3_gram1036_checked : box17503_3_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1034_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1036_run (by decide +kernel)

def box17503_3_gram1034 : Tree 11 := .split 7 0x53a8a28582a0a310918484a1a081 1 8 (133703210831663) box17503_3_gram1035 box17503_3_gram1036
private theorem box17503_3_gram1034_checked : box17503_3_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1030_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1034_run box17503_3_gram1034_left_eq box17503_3_gram1034_right_eq box17503_3_gram1035_checked box17503_3_gram1036_checked

def box17503_3_gram1030 : Tree 11 := .split 11 0x82a0a28582a0a28582a051a4918484a154a1a041a310 8 10 (-28707957821540) box17503_3_gram1031 box17503_3_gram1034
private theorem box17503_3_gram1030_checked : box17503_3_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1026_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1030_run box17503_3_gram1030_left_eq box17503_3_gram1030_right_eq box17503_3_gram1031_checked box17503_3_gram1034_checked

def box17503_3_gram1026 : Tree 11 := .split 5 0x51a484a051a8a0818031 1 10 (183073406781041) box17503_3_gram1027 box17503_3_gram1030
private theorem box17503_3_gram1026_checked : box17503_3_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1024_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1026_run box17503_3_gram1026_left_eq box17503_3_gram1026_right_eq box17503_3_gram1027_checked box17503_3_gram1030_checked

def box17503_3_gram1024 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram1025 box17503_3_gram1026
private theorem box17503_3_gram1024_checked : box17503_3_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1023_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1024_run box17503_3_gram1024_left_eq box17503_3_gram1024_right_eq box17503_3_gram1025_checked box17503_3_gram1026_checked

private def box17503_3_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1023_right.bind (run row17503Orientation.signs 6 0x9041918484a140a184a0a083))).map Grid.toRows)
private def box17503_3_gram1037_run0 : Option (Grid 11) := box17503_3_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1037_run0_eq : (box17503_3_gram1023_right.bind (run row17503Orientation.signs 6 0x9041918484a140a184a0a083)) = box17503_3_gram1037_run0 := by decide +kernel

private theorem box17503_3_gram1037_run : box17503_3_gram1023_right.bind (run row17503Orientation.signs 6 0x9041918484a140a184a0a083) = box17503_3_gram1037_run0 :=
  box17503_3_gram1037_run0_eq

private def box17503_3_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1037_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram1037_left : Option (Grid 11) := box17503_3_gram1037_leftRows.map Grid.ofRows
private theorem box17503_3_gram1037_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1037_run0 0 0 1 8 (121256414159129) false = box17503_3_gram1037_left := by decide +kernel

private def box17503_3_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1037_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram1037_right : Option (Grid 11) := box17503_3_gram1037_rightRows.map Grid.ofRows
private theorem box17503_3_gram1037_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1037_run0 0 0 1 8 (121256414159129) true = box17503_3_gram1037_right := by decide +kernel

private def box17503_3_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1037_left.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a4938491844381408184a054a082a051a850a8a08140818031))).map Grid.toRows)
private def box17503_3_gram1038_run0 : Option (Grid 11) := box17503_3_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1038_run0_eq : (box17503_3_gram1037_left.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a4938491844381408184a054a082a051a850a8a08140818031)) = box17503_3_gram1038_run0 := by decide +kernel

private def box17503_3_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1038_run0.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a49384918443814081))).map Grid.toRows)
private def box17503_3_gram1038_run8 : Option (Grid 11) := box17503_3_gram1038_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1038_run8_eq : (box17503_3_gram1038_run0.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a49384918443814081)) = box17503_3_gram1038_run8 := by decide +kernel

private def box17503_3_gram1038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1038_run8.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a0))).map Grid.toRows)
private def box17503_3_gram1038_run16 : Option (Grid 11) := box17503_3_gram1038_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1038_run16_eq : (box17503_3_gram1038_run8.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a0)) = box17503_3_gram1038_run16 := by decide +kernel

private def box17503_3_gram1038_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1038_run16.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a34184314031))).map Grid.toRows)
private def box17503_3_gram1038_run24 : Option (Grid 11) := box17503_3_gram1038_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1038_run24_eq : (box17503_3_gram1038_run16.bind (run row17503Orientation.signs 8 0x905292313240431093a890a8429895a450a4a9434251a34184314031)) = box17503_3_gram1038_run24 := by decide +kernel

private def box17503_3_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1038_run24.bind (run row17503Orientation.signs 6 0x905292313240431093a890a8))).map Grid.toRows)
private def box17503_3_gram1038_run32 : Option (Grid 11) := box17503_3_gram1038_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1038_run32_eq : (box17503_3_gram1038_run24.bind (run row17503Orientation.signs 6 0x905292313240431093a890a8)) = box17503_3_gram1038_run32 := by decide +kernel

private theorem box17503_3_gram1038_run : box17503_3_gram1037_left.bind (run row17503Orientation.signs 38 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a4938491844381408184a054a082a051a850a8a08140818031) = box17503_3_gram1038_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a4938491844381408184a054a082a051a850a8a08140818031 box17503_3_gram1038_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a49384918443814081 box17503_3_gram1038_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a0 box17503_3_gram1038_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905292313240431093a890a8429895a450a4a9434251a34184314031 box17503_3_gram1038_run24_eq (box17503_3_gram1038_run32_eq))))

def box17503_3_gram1038 : Tree 11 := .close 38 0x905292313240431093a890a8429895a450a4a9434251a3418431403154a082a04310a285a9419231403182a04310a28551a450a4938491844381408184a054a082a051a850a8a08140818031
private theorem box17503_3_gram1038_checked : box17503_3_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1037_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1038_run (by decide +kernel)

private def box17503_3_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1037_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_3_gram1039_run0 : Option (Grid 11) := box17503_3_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1039_run0_eq : (box17503_3_gram1037_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_3_gram1039_run0 := by decide +kernel

private theorem box17503_3_gram1039_run : box17503_3_gram1037_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_3_gram1039_run0 :=
  box17503_3_gram1039_run0_eq

private def box17503_3_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1039_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram1039_left : Option (Grid 11) := box17503_3_gram1039_leftRows.map Grid.ofRows
private theorem box17503_3_gram1039_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1039_run0 0 0 1 10 (183073406781041) false = box17503_3_gram1039_left := by decide +kernel

private def box17503_3_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1039_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram1039_right : Option (Grid 11) := box17503_3_gram1039_rightRows.map Grid.ofRows
private theorem box17503_3_gram1039_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1039_run0 0 0 1 10 (183073406781041) true = box17503_3_gram1039_right := by decide +kernel

private def box17503_3_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1039_left.bind (run row17503Orientation.signs 8 0x51a454a19381a251a94151a49184908454a1438184a0a380431051a851a440a1a081))).map Grid.toRows)
private def box17503_3_gram1040_run0 : Option (Grid 11) := box17503_3_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1040_run0_eq : (box17503_3_gram1039_left.bind (run row17503Orientation.signs 8 0x51a454a19381a251a94151a49184908454a1438184a0a380431051a851a440a1a081)) = box17503_3_gram1040_run0 := by decide +kernel

private def box17503_3_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1040_run0.bind (run row17503Orientation.signs 8 0x51a454a19381a251a94151a49184908454a1))).map Grid.toRows)
private def box17503_3_gram1040_run8 : Option (Grid 11) := box17503_3_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1040_run8_eq : (box17503_3_gram1040_run0.bind (run row17503Orientation.signs 8 0x51a454a19381a251a94151a49184908454a1)) = box17503_3_gram1040_run8 := by decide +kernel

private def box17503_3_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1040_run8.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_3_gram1040_run16 : Option (Grid 11) := box17503_3_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1040_run16_eq : (box17503_3_gram1040_run8.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_3_gram1040_run16 := by decide +kernel

private theorem box17503_3_gram1040_run : box17503_3_gram1039_left.bind (run row17503Orientation.signs 17 0x51a454a19381a251a94151a49184908454a1438184a0a380431051a851a440a1a081) = box17503_3_gram1040_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51a454a19381a251a94151a49184908454a1438184a0a380431051a851a440a1a081 box17503_3_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51a454a19381a251a94151a49184908454a1 box17503_3_gram1040_run8_eq (box17503_3_gram1040_run16_eq))

private def box17503_3_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1040_run16 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1040_left : Option (Grid 11) := box17503_3_gram1040_leftRows.map Grid.ofRows
private theorem box17503_3_gram1040_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1040_run16 0 0 8 10 (-2980382994956) false = box17503_3_gram1040_left := by decide +kernel

private def box17503_3_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1040_run16 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1040_right : Option (Grid 11) := box17503_3_gram1040_rightRows.map Grid.ofRows
private theorem box17503_3_gram1040_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1040_run16 0 0 8 10 (-2980382994956) true = box17503_3_gram1040_right := by decide +kernel

private def box17503_3_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1040_left.bind (run row17503Orientation.signs 8 0x5094509295829052923182a021a0324050a84298a2859285954354a150a182a042a093a853a851a8a28582a0))).map Grid.toRows)
private def box17503_3_gram1041_run0 : Option (Grid 11) := box17503_3_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1041_run0_eq : (box17503_3_gram1040_left.bind (run row17503Orientation.signs 8 0x5094509295829052923182a021a0324050a84298a2859285954354a150a182a042a093a853a851a8a28582a0)) = box17503_3_gram1041_run0 := by decide +kernel

private def box17503_3_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1041_run0.bind (run row17503Orientation.signs 8 0x5094509295829052923182a021a0324050a84298a2859285954354a1))).map Grid.toRows)
private def box17503_3_gram1041_run8 : Option (Grid 11) := box17503_3_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1041_run8_eq : (box17503_3_gram1041_run0.bind (run row17503Orientation.signs 8 0x5094509295829052923182a021a0324050a84298a2859285954354a1)) = box17503_3_gram1041_run8 := by decide +kernel

private def box17503_3_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1041_run8.bind (run row17503Orientation.signs 6 0x5094509295829052923182a0))).map Grid.toRows)
private def box17503_3_gram1041_run16 : Option (Grid 11) := box17503_3_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1041_run16_eq : (box17503_3_gram1041_run8.bind (run row17503Orientation.signs 6 0x5094509295829052923182a0)) = box17503_3_gram1041_run16 := by decide +kernel

private theorem box17503_3_gram1041_run : box17503_3_gram1040_left.bind (run row17503Orientation.signs 22 0x5094509295829052923182a021a0324050a84298a2859285954354a150a182a042a093a853a851a8a28582a0) = box17503_3_gram1041_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x5094509295829052923182a021a0324050a84298a2859285954354a150a182a042a093a853a851a8a28582a0 box17503_3_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x5094509295829052923182a021a0324050a84298a2859285954354a1 box17503_3_gram1041_run8_eq (box17503_3_gram1041_run16_eq))

def box17503_3_gram1041 : Tree 11 := .close 22 0x5094509295829052923182a021a0324050a84298a2859285954354a150a182a042a093a853a851a8a28582a0
private theorem box17503_3_gram1041_checked : box17503_3_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1040_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1041_run (by decide +kernel)

private def box17503_3_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1040_right.bind (run row17503Orientation.signs 8 0x9062603232102193923132a0a25193a851a890a8a943a081a380))).map Grid.toRows)
private def box17503_3_gram1042_run0 : Option (Grid 11) := box17503_3_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1042_run0_eq : (box17503_3_gram1040_right.bind (run row17503Orientation.signs 8 0x9062603232102193923132a0a25193a851a890a8a943a081a380)) = box17503_3_gram1042_run0 := by decide +kernel

private def box17503_3_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1042_run0.bind (run row17503Orientation.signs 5 0x90626032321021939231))).map Grid.toRows)
private def box17503_3_gram1042_run8 : Option (Grid 11) := box17503_3_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1042_run8_eq : (box17503_3_gram1042_run0.bind (run row17503Orientation.signs 5 0x90626032321021939231)) = box17503_3_gram1042_run8 := by decide +kernel

private theorem box17503_3_gram1042_run : box17503_3_gram1040_right.bind (run row17503Orientation.signs 13 0x9062603232102193923132a0a25193a851a890a8a943a081a380) = box17503_3_gram1042_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9062603232102193923132a0a25193a851a890a8a943a081a380 box17503_3_gram1042_run0_eq (box17503_3_gram1042_run8_eq)

def box17503_3_gram1042 : Tree 11 := .close 13 0x9062603232102193923132a0a25193a851a890a8a943a081a380
private theorem box17503_3_gram1042_checked : box17503_3_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1040_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1042_run (by decide +kernel)

def box17503_3_gram1040 : Tree 11 := .split 17 0x51a454a19381a251a94151a49184908454a1438184a0a380431051a851a440a1a081 8 10 (-2980382994956) box17503_3_gram1041 box17503_3_gram1042
private theorem box17503_3_gram1040_checked : box17503_3_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1039_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1040_run box17503_3_gram1040_left_eq box17503_3_gram1040_right_eq box17503_3_gram1041_checked box17503_3_gram1042_checked

private def box17503_3_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1039_right.bind (run row17503Orientation.signs 8 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941a310431051a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_3_gram1043_run0 : Option (Grid 11) := box17503_3_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1043_run0_eq : (box17503_3_gram1039_right.bind (run row17503Orientation.signs 8 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941a310431051a851a4918484a140a1a041)) = box17503_3_gram1043_run0 := by decide +kernel

private def box17503_3_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1043_run0.bind (run row17503Orientation.signs 8 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941))).map Grid.toRows)
private def box17503_3_gram1043_run8 : Option (Grid 11) := box17503_3_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1043_run8_eq : (box17503_3_gram1043_run0.bind (run row17503Orientation.signs 8 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941)) = box17503_3_gram1043_run8 := by decide +kernel

private def box17503_3_gram1043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1043_run8.bind (run row17503Orientation.signs 7 0xa25151a4a293a94354a193a851a4))).map Grid.toRows)
private def box17503_3_gram1043_run16 : Option (Grid 11) := box17503_3_gram1043_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1043_run16_eq : (box17503_3_gram1043_run8.bind (run row17503Orientation.signs 7 0xa25151a4a293a94354a193a851a4)) = box17503_3_gram1043_run16 := by decide +kernel

private theorem box17503_3_gram1043_run : box17503_3_gram1039_right.bind (run row17503Orientation.signs 23 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941a310431051a851a4918484a140a1a041) = box17503_3_gram1043_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941a310431051a851a4918484a140a1a041 box17503_3_gram1043_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941 box17503_3_gram1043_run8_eq (box17503_3_gram1043_run16_eq))

private def box17503_3_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1043_run16 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1043_left : Option (Grid 11) := box17503_3_gram1043_leftRows.map Grid.ofRows
private theorem box17503_3_gram1043_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1043_run16 0 0 8 10 (-2980382994956) false = box17503_3_gram1043_left := by decide +kernel

private def box17503_3_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1043_run16 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1043_right : Option (Grid 11) := box17503_3_gram1043_rightRows.map Grid.ofRows
private theorem box17503_3_gram1043_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1043_run16 0 0 8 10 (-2980382994956) true = box17503_3_gram1043_right := by decide +kernel

private def box17503_3_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1043_left.bind (run row17503Orientation.signs 8 0x932132402130432032a932a84298a28592a382a042a093a8a28582a0))).map Grid.toRows)
private def box17503_3_gram1044_run0 : Option (Grid 11) := box17503_3_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1044_run0_eq : (box17503_3_gram1043_left.bind (run row17503Orientation.signs 8 0x932132402130432032a932a84298a28592a382a042a093a8a28582a0)) = box17503_3_gram1044_run0 := by decide +kernel

private def box17503_3_gram1044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1044_run0.bind (run row17503Orientation.signs 6 0x932132402130432032a932a8))).map Grid.toRows)
private def box17503_3_gram1044_run8 : Option (Grid 11) := box17503_3_gram1044_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1044_run8_eq : (box17503_3_gram1044_run0.bind (run row17503Orientation.signs 6 0x932132402130432032a932a8)) = box17503_3_gram1044_run8 := by decide +kernel

private theorem box17503_3_gram1044_run : box17503_3_gram1043_left.bind (run row17503Orientation.signs 14 0x932132402130432032a932a84298a28592a382a042a093a8a28582a0) = box17503_3_gram1044_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x932132402130432032a932a84298a28592a382a042a093a8a28582a0 box17503_3_gram1044_run0_eq (box17503_3_gram1044_run8_eq)

def box17503_3_gram1044 : Tree 11 := .close 14 0x932132402130432032a932a84298a28592a382a042a093a8a28582a0
private theorem box17503_3_gram1044_checked : box17503_3_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1043_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1044_run (by decide +kernel)

private def box17503_3_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1043_right.bind (run row17503Orientation.signs 8 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0a380431093a851a8a94340a1a081a380))).map Grid.toRows)
private def box17503_3_gram1045_run0 : Option (Grid 11) := box17503_3_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1045_run0_eq : (box17503_3_gram1043_right.bind (run row17503Orientation.signs 8 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0a380431093a851a8a94340a1a081a380)) = box17503_3_gram1045_run0 := by decide +kernel

private def box17503_3_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1045_run0.bind (run row17503Orientation.signs 8 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0))).map Grid.toRows)
private def box17503_3_gram1045_run8 : Option (Grid 11) := box17503_3_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1045_run8_eq : (box17503_3_gram1045_run0.bind (run row17503Orientation.signs 8 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0)) = box17503_3_gram1045_run8 := by decide +kernel

private def box17503_3_gram1045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1045_run8.bind (run row17503Orientation.signs 8 0x4210409821a4809442939052a251425192312130321095a891a8))).map Grid.toRows)
private def box17503_3_gram1045_run16 : Option (Grid 11) := box17503_3_gram1045_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1045_run16_eq : (box17503_3_gram1045_run8.bind (run row17503Orientation.signs 8 0x4210409821a4809442939052a251425192312130321095a891a8)) = box17503_3_gram1045_run16 := by decide +kernel

private def box17503_3_gram1045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1045_run16.bind (run row17503Orientation.signs 5 0x4210409821a480944293))).map Grid.toRows)
private def box17503_3_gram1045_run24 : Option (Grid 11) := box17503_3_gram1045_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1045_run24_eq : (box17503_3_gram1045_run16.bind (run row17503Orientation.signs 5 0x4210409821a480944293)) = box17503_3_gram1045_run24 := by decide +kernel

private theorem box17503_3_gram1045_run : box17503_3_gram1043_right.bind (run row17503Orientation.signs 29 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0a380431093a851a8a94340a1a081a380) = box17503_3_gram1045_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0a380431093a851a8a94340a1a081a380 box17503_3_gram1045_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0 box17503_3_gram1045_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409821a4809442939052a251425192312130321095a891a8 box17503_3_gram1045_run16_eq (box17503_3_gram1045_run24_eq)))

def box17503_3_gram1045 : Tree 11 := .close 29 0x4210409821a4809442939052a251425192312130321095a891a842a521a551a450a4a293a94354a184a0a380431093a851a8a94340a1a081a380
private theorem box17503_3_gram1045_checked : box17503_3_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1043_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1045_run (by decide +kernel)

def box17503_3_gram1043 : Tree 11 := .split 23 0xa25151a4a293a94354a193a851a4a94354a193a851a454a193814381a941a310431051a851a4918484a140a1a041 8 10 (-2980382994956) box17503_3_gram1044 box17503_3_gram1045
private theorem box17503_3_gram1043_checked : box17503_3_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1039_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1043_run box17503_3_gram1043_left_eq box17503_3_gram1043_right_eq box17503_3_gram1044_checked box17503_3_gram1045_checked

def box17503_3_gram1039 : Tree 11 := .split 2 0xa0818031 1 10 (183073406781041) box17503_3_gram1040 box17503_3_gram1043
private theorem box17503_3_gram1039_checked : box17503_3_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1037_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1039_run box17503_3_gram1039_left_eq box17503_3_gram1039_right_eq box17503_3_gram1040_checked box17503_3_gram1043_checked

def box17503_3_gram1037 : Tree 11 := .split 6 0x9041918484a140a184a0a083 1 8 (121256414159129) box17503_3_gram1038 box17503_3_gram1039
private theorem box17503_3_gram1037_checked : box17503_3_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1023_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1037_run box17503_3_gram1037_left_eq box17503_3_gram1037_right_eq box17503_3_gram1038_checked box17503_3_gram1039_checked

def box17503_3_gram1023 : Tree 11 := .split 1 0xa041 8 10 (-15844170408248) box17503_3_gram1024 box17503_3_gram1037
private theorem box17503_3_gram1023_checked : box17503_3_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1009_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1023_run box17503_3_gram1023_left_eq box17503_3_gram1023_right_eq box17503_3_gram1024_checked box17503_3_gram1037_checked

def box17503_3_gram1009 : Tree 11 := .split 0 0x0 1 10 (170209619367749) box17503_3_gram1010 box17503_3_gram1023
theorem box17503_3_gram1009_checked : box17503_3_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1008_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1009_run box17503_3_gram1009_left_eq box17503_3_gram1009_right_eq box17503_3_gram1010_checked box17503_3_gram1023_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
