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
private def box17503_14_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram301_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram317_run0 : Option (Grid 11) := box17503_14_gram317_run0Rows.map Grid.ofRows
private theorem box17503_14_gram317_run0_eq : (box17503_14_gram301_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram317_run0 := by decide +kernel

private theorem box17503_14_gram317_run : box17503_14_gram301_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram317_run0 :=
  box17503_14_gram317_run0_eq

private def box17503_14_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram317_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram317_left : Option (Grid 11) := box17503_14_gram317_leftRows.map Grid.ofRows
private theorem box17503_14_gram317_left_eq : splitChild? row17503Orientation.signs box17503_14_gram317_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram317_left := by decide +kernel

private def box17503_14_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram317_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram317_right : Option (Grid 11) := box17503_14_gram317_rightRows.map Grid.ofRows
private theorem box17503_14_gram317_right_eq : splitChild? row17503Orientation.signs box17503_14_gram317_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram317_right := by decide +kernel

private def box17503_14_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram317_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_14_gram318_run0 : Option (Grid 11) := box17503_14_gram318_run0Rows.map Grid.ofRows
private theorem box17503_14_gram318_run0_eq : (box17503_14_gram317_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_14_gram318_run0 := by decide +kernel

private theorem box17503_14_gram318_run : box17503_14_gram317_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_14_gram318_run0 :=
  box17503_14_gram318_run0_eq

private def box17503_14_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram318_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram318_left : Option (Grid 11) := box17503_14_gram318_leftRows.map Grid.ofRows
private theorem box17503_14_gram318_left_eq : splitChild? row17503Orientation.signs box17503_14_gram318_run0 0 0 1 8 (128795131357800) false = box17503_14_gram318_left := by decide +kernel

private def box17503_14_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram318_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram318_right : Option (Grid 11) := box17503_14_gram318_rightRows.map Grid.ofRows
private theorem box17503_14_gram318_right_eq : splitChild? row17503Orientation.signs box17503_14_gram318_run0 0 0 1 8 (128795131357800) true = box17503_14_gram318_right := by decide +kernel

private def box17503_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram318_left.bind (run row17503Orientation.signs 6 0x518353a8a083a38187318031))).map Grid.toRows)
private def box17503_14_gram319_run0 : Option (Grid 11) := box17503_14_gram319_run0Rows.map Grid.ofRows
private theorem box17503_14_gram319_run0_eq : (box17503_14_gram318_left.bind (run row17503Orientation.signs 6 0x518353a8a083a38187318031)) = box17503_14_gram319_run0 := by decide +kernel

private theorem box17503_14_gram319_run : box17503_14_gram318_left.bind (run row17503Orientation.signs 6 0x518353a8a083a38187318031) = box17503_14_gram319_run0 :=
  box17503_14_gram319_run0_eq

private def box17503_14_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram319_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram319_left : Option (Grid 11) := box17503_14_gram319_leftRows.map Grid.ofRows
private theorem box17503_14_gram319_left_eq : splitChild? row17503Orientation.signs box17503_14_gram319_run0 0 0 1 10 (89710961707705) false = box17503_14_gram319_left := by decide +kernel

private def box17503_14_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram319_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram319_right : Option (Grid 11) := box17503_14_gram319_rightRows.map Grid.ofRows
private theorem box17503_14_gram319_right_eq : splitChild? row17503Orientation.signs box17503_14_gram319_run0 0 0 1 10 (89710961707705) true = box17503_14_gram319_right := by decide +kernel

private def box17503_14_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram319_left.bind (run row17503Orientation.signs 8 0xa251518775a15187718387a187a575a1408175a851a884a1))).map Grid.toRows)
private def box17503_14_gram320_run0 : Option (Grid 11) := box17503_14_gram320_run0Rows.map Grid.ofRows
private theorem box17503_14_gram320_run0_eq : (box17503_14_gram319_left.bind (run row17503Orientation.signs 8 0xa251518775a15187718387a187a575a1408175a851a884a1)) = box17503_14_gram320_run0 := by decide +kernel

private def box17503_14_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram320_run0.bind (run row17503Orientation.signs 4 0xa251518775a15187))).map Grid.toRows)
private def box17503_14_gram320_run8 : Option (Grid 11) := box17503_14_gram320_run8Rows.map Grid.ofRows
private theorem box17503_14_gram320_run8_eq : (box17503_14_gram320_run0.bind (run row17503Orientation.signs 4 0xa251518775a15187)) = box17503_14_gram320_run8 := by decide +kernel

private theorem box17503_14_gram320_run : box17503_14_gram319_left.bind (run row17503Orientation.signs 12 0xa251518775a15187718387a187a575a1408175a851a884a1) = box17503_14_gram320_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa251518775a15187718387a187a575a1408175a851a884a1 box17503_14_gram320_run0_eq (box17503_14_gram320_run8_eq)

private def box17503_14_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram320_run8 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram320_left : Option (Grid 11) := box17503_14_gram320_leftRows.map Grid.ofRows
private theorem box17503_14_gram320_left_eq : splitChild? row17503Orientation.signs box17503_14_gram320_run8 0 0 8 10 (-139024183135517) false = box17503_14_gram320_left := by decide +kernel

private def box17503_14_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram320_run8 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram320_right : Option (Grid 11) := box17503_14_gram320_rightRows.map Grid.ofRows
private theorem box17503_14_gram320_right_eq : splitChild? row17503Orientation.signs box17503_14_gram320_run8 0 0 8 10 (-139024183135517) true = box17503_14_gram320_right := by decide +kernel

private def box17503_14_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram320_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25184a051a882a5a381a081))).map Grid.toRows)
private def box17503_14_gram321_run0 : Option (Grid 11) := box17503_14_gram321_run0Rows.map Grid.ofRows
private theorem box17503_14_gram321_run0_eq : (box17503_14_gram320_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25184a051a882a5a381a081)) = box17503_14_gram321_run0 := by decide +kernel

private def box17503_14_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram321_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a0))).map Grid.toRows)
private def box17503_14_gram321_run8 : Option (Grid 11) := box17503_14_gram321_run8Rows.map Grid.ofRows
private theorem box17503_14_gram321_run8_eq : (box17503_14_gram321_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a0)) = box17503_14_gram321_run8 := by decide +kernel

private def box17503_14_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram321_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1))).map Grid.toRows)
private def box17503_14_gram321_run16 : Option (Grid 11) := box17503_14_gram321_run16Rows.map Grid.ofRows
private theorem box17503_14_gram321_run16_eq : (box17503_14_gram321_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1)) = box17503_14_gram321_run16 := by decide +kernel

private theorem box17503_14_gram321_run : box17503_14_gram320_left.bind (run row17503Orientation.signs 21 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25184a051a882a5a381a081) = box17503_14_gram321_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25184a051a882a5a381a081 box17503_14_gram321_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28597a192a182a0a9802180213032a8a285904182a0 box17503_14_gram321_run8_eq (box17503_14_gram321_run16_eq))

def box17503_14_gram321 : Tree 11 := .close 21 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25184a051a882a5a381a081
private theorem box17503_14_gram321_checked : box17503_14_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram320_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram321_run (by decide +kernel)

private def box17503_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram320_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a28591847183708387a184a182a1a381a081))).map Grid.toRows)
private def box17503_14_gram322_run0 : Option (Grid 11) := box17503_14_gram322_run0Rows.map Grid.ofRows
private theorem box17503_14_gram322_run0_eq : (box17503_14_gram320_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a28591847183708387a184a182a1a381a081)) = box17503_14_gram322_run0 := by decide +kernel

private def box17503_14_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram322_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a285))).map Grid.toRows)
private def box17503_14_gram322_run8 : Option (Grid 11) := box17503_14_gram322_run8Rows.map Grid.ofRows
private theorem box17503_14_gram322_run8_eq : (box17503_14_gram322_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a285)) = box17503_14_gram322_run8 := by decide +kernel

private def box17503_14_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram322_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918475a1a981))).map Grid.toRows)
private def box17503_14_gram322_run16 : Option (Grid 11) := box17503_14_gram322_run16Rows.map Grid.ofRows
private theorem box17503_14_gram322_run16_eq : (box17503_14_gram322_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918475a1a981)) = box17503_14_gram322_run16 := by decide +kernel

private def box17503_14_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram322_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_14_gram322_run24 : Option (Grid 11) := box17503_14_gram322_run24Rows.map Grid.ofRows
private theorem box17503_14_gram322_run24_eq : (box17503_14_gram322_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_14_gram322_run24 := by decide +kernel

private theorem box17503_14_gram322_run : box17503_14_gram320_right.bind (run row17503Orientation.signs 25 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a28591847183708387a184a182a1a381a081) = box17503_14_gram322_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a28591847183708387a184a182a1a381a081 box17503_14_gram322_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a285 box17503_14_gram322_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a89276a2857285918475a1a981 box17503_14_gram322_run16_eq (box17503_14_gram322_run24_eq)))

def box17503_14_gram322 : Tree 11 := .close 25 0x312021a932a89276a2857285918475a1a9819781a371873184a082a051a8a087a28591847183708387a184a182a1a381a081
private theorem box17503_14_gram322_checked : box17503_14_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram320_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram322_run (by decide +kernel)

def box17503_14_gram320 : Tree 11 := .split 12 0xa251518775a15187718387a187a575a1408175a851a884a1 8 10 (-139024183135517) box17503_14_gram321 box17503_14_gram322
private theorem box17503_14_gram320_checked : box17503_14_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram319_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram320_run box17503_14_gram320_left_eq box17503_14_gram320_right_eq box17503_14_gram321_checked box17503_14_gram322_checked

private def box17503_14_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram319_right.bind (run row17503Orientation.signs 4 0x9041408191a484a1))).map Grid.toRows)
private def box17503_14_gram323_run0 : Option (Grid 11) := box17503_14_gram323_run0Rows.map Grid.ofRows
private theorem box17503_14_gram323_run0_eq : (box17503_14_gram319_right.bind (run row17503Orientation.signs 4 0x9041408191a484a1)) = box17503_14_gram323_run0 := by decide +kernel

private theorem box17503_14_gram323_run : box17503_14_gram319_right.bind (run row17503Orientation.signs 4 0x9041408191a484a1) = box17503_14_gram323_run0 :=
  box17503_14_gram323_run0_eq

private def box17503_14_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram323_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram323_left : Option (Grid 11) := box17503_14_gram323_leftRows.map Grid.ofRows
private theorem box17503_14_gram323_left_eq : splitChild? row17503Orientation.signs box17503_14_gram323_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram323_left := by decide +kernel

private def box17503_14_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram323_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram323_right : Option (Grid 11) := box17503_14_gram323_rightRows.map Grid.ofRows
private theorem box17503_14_gram323_right_eq : splitChild? row17503Orientation.signs box17503_14_gram323_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram323_right := by decide +kernel

private def box17503_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram323_left.bind (run row17503Orientation.signs 8 0x9184a25184a0a98075a851a882a5a081))).map Grid.toRows)
private def box17503_14_gram324_run0 : Option (Grid 11) := box17503_14_gram324_run0Rows.map Grid.ofRows
private theorem box17503_14_gram324_run0_eq : (box17503_14_gram323_left.bind (run row17503Orientation.signs 8 0x9184a25184a0a98075a851a882a5a081)) = box17503_14_gram324_run0 := by decide +kernel

private theorem box17503_14_gram324_run : box17503_14_gram323_left.bind (run row17503Orientation.signs 8 0x9184a25184a0a98075a851a882a5a081) = box17503_14_gram324_run0 :=
  box17503_14_gram324_run0_eq

private def box17503_14_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram324_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram324_left : Option (Grid 11) := box17503_14_gram324_leftRows.map Grid.ofRows
private theorem box17503_14_gram324_left_eq : splitChild? row17503Orientation.signs box17503_14_gram324_run0 0 0 1 8 (116816701597386) false = box17503_14_gram324_left := by decide +kernel

private def box17503_14_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram324_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram324_right : Option (Grid 11) := box17503_14_gram324_rightRows.map Grid.ofRows
private theorem box17503_14_gram324_right_eq : splitChild? row17503Orientation.signs box17503_14_gram324_run0 0 0 1 8 (116816701597386) true = box17503_14_gram324_right := by decide +kernel

private def box17503_14_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram324_left.bind (run row17503Orientation.signs 8 0x9276728575a192a182a19781a281a251218051a89184718387a184a187318031))).map Grid.toRows)
private def box17503_14_gram325_run0 : Option (Grid 11) := box17503_14_gram325_run0Rows.map Grid.ofRows
private theorem box17503_14_gram325_run0_eq : (box17503_14_gram324_left.bind (run row17503Orientation.signs 8 0x9276728575a192a182a19781a281a251218051a89184718387a184a187318031)) = box17503_14_gram325_run0 := by decide +kernel

private def box17503_14_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram325_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a182a19781a281a251))).map Grid.toRows)
private def box17503_14_gram325_run8 : Option (Grid 11) := box17503_14_gram325_run8Rows.map Grid.ofRows
private theorem box17503_14_gram325_run8_eq : (box17503_14_gram325_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a182a19781a281a251)) = box17503_14_gram325_run8 := by decide +kernel

private theorem box17503_14_gram325_run : box17503_14_gram324_left.bind (run row17503Orientation.signs 16 0x9276728575a192a182a19781a281a251218051a89184718387a184a187318031) = box17503_14_gram325_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9276728575a192a182a19781a281a251218051a89184718387a184a187318031 box17503_14_gram325_run0_eq (box17503_14_gram325_run8_eq)

def box17503_14_gram325 : Tree 11 := .close 16 0x9276728575a192a182a19781a281a251218051a89184718387a184a187318031
private theorem box17503_14_gram325_checked : box17503_14_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram324_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram325_run (by decide +kernel)

private def box17503_14_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram324_right.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180215051a850a8918484a190a1a0818031))).map Grid.toRows)
private def box17503_14_gram326_run0 : Option (Grid 11) := box17503_14_gram326_run0Rows.map Grid.ofRows
private theorem box17503_14_gram326_run0_eq : (box17503_14_gram324_right.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180215051a850a8918484a190a1a0818031)) = box17503_14_gram326_run0 := by decide +kernel

private def box17503_14_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram326_run0.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180))).map Grid.toRows)
private def box17503_14_gram326_run8 : Option (Grid 11) := box17503_14_gram326_run8Rows.map Grid.ofRows
private theorem box17503_14_gram326_run8_eq : (box17503_14_gram326_run0.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180)) = box17503_14_gram326_run8 := by decide +kernel

private def box17503_14_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram326_run8.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a2859184))).map Grid.toRows)
private def box17503_14_gram326_run16 : Option (Grid 11) := box17503_14_gram326_run16Rows.map Grid.ofRows
private theorem box17503_14_gram326_run16_eq : (box17503_14_gram326_run8.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927672a5a2859184)) = box17503_14_gram326_run16 := by decide +kernel

private def box17503_14_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram326_run16.bind (run row17503Orientation.signs 1 0x8120))).map Grid.toRows)
private def box17503_14_gram326_run24 : Option (Grid 11) := box17503_14_gram326_run24Rows.map Grid.ofRows
private theorem box17503_14_gram326_run24_eq : (box17503_14_gram326_run16.bind (run row17503Orientation.signs 1 0x8120)) = box17503_14_gram326_run24 := by decide +kernel

private theorem box17503_14_gram326_run : box17503_14_gram324_right.bind (run row17503Orientation.signs 25 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180215051a850a8918484a190a1a0818031) = box17503_14_gram326_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180215051a850a8918484a190a1a0818031 box17503_14_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180 box17503_14_gram326_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8120821021a921a77296927672a5a2859184 box17503_14_gram326_run16_eq (box17503_14_gram326_run24_eq)))

def box17503_14_gram326 : Tree 11 := .close 25 0x8120821021a921a77296927672a5a285918497a175a192a1a25184a082a0a9802180215051a850a8918484a190a1a0818031
private theorem box17503_14_gram326_checked : box17503_14_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram324_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram326_run (by decide +kernel)

def box17503_14_gram324 : Tree 11 := .split 8 0x9184a25184a0a98075a851a882a5a081 1 8 (116816701597386) box17503_14_gram325 box17503_14_gram326
private theorem box17503_14_gram324_checked : box17503_14_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram323_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram324_run box17503_14_gram324_left_eq box17503_14_gram324_right_eq box17503_14_gram325_checked box17503_14_gram326_checked

private def box17503_14_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram323_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a251873184a075a851a850a8718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram327_run0 : Option (Grid 11) := box17503_14_gram327_run0Rows.map Grid.ofRows
private theorem box17503_14_gram327_run0_eq : (box17503_14_gram323_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a251873184a075a851a850a8718387a184a1a081)) = box17503_14_gram327_run0 := by decide +kernel

private def box17503_14_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram327_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a2518731))).map Grid.toRows)
private def box17503_14_gram327_run8 : Option (Grid 11) := box17503_14_gram327_run8Rows.map Grid.ofRows
private theorem box17503_14_gram327_run8_eq : (box17503_14_gram327_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a2518731)) = box17503_14_gram327_run8 := by decide +kernel

private def box17503_14_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram327_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1904182a021a0a9809276a2857285))).map Grid.toRows)
private def box17503_14_gram327_run16 : Option (Grid 11) := box17503_14_gram327_run16Rows.map Grid.ofRows
private theorem box17503_14_gram327_run16_eq : (box17503_14_gram327_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1904182a021a0a9809276a2857285)) = box17503_14_gram327_run16 := by decide +kernel

private def box17503_14_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram327_run16.bind (run row17503Orientation.signs 4 0x809490a2a0829052))).map Grid.toRows)
private def box17503_14_gram327_run24 : Option (Grid 11) := box17503_14_gram327_run24Rows.map Grid.ofRows
private theorem box17503_14_gram327_run24_eq : (box17503_14_gram327_run16.bind (run row17503Orientation.signs 4 0x809490a2a0829052)) = box17503_14_gram327_run24 := by decide +kernel

private theorem box17503_14_gram327_run : box17503_14_gram323_right.bind (run row17503Orientation.signs 28 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a251873184a075a851a850a8718387a184a1a081) = box17503_14_gram327_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a251873184a075a851a850a8718387a184a1a081 box17503_14_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a2518731 box17503_14_gram327_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2a082905292a1904182a021a0a9809276a2857285 box17503_14_gram327_run16_eq (box17503_14_gram327_run24_eq)))

def box17503_14_gram327 : Tree 11 := .close 28 0x809490a2a082905292a1904182a021a0a9809276a28572859084978182a0918475a14081a251873184a075a851a850a8718387a184a1a081
private theorem box17503_14_gram327_checked : box17503_14_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram323_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram327_run (by decide +kernel)

def box17503_14_gram323 : Tree 11 := .split 4 0x9041408191a484a1 8 10 (-139024183135517) box17503_14_gram324 box17503_14_gram327
private theorem box17503_14_gram323_checked : box17503_14_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram319_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram323_run box17503_14_gram323_left_eq box17503_14_gram323_right_eq box17503_14_gram324_checked box17503_14_gram327_checked

def box17503_14_gram319 : Tree 11 := .split 6 0x518353a8a083a38187318031 1 10 (89710961707705) box17503_14_gram320 box17503_14_gram323
private theorem box17503_14_gram319_checked : box17503_14_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram318_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram319_run box17503_14_gram319_left_eq box17503_14_gram319_right_eq box17503_14_gram320_checked box17503_14_gram323_checked

private def box17503_14_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram318_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram328_run0 : Option (Grid 11) := box17503_14_gram328_run0Rows.map Grid.ofRows
private theorem box17503_14_gram328_run0_eq : (box17503_14_gram318_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram328_run0 := by decide +kernel

private theorem box17503_14_gram328_run : box17503_14_gram318_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram328_run0 :=
  box17503_14_gram328_run0_eq

private def box17503_14_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram328_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram328_left : Option (Grid 11) := box17503_14_gram328_leftRows.map Grid.ofRows
private theorem box17503_14_gram328_left_eq : splitChild? row17503Orientation.signs box17503_14_gram328_run0 0 0 1 10 (89710961707705) false = box17503_14_gram328_left := by decide +kernel

private def box17503_14_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram328_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram328_right : Option (Grid 11) := box17503_14_gram328_rightRows.map Grid.ofRows
private theorem box17503_14_gram328_right_eq : splitChild? row17503Orientation.signs box17503_14_gram328_run0 0 0 1 10 (89710961707705) true = box17503_14_gram328_right := by decide +kernel

private def box17503_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram328_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_14_gram329_run0 : Option (Grid 11) := box17503_14_gram329_run0Rows.map Grid.ofRows
private theorem box17503_14_gram329_run0_eq : (box17503_14_gram328_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_14_gram329_run0 := by decide +kernel

private theorem box17503_14_gram329_run : box17503_14_gram328_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_14_gram329_run0 :=
  box17503_14_gram329_run0_eq

private def box17503_14_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram329_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram329_left : Option (Grid 11) := box17503_14_gram329_leftRows.map Grid.ofRows
private theorem box17503_14_gram329_left_eq : splitChild? row17503Orientation.signs box17503_14_gram329_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram329_left := by decide +kernel

private def box17503_14_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram329_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram329_right : Option (Grid 11) := box17503_14_gram329_rightRows.map Grid.ofRows
private theorem box17503_14_gram329_right_eq : splitChild? row17503Orientation.signs box17503_14_gram329_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram329_right := by decide +kernel

private def box17503_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram329_left.bind (run row17503Orientation.signs 7 0x512050a882a5a285918484a1a081))).map Grid.toRows)
private def box17503_14_gram330_run0 : Option (Grid 11) := box17503_14_gram330_run0Rows.map Grid.ofRows
private theorem box17503_14_gram330_run0_eq : (box17503_14_gram329_left.bind (run row17503Orientation.signs 7 0x512050a882a5a285918484a1a081)) = box17503_14_gram330_run0 := by decide +kernel

private theorem box17503_14_gram330_run : box17503_14_gram329_left.bind (run row17503Orientation.signs 7 0x512050a882a5a285918484a1a081) = box17503_14_gram330_run0 :=
  box17503_14_gram330_run0_eq

private def box17503_14_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram330_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram330_left : Option (Grid 11) := box17503_14_gram330_leftRows.map Grid.ofRows
private theorem box17503_14_gram330_left_eq : splitChild? row17503Orientation.signs box17503_14_gram330_run0 0 0 1 8 (140773561118213) false = box17503_14_gram330_left := by decide +kernel

private def box17503_14_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram330_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram330_right : Option (Grid 11) := box17503_14_gram330_rightRows.map Grid.ofRows
private theorem box17503_14_gram330_right_eq : splitChild? row17503Orientation.signs box17503_14_gram330_run0 0 0 1 8 (140773561118213) true = box17503_14_gram330_right := by decide +kernel

private def box17503_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram330_left.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a980215051a850a89184908384a19381a0818031))).map Grid.toRows)
private def box17503_14_gram331_run0 : Option (Grid 11) := box17503_14_gram331_run0Rows.map Grid.ofRows
private theorem box17503_14_gram331_run0_eq : (box17503_14_gram330_left.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a980215051a850a89184908384a19381a0818031)) = box17503_14_gram331_run0 := by decide +kernel

private def box17503_14_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram331_run0.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a9802150))).map Grid.toRows)
private def box17503_14_gram331_run8 : Option (Grid 11) := box17503_14_gram331_run8Rows.map Grid.ofRows
private theorem box17503_14_gram331_run8_eq : (box17503_14_gram331_run0.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a9802150)) = box17503_14_gram331_run8 := by decide +kernel

private def box17503_14_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram331_run8.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a082))).map Grid.toRows)
private def box17503_14_gram331_run16 : Option (Grid 11) := box17503_14_gram331_run16Rows.map Grid.ofRows
private theorem box17503_14_gram331_run16_eq : (box17503_14_gram331_run8.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a082)) = box17503_14_gram331_run16 := by decide +kernel

private def box17503_14_gram331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram331_run16.bind (run row17503Orientation.signs 7 0x50929582905292a182a021a0a980))).map Grid.toRows)
private def box17503_14_gram331_run24 : Option (Grid 11) := box17503_14_gram331_run24Rows.map Grid.ofRows
private theorem box17503_14_gram331_run24_eq : (box17503_14_gram331_run16.bind (run row17503Orientation.signs 7 0x50929582905292a182a021a0a980)) = box17503_14_gram331_run24 := by decide +kernel

private theorem box17503_14_gram331_run : box17503_14_gram330_left.bind (run row17503Orientation.signs 31 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a980215051a850a89184908384a19381a0818031) = box17503_14_gram331_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a980215051a850a89184908384a19381a0818031 box17503_14_gram331_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a9802150 box17503_14_gram331_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a082 box17503_14_gram331_run16_eq (box17503_14_gram331_run24_eq)))

def box17503_14_gram331 : Tree 11 := .close 31 0x50929582905292a182a021a0a980958050a8927672a5a285908450a2a08297a175a190a14081a25182a0a980215051a850a89184908384a19381a0818031
private theorem box17503_14_gram331_checked : box17503_14_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram330_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram331_run (by decide +kernel)

private def box17503_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram330_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0a98051a89184908384a19381a0818031))).map Grid.toRows)
private def box17503_14_gram332_run0 : Option (Grid 11) := box17503_14_gram332_run0Rows.map Grid.ofRows
private theorem box17503_14_gram332_run0_eq : (box17503_14_gram330_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0a98051a89184908384a19381a0818031)) = box17503_14_gram332_run0 := by decide +kernel

private def box17503_14_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram332_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0))).map Grid.toRows)
private def box17503_14_gram332_run8 : Option (Grid 11) := box17503_14_gram332_run8Rows.map Grid.ofRows
private theorem box17503_14_gram332_run8_eq : (box17503_14_gram332_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0)) = box17503_14_gram332_run8 := by decide +kernel

private def box17503_14_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram332_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a0))).map Grid.toRows)
private def box17503_14_gram332_run16 : Option (Grid 11) := box17503_14_gram332_run16Rows.map Grid.ofRows
private theorem box17503_14_gram332_run16_eq : (box17503_14_gram332_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a0)) = box17503_14_gram332_run16 := by decide +kernel

private def box17503_14_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram332_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_14_gram332_run24 : Option (Grid 11) := box17503_14_gram332_run24Rows.map Grid.ofRows
private theorem box17503_14_gram332_run24_eq : (box17503_14_gram332_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_14_gram332_run24 := by decide +kernel

private theorem box17503_14_gram332_run : box17503_14_gram330_right.bind (run row17503Orientation.signs 25 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0a98051a89184908384a19381a0818031) = box17503_14_gram332_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0a98051a89184908384a19381a0818031 box17503_14_gram332_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0 box17503_14_gram332_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28597a192a1a251725182a0 box17503_14_gram332_run16_eq (box17503_14_gram332_run24_eq)))

def box17503_14_gram332 : Tree 11 := .close 25 0x21a772969276a28597a192a1a251725182a021a0a980a285908475a190a1408182a0a98051a89184908384a19381a0818031
private theorem box17503_14_gram332_checked : box17503_14_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram330_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram332_run (by decide +kernel)

def box17503_14_gram330 : Tree 11 := .split 7 0x512050a882a5a285918484a1a081 1 8 (140773561118213) box17503_14_gram331 box17503_14_gram332
private theorem box17503_14_gram330_checked : box17503_14_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram329_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram330_run box17503_14_gram330_left_eq box17503_14_gram330_right_eq box17503_14_gram331_checked box17503_14_gram332_checked

private def box17503_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram329_right.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251904151a8518353a884a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram333_run0 : Option (Grid 11) := box17503_14_gram333_run0Rows.map Grid.ofRows
private theorem box17503_14_gram333_run0_eq : (box17503_14_gram329_right.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251904151a8518353a884a140a1a381a081)) = box17503_14_gram333_run0 := by decide +kernel

private def box17503_14_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram333_run0.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251))).map Grid.toRows)
private def box17503_14_gram333_run8 : Option (Grid 11) := box17503_14_gram333_run8Rows.map Grid.ofRows
private theorem box17503_14_gram333_run8_eq : (box17503_14_gram333_run0.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251)) = box17503_14_gram333_run8 := by decide +kernel

private def box17503_14_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram333_run8.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a0))).map Grid.toRows)
private def box17503_14_gram333_run16 : Option (Grid 11) := box17503_14_gram333_run16Rows.map Grid.ofRows
private theorem box17503_14_gram333_run16_eq : (box17503_14_gram333_run8.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a0)) = box17503_14_gram333_run16 := by decide +kernel

private def box17503_14_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram333_run16.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a8))).map Grid.toRows)
private def box17503_14_gram333_run24 : Option (Grid 11) := box17503_14_gram333_run24Rows.map Grid.ofRows
private theorem box17503_14_gram333_run24_eq : (box17503_14_gram333_run16.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a8)) = box17503_14_gram333_run24 := by decide +kernel

private def box17503_14_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram333_run24.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a1))).map Grid.toRows)
private def box17503_14_gram333_run32 : Option (Grid 11) := box17503_14_gram333_run32Rows.map Grid.ofRows
private theorem box17503_14_gram333_run32_eq : (box17503_14_gram333_run24.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a1)) = box17503_14_gram333_run32 := by decide +kernel

private def box17503_14_gram333_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram333_run32.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276))).map Grid.toRows)
private def box17503_14_gram333_run40 : Option (Grid 11) := box17503_14_gram333_run40Rows.map Grid.ofRows
private theorem box17503_14_gram333_run40_eq : (box17503_14_gram333_run32.bind (run row17503Orientation.signs 8 0x7263634272a142a143818490321021a932a8429863a79276)) = box17503_14_gram333_run40 := by decide +kernel

private def box17503_14_gram333_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram333_run40.bind (run row17503Orientation.signs 4 0x7263634272a142a1))).map Grid.toRows)
private def box17503_14_gram333_run48 : Option (Grid 11) := box17503_14_gram333_run48Rows.map Grid.ofRows
private theorem box17503_14_gram333_run48_eq : (box17503_14_gram333_run40.bind (run row17503Orientation.signs 4 0x7263634272a142a1)) = box17503_14_gram333_run48 := by decide +kernel

private theorem box17503_14_gram333_run : box17503_14_gram329_right.bind (run row17503Orientation.signs 52 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251904151a8518353a884a140a1a381a081) = box17503_14_gram333_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251904151a8518353a884a140a1a381a081 box17503_14_gram333_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251 box17503_14_gram333_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a0 box17503_14_gram333_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a8 box17503_14_gram333_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a1 box17503_14_gram333_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x7263634272a142a143818490321021a932a8429863a79276 box17503_14_gram333_run40_eq (box17503_14_gram333_run48_eq))))))

def box17503_14_gram333 : Tree 11 := .close 52 0x7263634272a142a143818490321021a932a8429863a79276a28591a290a2a69297629052a94292a172a142a140a1a32182a021a0a98050a842989276a28591a2a08292a172a182a021a0a28582a042a0a28582a0a980a251904151a8518353a884a140a1a381a081
private theorem box17503_14_gram333_checked : box17503_14_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram329_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram333_run (by decide +kernel)

def box17503_14_gram329 : Tree 11 := .split 2 0xa031a381 8 10 (-139024183135517) box17503_14_gram330 box17503_14_gram333
private theorem box17503_14_gram329_checked : box17503_14_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram328_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram329_run box17503_14_gram329_left_eq box17503_14_gram329_right_eq box17503_14_gram330_checked box17503_14_gram333_checked

private def box17503_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram328_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram334_run0 : Option (Grid 11) := box17503_14_gram334_run0Rows.map Grid.ofRows
private theorem box17503_14_gram334_run0_eq : (box17503_14_gram328_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram334_run0 := by decide +kernel

private theorem box17503_14_gram334_run : box17503_14_gram328_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram334_run0 :=
  box17503_14_gram334_run0_eq

private def box17503_14_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram334_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram334_left : Option (Grid 11) := box17503_14_gram334_leftRows.map Grid.ofRows
private theorem box17503_14_gram334_left_eq : splitChild? row17503Orientation.signs box17503_14_gram334_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram334_left := by decide +kernel

private def box17503_14_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram334_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram334_right : Option (Grid 11) := box17503_14_gram334_rightRows.map Grid.ofRows
private theorem box17503_14_gram334_right_eq : splitChild? row17503Orientation.signs box17503_14_gram334_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram334_right := by decide +kernel

private def box17503_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram334_left.bind (run row17503Orientation.signs 8 0x90839381a03195a853a891a882a5a285a381))).map Grid.toRows)
private def box17503_14_gram335_run0 : Option (Grid 11) := box17503_14_gram335_run0Rows.map Grid.ofRows
private theorem box17503_14_gram335_run0_eq : (box17503_14_gram334_left.bind (run row17503Orientation.signs 8 0x90839381a03195a853a891a882a5a285a381)) = box17503_14_gram335_run0 := by decide +kernel

private def box17503_14_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram335_run0.bind (run row17503Orientation.signs 1 0x9083))).map Grid.toRows)
private def box17503_14_gram335_run8 : Option (Grid 11) := box17503_14_gram335_run8Rows.map Grid.ofRows
private theorem box17503_14_gram335_run8_eq : (box17503_14_gram335_run0.bind (run row17503Orientation.signs 1 0x9083)) = box17503_14_gram335_run8 := by decide +kernel

private theorem box17503_14_gram335_run : box17503_14_gram334_left.bind (run row17503Orientation.signs 9 0x90839381a03195a853a891a882a5a285a381) = box17503_14_gram335_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90839381a03195a853a891a882a5a285a381 box17503_14_gram335_run0_eq (box17503_14_gram335_run8_eq)

private def box17503_14_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram335_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram335_left : Option (Grid 11) := box17503_14_gram335_leftRows.map Grid.ofRows
private theorem box17503_14_gram335_left_eq : splitChild? row17503Orientation.signs box17503_14_gram335_run8 0 0 1 8 (140773561118213) false = box17503_14_gram335_left := by decide +kernel

private def box17503_14_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram335_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram335_right : Option (Grid 11) := box17503_14_gram335_rightRows.map Grid.ofRows
private theorem box17503_14_gram335_right_eq : splitChild? row17503Orientation.signs box17503_14_gram335_run8 0 0 1 8 (140773561118213) true = box17503_14_gram335_right := by decide +kernel

private def box17503_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram335_left.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a051a850a8518384a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram336_run0 : Option (Grid 11) := box17503_14_gram336_run0Rows.map Grid.ofRows
private theorem box17503_14_gram336_run0_eq : (box17503_14_gram335_left.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a051a850a8518384a190a1a981a0818031)) = box17503_14_gram336_run0 := by decide +kernel

private def box17503_14_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram336_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a0))).map Grid.toRows)
private def box17503_14_gram336_run8 : Option (Grid 11) := box17503_14_gram336_run8Rows.map Grid.ofRows
private theorem box17503_14_gram336_run8_eq : (box17503_14_gram336_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a0)) = box17503_14_gram336_run8 := by decide +kernel

private def box17503_14_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram336_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082))).map Grid.toRows)
private def box17503_14_gram336_run16 : Option (Grid 11) := box17503_14_gram336_run16Rows.map Grid.ofRows
private theorem box17503_14_gram336_run16_eq : (box17503_14_gram336_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082)) = box17503_14_gram336_run16 := by decide +kernel

private def box17503_14_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram336_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a1))).map Grid.toRows)
private def box17503_14_gram336_run24 : Option (Grid 11) := box17503_14_gram336_run24Rows.map Grid.ofRows
private theorem box17503_14_gram336_run24_eq : (box17503_14_gram336_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a121a0849064806120a28590a28692a082905292a1)) = box17503_14_gram336_run24 := by decide +kernel

private def box17503_14_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram336_run24.bind (run row17503Orientation.signs 7 0x21766194648272a142a121a08490))).map Grid.toRows)
private def box17503_14_gram336_run32 : Option (Grid 11) := box17503_14_gram336_run32Rows.map Grid.ofRows
private theorem box17503_14_gram336_run32_eq : (box17503_14_gram336_run24.bind (run row17503Orientation.signs 7 0x21766194648272a142a121a08490)) = box17503_14_gram336_run32 := by decide +kernel

private theorem box17503_14_gram336_run : box17503_14_gram335_left.bind (run row17503Orientation.signs 39 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a051a850a8518384a190a1a981a0818031) = box17503_14_gram336_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a051a850a8518384a190a1a981a0818031 box17503_14_gram336_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a0 box17503_14_gram336_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082 box17503_14_gram336_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194648272a142a121a0849064806120a28590a28692a082905292a1 box17503_14_gram336_run24_eq (box17503_14_gram336_run32_eq))))

def box17503_14_gram336 : Tree 11 := .close 39 0x21766194648272a142a121a0849064806120a28590a28692a082905292a182a042a021a0a980a28590849543a082605254a1438190814081a25182a021a051a850a8518384a190a1a981a0818031
private theorem box17503_14_gram336_checked : box17503_14_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram335_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram336_run (by decide +kernel)

private def box17503_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram335_right.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a850a887a184a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram337_run0 : Option (Grid 11) := box17503_14_gram337_run0Rows.map Grid.ofRows
private theorem box17503_14_gram337_run0_eq : (box17503_14_gram335_right.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a850a887a184a190a1a981a381a0818031)) = box17503_14_gram337_run0 := by decide +kernel

private def box17503_14_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram337_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a8))).map Grid.toRows)
private def box17503_14_gram337_run8 : Option (Grid 11) := box17503_14_gram337_run8Rows.map Grid.ofRows
private theorem box17503_14_gram337_run8_eq : (box17503_14_gram337_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a8)) = box17503_14_gram337_run8 := by decide +kernel

private def box17503_14_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram337_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285))).map Grid.toRows)
private def box17503_14_gram337_run16 : Option (Grid 11) := box17503_14_gram337_run16Rows.map Grid.ofRows
private theorem box17503_14_gram337_run16_eq : (box17503_14_gram337_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285)) = box17503_14_gram337_run16 := by decide +kernel

private def box17503_14_gram337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram337_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a1))).map Grid.toRows)
private def box17503_14_gram337_run24 : Option (Grid 11) := box17503_14_gram337_run24Rows.map Grid.ofRows
private theorem box17503_14_gram337_run24_eq : (box17503_14_gram337_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a1)) = box17503_14_gram337_run24 := by decide +kernel

private def box17503_14_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram337_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5))).map Grid.toRows)
private def box17503_14_gram337_run32 : Option (Grid 11) := box17503_14_gram337_run32Rows.map Grid.ofRows
private theorem box17503_14_gram337_run32_eq : (box17503_14_gram337_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5)) = box17503_14_gram337_run32 := by decide +kernel

private def box17503_14_gram337_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram337_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a1))).map Grid.toRows)
private def box17503_14_gram337_run40 : Option (Grid 11) := box17503_14_gram337_run40Rows.map Grid.ofRows
private theorem box17503_14_gram337_run40_eq : (box17503_14_gram337_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a1)) = box17503_14_gram337_run40 := by decide +kernel

private def box17503_14_gram337_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram337_run40.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1))).map Grid.toRows)
private def box17503_14_gram337_run48 : Option (Grid 11) := box17503_14_gram337_run48Rows.map Grid.ofRows
private theorem box17503_14_gram337_run48_eq : (box17503_14_gram337_run40.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1)) = box17503_14_gram337_run48 := by decide +kernel

private def box17503_14_gram337_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram337_run48.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_14_gram337_run56 : Option (Grid 11) := box17503_14_gram337_run56Rows.map Grid.ofRows
private theorem box17503_14_gram337_run56_eq : (box17503_14_gram337_run48.bind (run row17503Orientation.signs 1 0x4296)) = box17503_14_gram337_run56 := by decide +kernel

private theorem box17503_14_gram337_run : box17503_14_gram335_right.bind (run row17503Orientation.signs 57 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a850a887a184a190a1a981a381a0818031) = box17503_14_gram337_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a850a887a184a190a1a981a381a0818031 box17503_14_gram337_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a8 box17503_14_gram337_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285 box17503_14_gram337_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a1 box17503_14_gram337_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5 box17503_14_gram337_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a1 box17503_14_gram337_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927664536592637297a192a172a142a1 box17503_14_gram337_run48_eq (box17503_14_gram337_run56_eq)))))))

def box17503_14_gram337 : Tree 11 := .close 57 0x4296927664536592637297a192a172a142a19180321072969276718390a2905297a187a192a172a121a032a87296927687a5a28571838753954397a175a154a192a172a1a25182a042a021a0a98051a8a285718343819081408182a0512053a891a850a887a184a190a1a981a381a0818031
private theorem box17503_14_gram337_checked : box17503_14_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram335_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram337_run (by decide +kernel)

def box17503_14_gram335 : Tree 11 := .split 9 0x90839381a03195a853a891a882a5a285a381 1 8 (140773561118213) box17503_14_gram336 box17503_14_gram337
private theorem box17503_14_gram335_checked : box17503_14_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram334_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram335_run box17503_14_gram335_left_eq box17503_14_gram335_right_eq box17503_14_gram336_checked box17503_14_gram337_checked

private def box17503_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram334_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_14_gram338_run0 : Option (Grid 11) := box17503_14_gram338_run0Rows.map Grid.ofRows
private theorem box17503_14_gram338_run0_eq : (box17503_14_gram334_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_14_gram338_run0 := by decide +kernel

private theorem box17503_14_gram338_run : box17503_14_gram334_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_14_gram338_run0 :=
  box17503_14_gram338_run0_eq

private def box17503_14_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram338_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram338_left : Option (Grid 11) := box17503_14_gram338_leftRows.map Grid.ofRows
private theorem box17503_14_gram338_left_eq : splitChild? row17503Orientation.signs box17503_14_gram338_run0 0 0 1 8 (140773561118213) false = box17503_14_gram338_left := by decide +kernel

private def box17503_14_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram338_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram338_right : Option (Grid 11) := box17503_14_gram338_rightRows.map Grid.ofRows
private theorem box17503_14_gram338_right_eq : splitChild? row17503Orientation.signs box17503_14_gram338_run0 0 0 1 8 (140773561118213) true = box17503_14_gram338_right := by decide +kernel

private def box17503_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram338_left.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a2519031215051a850a89184518384a19381a0818031))).map Grid.toRows)
private def box17503_14_gram339_run0 : Option (Grid 11) := box17503_14_gram339_run0Rows.map Grid.ofRows
private theorem box17503_14_gram339_run0_eq : (box17503_14_gram338_left.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a2519031215051a850a89184518384a19381a0818031)) = box17503_14_gram339_run0 := by decide +kernel

private def box17503_14_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram339_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a25190312150))).map Grid.toRows)
private def box17503_14_gram339_run8 : Option (Grid 11) := box17503_14_gram339_run8Rows.map Grid.ofRows
private theorem box17503_14_gram339_run8_eq : (box17503_14_gram339_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a25190312150)) = box17503_14_gram339_run8 := by decide +kernel

private def box17503_14_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram339_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a192a1a25182a0))).map Grid.toRows)
private def box17503_14_gram339_run16 : Option (Grid 11) := box17503_14_gram339_run16Rows.map Grid.ofRows
private theorem box17503_14_gram339_run16_eq : (box17503_14_gram339_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a192a1a25182a0)) = box17503_14_gram339_run16 := by decide +kernel

private def box17503_14_gram339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram339_run16.bind (run row17503Orientation.signs 2 0x219821a7))).map Grid.toRows)
private def box17503_14_gram339_run24 : Option (Grid 11) := box17503_14_gram339_run24Rows.map Grid.ofRows
private theorem box17503_14_gram339_run24_eq : (box17503_14_gram339_run16.bind (run row17503Orientation.signs 2 0x219821a7)) = box17503_14_gram339_run24 := by decide +kernel

private theorem box17503_14_gram339_run : box17503_14_gram338_left.bind (run row17503Orientation.signs 26 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a2519031215051a850a89184518384a19381a0818031) = box17503_14_gram339_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a2519031215051a850a89184518384a19381a0818031 box17503_14_gram339_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a25190312150 box17503_14_gram339_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x219821a77296927672a5a28597a192a1a25182a0 box17503_14_gram339_run16_eq (box17503_14_gram339_run24_eq)))

def box17503_14_gram339 : Tree 11 := .close 26 0x219821a77296927672a5a28597a192a1a25182a021a0a98075a190a1a981a2519031215051a850a89184518384a19381a0818031
private theorem box17503_14_gram339_checked : box17503_14_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram338_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram339_run (by decide +kernel)

private def box17503_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram338_right.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0918487a3908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram340_run0 : Option (Grid 11) := box17503_14_gram340_run0Rows.map Grid.ofRows
private theorem box17503_14_gram340_run0_eq : (box17503_14_gram338_right.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0918487a3908384a1a3819381a0818031)) = box17503_14_gram340_run0 := by decide +kernel

private def box17503_14_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram340_run0.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0))).map Grid.toRows)
private def box17503_14_gram340_run8 : Option (Grid 11) := box17503_14_gram340_run8Rows.map Grid.ofRows
private theorem box17503_14_gram340_run8_eq : (box17503_14_gram340_run0.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0)) = box17503_14_gram340_run8 := by decide +kernel

private def box17503_14_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram340_run8.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980))).map Grid.toRows)
private def box17503_14_gram340_run16 : Option (Grid 11) := box17503_14_gram340_run16Rows.map Grid.ofRows
private theorem box17503_14_gram340_run16_eq : (box17503_14_gram340_run8.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980)) = box17503_14_gram340_run16 := by decide +kernel

private def box17503_14_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram340_run16.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a1))).map Grid.toRows)
private def box17503_14_gram340_run24 : Option (Grid 11) := box17503_14_gram340_run24Rows.map Grid.ofRows
private theorem box17503_14_gram340_run24_eq : (box17503_14_gram340_run16.bind (run row17503Orientation.signs 8 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a1)) = box17503_14_gram340_run24 := by decide +kernel

private def box17503_14_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram340_run24.bind (run row17503Orientation.signs 7 0x726474a26492746292a172a14298))).map Grid.toRows)
private def box17503_14_gram340_run32 : Option (Grid 11) := box17503_14_gram340_run32Rows.map Grid.ofRows
private theorem box17503_14_gram340_run32_eq : (box17503_14_gram340_run24.bind (run row17503Orientation.signs 7 0x726474a26492746292a172a14298)) = box17503_14_gram340_run32 := by decide +kernel

private theorem box17503_14_gram340_run : box17503_14_gram338_right.bind (run row17503Orientation.signs 39 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0918487a3908384a1a3819381a0818031) = box17503_14_gram340_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0918487a3908384a1a3819381a0818031 box17503_14_gram340_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0 box17503_14_gram340_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980 box17503_14_gram340_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a1 box17503_14_gram340_run24_eq (box17503_14_gram340_run32_eq))))

def box17503_14_gram340 : Tree 11 := .close 39 0x726474a26492746292a172a1429864a772969276a28591a2a692976292a172a142a182a042a021a0a28582a0a980a285908474a190a1a9817481408182a0918487a3908384a1a3819381a0818031
private theorem box17503_14_gram340_checked : box17503_14_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram338_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram340_run (by decide +kernel)

def box17503_14_gram338 : Tree 11 := .split 3 0x53a8a083a381 1 8 (140773561118213) box17503_14_gram339 box17503_14_gram340
private theorem box17503_14_gram338_checked : box17503_14_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram334_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram338_run box17503_14_gram338_left_eq box17503_14_gram338_right_eq box17503_14_gram339_checked box17503_14_gram340_checked

def box17503_14_gram334 : Tree 11 := .split 1 0x91a4 8 10 (-139024183135517) box17503_14_gram335 box17503_14_gram338
private theorem box17503_14_gram334_checked : box17503_14_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram328_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram334_run box17503_14_gram334_left_eq box17503_14_gram334_right_eq box17503_14_gram335_checked box17503_14_gram338_checked

def box17503_14_gram328 : Tree 11 := .split 1 0x8031 1 10 (89710961707705) box17503_14_gram329 box17503_14_gram334
private theorem box17503_14_gram328_checked : box17503_14_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram318_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram328_run box17503_14_gram328_left_eq box17503_14_gram328_right_eq box17503_14_gram329_checked box17503_14_gram334_checked

def box17503_14_gram318 : Tree 11 := .split 2 0x82a5a285 1 8 (128795131357800) box17503_14_gram319 box17503_14_gram328
private theorem box17503_14_gram318_checked : box17503_14_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram317_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram318_run box17503_14_gram318_left_eq box17503_14_gram318_right_eq box17503_14_gram319_checked box17503_14_gram328_checked

private def box17503_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram317_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_14_gram341_run0 : Option (Grid 11) := box17503_14_gram341_run0Rows.map Grid.ofRows
private theorem box17503_14_gram341_run0_eq : (box17503_14_gram317_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_14_gram341_run0 := by decide +kernel

private theorem box17503_14_gram341_run : box17503_14_gram317_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_14_gram341_run0 :=
  box17503_14_gram341_run0_eq

private def box17503_14_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram341_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram341_left : Option (Grid 11) := box17503_14_gram341_leftRows.map Grid.ofRows
private theorem box17503_14_gram341_left_eq : splitChild? row17503Orientation.signs box17503_14_gram341_run0 0 0 1 8 (128795131357800) false = box17503_14_gram341_left := by decide +kernel

private def box17503_14_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram341_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram341_right : Option (Grid 11) := box17503_14_gram341_rightRows.map Grid.ofRows
private theorem box17503_14_gram341_right_eq : splitChild? row17503Orientation.signs box17503_14_gram341_run0 0 0 1 8 (128795131357800) true = box17503_14_gram341_right := by decide +kernel

private def box17503_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram341_left.bind (run row17503Orientation.signs 6 0x51a8518353a8a38187318031))).map Grid.toRows)
private def box17503_14_gram342_run0 : Option (Grid 11) := box17503_14_gram342_run0Rows.map Grid.ofRows
private theorem box17503_14_gram342_run0_eq : (box17503_14_gram341_left.bind (run row17503Orientation.signs 6 0x51a8518353a8a38187318031)) = box17503_14_gram342_run0 := by decide +kernel

private theorem box17503_14_gram342_run : box17503_14_gram341_left.bind (run row17503Orientation.signs 6 0x51a8518353a8a38187318031) = box17503_14_gram342_run0 :=
  box17503_14_gram342_run0_eq

private def box17503_14_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram342_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram342_left : Option (Grid 11) := box17503_14_gram342_leftRows.map Grid.ofRows
private theorem box17503_14_gram342_left_eq : splitChild? row17503Orientation.signs box17503_14_gram342_run0 0 0 1 10 (89710961707705) false = box17503_14_gram342_left := by decide +kernel

private def box17503_14_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram342_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram342_right : Option (Grid 11) := box17503_14_gram342_rightRows.map Grid.ofRows
private theorem box17503_14_gram342_right_eq : splitChild? row17503Orientation.signs box17503_14_gram342_run0 0 0 1 10 (89710961707705) true = box17503_14_gram342_right := by decide +kernel

private def box17503_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram342_left.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a1904175a8a28587a384a182a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram343_run0 : Option (Grid 11) := box17503_14_gram343_run0Rows.map Grid.ofRows
private theorem box17503_14_gram343_run0_eq : (box17503_14_gram342_left.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a1904175a8a28587a384a182a1a381a081a251)) = box17503_14_gram343_run0 := by decide +kernel

private def box17503_14_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram343_run0.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a19041))).map Grid.toRows)
private def box17503_14_gram343_run8 : Option (Grid 11) := box17503_14_gram343_run8Rows.map Grid.ofRows
private theorem box17503_14_gram343_run8_eq : (box17503_14_gram343_run0.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a19041)) = box17503_14_gram343_run8 := by decide +kernel

private def box17503_14_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram343_run8.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087))).map Grid.toRows)
private def box17503_14_gram343_run16 : Option (Grid 11) := box17503_14_gram343_run16Rows.map Grid.ofRows
private theorem box17503_14_gram343_run16_eq : (box17503_14_gram343_run8.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087)) = box17503_14_gram343_run16 := by decide +kernel

private def box17503_14_gram343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram343_run16.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a1))).map Grid.toRows)
private def box17503_14_gram343_run24 : Option (Grid 11) := box17503_14_gram343_run24Rows.map Grid.ofRows
private theorem box17503_14_gram343_run24_eq : (box17503_14_gram343_run16.bind (run row17503Orientation.signs 8 0x721021a972969276a285728575a192a1)) = box17503_14_gram343_run24 := by decide +kernel

private theorem box17503_14_gram343_run : box17503_14_gram342_left.bind (run row17503Orientation.signs 32 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a1904175a8a28587a384a182a1a381a081a251) = box17503_14_gram343_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a1904175a8a28587a384a182a1a381a081a251 box17503_14_gram343_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a19041 box17503_14_gram343_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087 box17503_14_gram343_run16_eq (box17503_14_gram343_run24_eq)))

def box17503_14_gram343 : Tree 11 := .close 32 0x721021a972969276a285728575a192a19781a251703182a021a0a9805187a087a28591847183708387a175a182a1904175a8a28587a384a182a1a381a081a251
private theorem box17503_14_gram343_checked : box17503_14_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram342_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram343_run (by decide +kernel)

private def box17503_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram342_right.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1408175a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_14_gram344_run0 : Option (Grid 11) := box17503_14_gram344_run0Rows.map Grid.ofRows
private theorem box17503_14_gram344_run0_eq : (box17503_14_gram342_right.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1408175a851a887a384a1a381a081a371)) = box17503_14_gram344_run0 := by decide +kernel

private def box17503_14_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram344_run0.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1))).map Grid.toRows)
private def box17503_14_gram344_run8 : Option (Grid 11) := box17503_14_gram344_run8Rows.map Grid.ofRows
private theorem box17503_14_gram344_run8_eq : (box17503_14_gram344_run0.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1)) = box17503_14_gram344_run8 := by decide +kernel

private def box17503_14_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram344_run8.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251))).map Grid.toRows)
private def box17503_14_gram344_run16 : Option (Grid 11) := box17503_14_gram344_run16Rows.map Grid.ofRows
private theorem box17503_14_gram344_run16_eq : (box17503_14_gram344_run8.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251)) = box17503_14_gram344_run16 := by decide +kernel

private def box17503_14_gram344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram344_run16.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a19041))).map Grid.toRows)
private def box17503_14_gram344_run24 : Option (Grid 11) := box17503_14_gram344_run24Rows.map Grid.ofRows
private theorem box17503_14_gram344_run24_eq : (box17503_14_gram344_run16.bind (run row17503Orientation.signs 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a19041)) = box17503_14_gram344_run24 := by decide +kernel

private def box17503_14_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram344_run24.bind (run row17503Orientation.signs 8 0xa42042989276a2859285728597814081))).map Grid.toRows)
private def box17503_14_gram344_run32 : Option (Grid 11) := box17503_14_gram344_run32Rows.map Grid.ofRows
private theorem box17503_14_gram344_run32_eq : (box17503_14_gram344_run24.bind (run row17503Orientation.signs 8 0xa42042989276a2859285728597814081)) = box17503_14_gram344_run32 := by decide +kernel

private theorem box17503_14_gram344_run : box17503_14_gram342_right.bind (run row17503Orientation.signs 40 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1408175a851a887a384a1a381a081a371) = box17503_14_gram344_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1408175a851a887a384a1a381a081a371 box17503_14_gram344_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1 box17503_14_gram344_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251 box17503_14_gram344_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa42042989276a285928572859781408182a042a09580a2859184908475a19041 box17503_14_gram344_run24_eq (box17503_14_gram344_run32_eq))))

def box17503_14_gram344 : Tree 11 := .close 40 0xa42042989276a285928572859781408182a042a09580a2859184908475a1904184a082a050a8a087918482a14081a251873184a070a85187a087718387a175a1408175a851a887a384a1a381a081a371
private theorem box17503_14_gram344_checked : box17503_14_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram342_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram344_run (by decide +kernel)

def box17503_14_gram342 : Tree 11 := .split 6 0x51a8518353a8a38187318031 1 10 (89710961707705) box17503_14_gram343 box17503_14_gram344
private theorem box17503_14_gram342_checked : box17503_14_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram341_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram342_run box17503_14_gram342_left_eq box17503_14_gram342_right_eq box17503_14_gram343_checked box17503_14_gram344_checked

private def box17503_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram341_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram345_run0 : Option (Grid 11) := box17503_14_gram345_run0Rows.map Grid.ofRows
private theorem box17503_14_gram345_run0_eq : (box17503_14_gram341_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram345_run0 := by decide +kernel

private theorem box17503_14_gram345_run : box17503_14_gram341_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram345_run0 :=
  box17503_14_gram345_run0_eq

private def box17503_14_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram345_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram345_left : Option (Grid 11) := box17503_14_gram345_leftRows.map Grid.ofRows
private theorem box17503_14_gram345_left_eq : splitChild? row17503Orientation.signs box17503_14_gram345_run0 0 0 1 10 (89710961707705) false = box17503_14_gram345_left := by decide +kernel

private def box17503_14_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram345_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram345_right : Option (Grid 11) := box17503_14_gram345_rightRows.map Grid.ofRows
private theorem box17503_14_gram345_right_eq : splitChild? row17503Orientation.signs box17503_14_gram345_run0 0 0 1 10 (89710961707705) true = box17503_14_gram345_right := by decide +kernel

private def box17503_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram345_left.bind (run row17503Orientation.signs 8 0xa251518787a187a575a151a85183408175a853a884a1a381))).map Grid.toRows)
private def box17503_14_gram346_run0 : Option (Grid 11) := box17503_14_gram346_run0Rows.map Grid.ofRows
private theorem box17503_14_gram346_run0_eq : (box17503_14_gram345_left.bind (run row17503Orientation.signs 8 0xa251518787a187a575a151a85183408175a853a884a1a381)) = box17503_14_gram346_run0 := by decide +kernel

private def box17503_14_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram346_run0.bind (run row17503Orientation.signs 4 0xa251518787a187a5))).map Grid.toRows)
private def box17503_14_gram346_run8 : Option (Grid 11) := box17503_14_gram346_run8Rows.map Grid.ofRows
private theorem box17503_14_gram346_run8_eq : (box17503_14_gram346_run0.bind (run row17503Orientation.signs 4 0xa251518787a187a5)) = box17503_14_gram346_run8 := by decide +kernel

private theorem box17503_14_gram346_run : box17503_14_gram345_left.bind (run row17503Orientation.signs 12 0xa251518787a187a575a151a85183408175a853a884a1a381) = box17503_14_gram346_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa251518787a187a575a151a85183408175a853a884a1a381 box17503_14_gram346_run0_eq (box17503_14_gram346_run8_eq)

private def box17503_14_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram346_run8 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram346_left : Option (Grid 11) := box17503_14_gram346_leftRows.map Grid.ofRows
private theorem box17503_14_gram346_left_eq : splitChild? row17503Orientation.signs box17503_14_gram346_run8 0 0 8 10 (-114367572421611) false = box17503_14_gram346_left := by decide +kernel

private def box17503_14_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram346_run8 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram346_right : Option (Grid 11) := box17503_14_gram346_rightRows.map Grid.ofRows
private theorem box17503_14_gram346_right_eq : splitChild? row17503Orientation.signs box17503_14_gram346_run8 0 0 8 10 (-114367572421611) true = box17503_14_gram346_right := by decide +kernel

private def box17503_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram346_left.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a082a5918490434381a25184a051a8a081))).map Grid.toRows)
private def box17503_14_gram347_run0 : Option (Grid 11) := box17503_14_gram347_run0Rows.map Grid.ofRows
private theorem box17503_14_gram347_run0_eq : (box17503_14_gram346_left.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a082a5918490434381a25184a051a8a081)) = box17503_14_gram347_run0 := by decide +kernel

private def box17503_14_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram347_run0.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a0))).map Grid.toRows)
private def box17503_14_gram347_run8 : Option (Grid 11) := box17503_14_gram347_run8Rows.map Grid.ofRows
private theorem box17503_14_gram347_run8_eq : (box17503_14_gram347_run0.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a0)) = box17503_14_gram347_run8 := by decide +kernel

private def box17503_14_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram347_run8.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285728592a1))).map Grid.toRows)
private def box17503_14_gram347_run16 : Option (Grid 11) := box17503_14_gram347_run16Rows.map Grid.ofRows
private theorem box17503_14_gram347_run16_eq : (box17503_14_gram347_run8.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285728592a1)) = box17503_14_gram347_run16 := by decide +kernel

private theorem box17503_14_gram347_run : box17503_14_gram346_left.bind (run row17503Orientation.signs 24 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a082a5918490434381a25184a051a8a081) = box17503_14_gram347_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a082a5918490434381a25184a051a8a081 box17503_14_gram347_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a0 box17503_14_gram347_run8_eq (box17503_14_gram347_run16_eq))

def box17503_14_gram347 : Tree 11 := .close 24 0xa24121a021a942989276a285728592a182a042a021a0a980a2859781904182a082a5918490434381a25184a051a8a081
private theorem box17503_14_gram347_checked : box17503_14_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram347_run (by decide +kernel)

private def box17503_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram346_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a285918484a082a0a0877183708387a184a1a081))).map Grid.toRows)
private def box17503_14_gram348_run0 : Option (Grid 11) := box17503_14_gram348_run0Rows.map Grid.ofRows
private theorem box17503_14_gram348_run0_eq : (box17503_14_gram346_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a285918484a082a0a0877183708387a184a1a081)) = box17503_14_gram348_run0 := by decide +kernel

private def box17503_14_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram348_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a2859184))).map Grid.toRows)
private def box17503_14_gram348_run8 : Option (Grid 11) := box17503_14_gram348_run8Rows.map Grid.ofRows
private theorem box17503_14_gram348_run8_eq : (box17503_14_gram348_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a2859184)) = box17503_14_gram348_run8 := by decide +kernel

private def box17503_14_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram348_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_14_gram348_run16 : Option (Grid 11) := box17503_14_gram348_run16Rows.map Grid.ofRows
private theorem box17503_14_gram348_run16_eq : (box17503_14_gram348_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_14_gram348_run16 := by decide +kernel

private theorem box17503_14_gram348_run : box17503_14_gram346_right.bind (run row17503Orientation.signs 18 0xa21021a99276a2857285a981978182a0a285918484a082a0a0877183708387a184a1a081) = box17503_14_gram348_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a2857285a981978182a0a285918484a082a0a0877183708387a184a1a081 box17503_14_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a2857285a981978182a0a2859184 box17503_14_gram348_run8_eq (box17503_14_gram348_run16_eq))

def box17503_14_gram348 : Tree 11 := .close 18 0xa21021a99276a2857285a981978182a0a285918484a082a0a0877183708387a184a1a081
private theorem box17503_14_gram348_checked : box17503_14_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram346_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram348_run (by decide +kernel)

def box17503_14_gram346 : Tree 11 := .split 12 0xa251518787a187a575a151a85183408175a853a884a1a381 8 10 (-114367572421611) box17503_14_gram347 box17503_14_gram348
private theorem box17503_14_gram346_checked : box17503_14_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram346_run box17503_14_gram346_left_eq box17503_14_gram346_right_eq box17503_14_gram347_checked box17503_14_gram348_checked

private def box17503_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram345_right.bind (run row17503Orientation.signs 3 0x408151a484a1))).map Grid.toRows)
private def box17503_14_gram349_run0 : Option (Grid 11) := box17503_14_gram349_run0Rows.map Grid.ofRows
private theorem box17503_14_gram349_run0_eq : (box17503_14_gram345_right.bind (run row17503Orientation.signs 3 0x408151a484a1)) = box17503_14_gram349_run0 := by decide +kernel

private theorem box17503_14_gram349_run : box17503_14_gram345_right.bind (run row17503Orientation.signs 3 0x408151a484a1) = box17503_14_gram349_run0 :=
  box17503_14_gram349_run0_eq

private def box17503_14_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram349_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram349_left : Option (Grid 11) := box17503_14_gram349_leftRows.map Grid.ofRows
private theorem box17503_14_gram349_left_eq : splitChild? row17503Orientation.signs box17503_14_gram349_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram349_left := by decide +kernel

private def box17503_14_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram349_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram349_right : Option (Grid 11) := box17503_14_gram349_rightRows.map Grid.ofRows
private theorem box17503_14_gram349_right_eq : splitChild? row17503Orientation.signs box17503_14_gram349_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram349_right := by decide +kernel

private def box17503_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram349_left.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a8918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram350_run0 : Option (Grid 11) := box17503_14_gram350_run0Rows.map Grid.ofRows
private theorem box17503_14_gram350_run0_eq : (box17503_14_gram349_left.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a8918484a1a381a081)) = box17503_14_gram350_run0 := by decide +kernel

private def box17503_14_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram350_run0.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a980))).map Grid.toRows)
private def box17503_14_gram350_run8 : Option (Grid 11) := box17503_14_gram350_run8Rows.map Grid.ofRows
private theorem box17503_14_gram350_run8_eq : (box17503_14_gram350_run0.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a980)) = box17503_14_gram350_run8 := by decide +kernel

private def box17503_14_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram350_run8.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a1))).map Grid.toRows)
private def box17503_14_gram350_run16 : Option (Grid 11) := box17503_14_gram350_run16Rows.map Grid.ofRows
private theorem box17503_14_gram350_run16_eq : (box17503_14_gram350_run8.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a1)) = box17503_14_gram350_run16 := by decide +kernel

private def box17503_14_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram350_run16.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276))).map Grid.toRows)
private def box17503_14_gram350_run24 : Option (Grid 11) := box17503_14_gram350_run24Rows.map Grid.ofRows
private theorem box17503_14_gram350_run24_eq : (box17503_14_gram350_run16.bind (run row17503Orientation.signs 8 0x809490a292a190a1a941927691a272a1a9419276)) = box17503_14_gram350_run24 := by decide +kernel

private def box17503_14_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram350_run24.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_14_gram350_run32 : Option (Grid 11) := box17503_14_gram350_run32Rows.map Grid.ofRows
private theorem box17503_14_gram350_run32_eq : (box17503_14_gram350_run24.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_14_gram350_run32 := by decide +kernel

private theorem box17503_14_gram350_run : box17503_14_gram349_left.bind (run row17503Orientation.signs 34 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a8918484a1a381a081) = box17503_14_gram350_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a8918484a1a381a081 box17503_14_gram350_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a980 box17503_14_gram350_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a1 box17503_14_gram350_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a292a190a1a941927691a272a1a9419276 box17503_14_gram350_run24_eq (box17503_14_gram350_run32_eq))))

def box17503_14_gram350 : Tree 11 := .close 34 0x809490a292a190a1a941927691a272a1a9419276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a8918484a1a381a081
private theorem box17503_14_gram350_checked : box17503_14_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram349_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram350_run (by decide +kernel)

private def box17503_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram349_right.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a285408182a087a1a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram351_run0 : Option (Grid 11) := box17503_14_gram351_run0Rows.map Grid.ofRows
private theorem box17503_14_gram351_run0_eq : (box17503_14_gram349_right.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a285408182a087a1a25151a887a384a1a381a081)) = box17503_14_gram351_run0 := by decide +kernel

private def box17503_14_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram351_run0.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a2854081))).map Grid.toRows)
private def box17503_14_gram351_run8 : Option (Grid 11) := box17503_14_gram351_run8Rows.map Grid.ofRows
private theorem box17503_14_gram351_run8_eq : (box17503_14_gram351_run0.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a2854081)) = box17503_14_gram351_run8 := by decide +kernel

private def box17503_14_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram351_run8.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a9819781438182a0))).map Grid.toRows)
private def box17503_14_gram351_run16 : Option (Grid 11) := box17503_14_gram351_run16Rows.map Grid.ofRows
private theorem box17503_14_gram351_run16_eq : (box17503_14_gram351_run8.bind (run row17503Orientation.signs 8 0x9183934232404298927692a172a142a1a9819781438182a0)) = box17503_14_gram351_run16 := by decide +kernel

private def box17503_14_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram351_run16.bind (run row17503Orientation.signs 4 0x9183934232404298))).map Grid.toRows)
private def box17503_14_gram351_run24 : Option (Grid 11) := box17503_14_gram351_run24Rows.map Grid.ofRows
private theorem box17503_14_gram351_run24_eq : (box17503_14_gram351_run16.bind (run row17503Orientation.signs 4 0x9183934232404298)) = box17503_14_gram351_run24 := by decide +kernel

private theorem box17503_14_gram351_run : box17503_14_gram349_right.bind (run row17503Orientation.signs 28 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a285408182a087a1a25151a887a384a1a381a081) = box17503_14_gram351_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a285408182a087a1a25151a887a384a1a381a081 box17503_14_gram351_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a2854081 box17503_14_gram351_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9183934232404298927692a172a142a1a9819781438182a0 box17503_14_gram351_run16_eq (box17503_14_gram351_run24_eq)))

def box17503_14_gram351 : Tree 11 := .close 28 0x9183934232404298927692a172a142a1a9819781438182a042a021a0a285918484a082a0a285408182a087a1a25151a887a384a1a381a081
private theorem box17503_14_gram351_checked : box17503_14_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram349_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram351_run (by decide +kernel)

def box17503_14_gram349 : Tree 11 := .split 3 0x408151a484a1 8 10 (-114367572421611) box17503_14_gram350 box17503_14_gram351
private theorem box17503_14_gram349_checked : box17503_14_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram345_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram349_run box17503_14_gram349_left_eq box17503_14_gram349_right_eq box17503_14_gram350_checked box17503_14_gram351_checked

def box17503_14_gram345 : Tree 11 := .split 1 0x8031 1 10 (89710961707705) box17503_14_gram346 box17503_14_gram349
private theorem box17503_14_gram345_checked : box17503_14_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram341_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram345_run box17503_14_gram345_left_eq box17503_14_gram345_right_eq box17503_14_gram346_checked box17503_14_gram349_checked

def box17503_14_gram341 : Tree 11 := .split 3 0xa041408184a1 1 8 (128795131357800) box17503_14_gram342 box17503_14_gram345
private theorem box17503_14_gram341_checked : box17503_14_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram317_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram341_run box17503_14_gram341_left_eq box17503_14_gram341_right_eq box17503_14_gram342_checked box17503_14_gram345_checked

def box17503_14_gram317 : Tree 11 := .split 1 0xa371 8 10 (-126695877778564) box17503_14_gram318 box17503_14_gram341
theorem box17503_14_gram317_checked : box17503_14_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram301_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram317_run box17503_14_gram317_left_eq box17503_14_gram317_right_eq box17503_14_gram318_checked box17503_14_gram341_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
