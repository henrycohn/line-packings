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
private def box17503_12_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1229_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_12_gram1230_run0 : Option (Grid 11) := box17503_12_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1230_run0_eq : (box17503_12_gram1229_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_12_gram1230_run0 := by decide +kernel

private theorem box17503_12_gram1230_run : box17503_12_gram1229_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_12_gram1230_run0 :=
  box17503_12_gram1230_run0_eq

private def box17503_12_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1230_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram1230_left : Option (Grid 11) := box17503_12_gram1230_leftRows.map Grid.ofRows
private theorem box17503_12_gram1230_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1230_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram1230_left := by decide +kernel

private def box17503_12_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1230_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram1230_right : Option (Grid 11) := box17503_12_gram1230_rightRows.map Grid.ofRows
private theorem box17503_12_gram1230_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1230_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram1230_right := by decide +kernel

private theorem box17503_12_gram1231_run : box17503_12_gram1230_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1230_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1230_left

private def box17503_12_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1230_left 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1231_left : Option (Grid 11) := box17503_12_gram1231_leftRows.map Grid.ofRows
private theorem box17503_12_gram1231_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1230_left 0 0 1 8 (127412003606019) false = box17503_12_gram1231_left := by decide +kernel

private def box17503_12_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1230_left 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1231_right : Option (Grid 11) := box17503_12_gram1231_rightRows.map Grid.ofRows
private theorem box17503_12_gram1231_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1230_left 0 0 1 8 (127412003606019) true = box17503_12_gram1231_right := by decide +kernel

private def box17503_12_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1231_left.bind (run row17503Orientation.signs 8 0x90419184408184a05183a08153a8a08384a1a38187318031))).map Grid.toRows)
private def box17503_12_gram1232_run0 : Option (Grid 11) := box17503_12_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1232_run0_eq : (box17503_12_gram1231_left.bind (run row17503Orientation.signs 8 0x90419184408184a05183a08153a8a08384a1a38187318031)) = box17503_12_gram1232_run0 := by decide +kernel

private def box17503_12_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1232_run0.bind (run row17503Orientation.signs 4 0x90419184408184a0))).map Grid.toRows)
private def box17503_12_gram1232_run8 : Option (Grid 11) := box17503_12_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1232_run8_eq : (box17503_12_gram1232_run0.bind (run row17503Orientation.signs 4 0x90419184408184a0)) = box17503_12_gram1232_run8 := by decide +kernel

private theorem box17503_12_gram1232_run : box17503_12_gram1231_left.bind (run row17503Orientation.signs 12 0x90419184408184a05183a08153a8a08384a1a38187318031) = box17503_12_gram1232_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90419184408184a05183a08153a8a08384a1a38187318031 box17503_12_gram1232_run0_eq (box17503_12_gram1232_run8_eq)

private def box17503_12_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1232_run8 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1232_left : Option (Grid 11) := box17503_12_gram1232_leftRows.map Grid.ofRows
private theorem box17503_12_gram1232_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1232_run8 0 0 1 10 (112815980040712) false = box17503_12_gram1232_left := by decide +kernel

private def box17503_12_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1232_run8 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1232_right : Option (Grid 11) := box17503_12_gram1232_rightRows.map Grid.ofRows
private theorem box17503_12_gram1232_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1232_run8 0 0 1 10 (112815980040712) true = box17503_12_gram1232_right := by decide +kernel

private def box17503_12_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1232_left.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081a25184a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1233_run0 : Option (Grid 11) := box17503_12_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1233_run0_eq : (box17503_12_gram1232_left.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081a25184a075a851a887a384a1a381a081)) = box17503_12_gram1233_run0 := by decide +kernel

private def box17503_12_gram1233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1233_run0.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081))).map Grid.toRows)
private def box17503_12_gram1233_run8 : Option (Grid 11) := box17503_12_gram1233_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1233_run8_eq : (box17503_12_gram1233_run0.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081)) = box17503_12_gram1233_run8 := by decide +kernel

private def box17503_12_gram1233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1233_run8.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285))).map Grid.toRows)
private def box17503_12_gram1233_run16 : Option (Grid 11) := box17503_12_gram1233_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1233_run16_eq : (box17503_12_gram1233_run8.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285)) = box17503_12_gram1233_run16 := by decide +kernel

private def box17503_12_gram1233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1233_run16.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781))).map Grid.toRows)
private def box17503_12_gram1233_run24 : Option (Grid 11) := box17503_12_gram1233_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1233_run24_eq : (box17503_12_gram1233_run16.bind (run row17503Orientation.signs 8 0x721021a972969276a28592857285918475a1a9819781)) = box17503_12_gram1233_run24 := by decide +kernel

private def box17503_12_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1233_run24.bind (run row17503Orientation.signs 3 0x721021a97296))).map Grid.toRows)
private def box17503_12_gram1233_run32 : Option (Grid 11) := box17503_12_gram1233_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1233_run32_eq : (box17503_12_gram1233_run24.bind (run row17503Orientation.signs 3 0x721021a97296)) = box17503_12_gram1233_run32 := by decide +kernel

private theorem box17503_12_gram1233_run : box17503_12_gram1232_left.bind (run row17503Orientation.signs 35 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081a25184a075a851a887a384a1a381a081) = box17503_12_gram1233_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081a25184a075a851a887a384a1a381a081 box17503_12_gram1233_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081 box17503_12_gram1233_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285 box17503_12_gram1233_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x721021a972969276a28592857285918475a1a9819781 box17503_12_gram1233_run24_eq (box17503_12_gram1233_run32_eq))))

def box17503_12_gram1233 : Tree 11 := .close 35 0x721021a972969276a28592857285918475a1a9819781873184a082a0958050a85187a087a285918490847183708387a175a182a14081a25184a075a851a887a384a1a381a081
private theorem box17503_12_gram1233_checked : box17503_12_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1232_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1233_run (by decide +kernel)

private def box17503_12_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1232_right.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a04081a25184a051a850a8a041))).map Grid.toRows)
private def box17503_12_gram1234_run0 : Option (Grid 11) := box17503_12_gram1234_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1234_run0_eq : (box17503_12_gram1232_right.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a04081a25184a051a850a8a041)) = box17503_12_gram1234_run0 := by decide +kernel

private def box17503_12_gram1234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1234_run0.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a2854081))).map Grid.toRows)
private def box17503_12_gram1234_run8 : Option (Grid 11) := box17503_12_gram1234_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1234_run8_eq : (box17503_12_gram1234_run0.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a2854081)) = box17503_12_gram1234_run8 := by decide +kernel

private def box17503_12_gram1234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1234_run8.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580))).map Grid.toRows)
private def box17503_12_gram1234_run16 : Option (Grid 11) := box17503_12_gram1234_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1234_run16_eq : (box17503_12_gram1234_run8.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580)) = box17503_12_gram1234_run16 := by decide +kernel

private def box17503_12_gram1234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1234_run16.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940))).map Grid.toRows)
private def box17503_12_gram1234_run24 : Option (Grid 11) := box17503_12_gram1234_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1234_run24_eq : (box17503_12_gram1234_run16.bind (run row17503Orientation.signs 8 0x918081408410409891a490a2905292a1a940)) = box17503_12_gram1234_run24 := by decide +kernel

private def box17503_12_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1234_run24.bind (run row17503Orientation.signs 1 0x9180))).map Grid.toRows)
private def box17503_12_gram1234_run32 : Option (Grid 11) := box17503_12_gram1234_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1234_run32_eq : (box17503_12_gram1234_run24.bind (run row17503Orientation.signs 1 0x9180)) = box17503_12_gram1234_run32 := by decide +kernel

private theorem box17503_12_gram1234_run : box17503_12_gram1232_right.bind (run row17503Orientation.signs 33 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a04081a25184a051a850a8a041) = box17503_12_gram1234_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a04081a25184a051a850a8a041 box17503_12_gram1234_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a2854081 box17503_12_gram1234_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580 box17503_12_gram1234_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x918081408410409891a490a2905292a1a940 box17503_12_gram1234_run24_eq (box17503_12_gram1234_run32_eq))))

def box17503_12_gram1234 : Tree 11 := .close 33 0x918081408410409891a490a2905292a1a940a920a285905292a1a98182a021a09580a28591849084408184a082a0a285408184a082a04081a25184a051a850a8a041
private theorem box17503_12_gram1234_checked : box17503_12_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1232_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1234_run (by decide +kernel)

def box17503_12_gram1232 : Tree 11 := .split 12 0x90419184408184a05183a08153a8a08384a1a38187318031 1 10 (112815980040712) box17503_12_gram1233 box17503_12_gram1234
private theorem box17503_12_gram1232_checked : box17503_12_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1231_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1232_run box17503_12_gram1232_left_eq box17503_12_gram1232_right_eq box17503_12_gram1233_checked box17503_12_gram1234_checked

private def box17503_12_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1231_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_12_gram1235_run0 : Option (Grid 11) := box17503_12_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1235_run0_eq : (box17503_12_gram1231_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_12_gram1235_run0 := by decide +kernel

private theorem box17503_12_gram1235_run : box17503_12_gram1231_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_12_gram1235_run0 :=
  box17503_12_gram1235_run0_eq

private def box17503_12_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1235_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1235_left : Option (Grid 11) := box17503_12_gram1235_leftRows.map Grid.ofRows
private theorem box17503_12_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1235_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1235_left := by decide +kernel

private def box17503_12_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1235_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1235_right : Option (Grid 11) := box17503_12_gram1235_rightRows.map Grid.ofRows
private theorem box17503_12_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1235_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1235_right := by decide +kernel

private def box17503_12_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1235_left.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_12_gram1236_run0 : Option (Grid 11) := box17503_12_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1236_run0_eq : (box17503_12_gram1235_left.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_12_gram1236_run0 := by decide +kernel

private theorem box17503_12_gram1236_run : box17503_12_gram1235_left.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_12_gram1236_run0 :=
  box17503_12_gram1236_run0_eq

private def box17503_12_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1236_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1236_left : Option (Grid 11) := box17503_12_gram1236_leftRows.map Grid.ofRows
private theorem box17503_12_gram1236_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1236_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1236_left := by decide +kernel

private def box17503_12_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1236_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1236_right : Option (Grid 11) := box17503_12_gram1236_rightRows.map Grid.ofRows
private theorem box17503_12_gram1236_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1236_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1236_right := by decide +kernel

private def box17503_12_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1236_left.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5918487a1a25184a051a887a3a381a081))).map Grid.toRows)
private def box17503_12_gram1237_run0 : Option (Grid 11) := box17503_12_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1237_run0_eq : (box17503_12_gram1236_left.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5918487a1a25184a051a887a3a381a081)) = box17503_12_gram1237_run0 := by decide +kernel

private def box17503_12_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1237_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5))).map Grid.toRows)
private def box17503_12_gram1237_run8 : Option (Grid 11) := box17503_12_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1237_run8_eq : (box17503_12_gram1237_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5)) = box17503_12_gram1237_run8 := by decide +kernel

private def box17503_12_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1237_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a9819781))).map Grid.toRows)
private def box17503_12_gram1237_run16 : Option (Grid 11) := box17503_12_gram1237_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1237_run16_eq : (box17503_12_gram1237_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a9819781)) = box17503_12_gram1237_run16 := by decide +kernel

private def box17503_12_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1237_run16.bind (run row17503Orientation.signs 1 0xa142))).map Grid.toRows)
private def box17503_12_gram1237_run24 : Option (Grid 11) := box17503_12_gram1237_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1237_run24_eq : (box17503_12_gram1237_run16.bind (run row17503Orientation.signs 1 0xa142)) = box17503_12_gram1237_run24 := by decide +kernel

private theorem box17503_12_gram1237_run : box17503_12_gram1236_left.bind (run row17503Orientation.signs 25 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5918487a1a25184a051a887a3a381a081) = box17503_12_gram1237_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5918487a1a25184a051a887a3a381a081 box17503_12_gram1237_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5 box17503_12_gram1237_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa14221a042989276a28592a172a1a9819781 box17503_12_gram1237_run16_eq (box17503_12_gram1237_run24_eq)))

def box17503_12_gram1237 : Tree 11 := .close 25 0xa14221a042989276a28592a172a1a981978182a042a021a0a28582a0a28582a082a5918487a1a25184a051a887a3a381a081
private theorem box17503_12_gram1237_checked : box17503_12_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1236_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1237_run (by decide +kernel)

private def box17503_12_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1236_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251904175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1238_run0 : Option (Grid 11) := box17503_12_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1238_run0_eq : (box17503_12_gram1236_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251904175a851a8918487a384a1a381a081)) = box17503_12_gram1238_run0 := by decide +kernel

private def box17503_12_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1238_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251))).map Grid.toRows)
private def box17503_12_gram1238_run8 : Option (Grid 11) := box17503_12_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1238_run8_eq : (box17503_12_gram1238_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251)) = box17503_12_gram1238_run8 := by decide +kernel

private def box17503_12_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1238_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a2857285a9819781))).map Grid.toRows)
private def box17503_12_gram1238_run16 : Option (Grid 11) := box17503_12_gram1238_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1238_run16_eq : (box17503_12_gram1238_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a2857285a9819781)) = box17503_12_gram1238_run16 := by decide +kernel

private def box17503_12_gram1238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1238_run16.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_12_gram1238_run24 : Option (Grid 11) := box17503_12_gram1238_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1238_run24_eq : (box17503_12_gram1238_run16.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_12_gram1238_run24 := by decide +kernel

private theorem box17503_12_gram1238_run : box17503_12_gram1236_right.bind (run row17503Orientation.signs 27 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251904175a851a8918487a384a1a381a081) = box17503_12_gram1238_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251904175a851a8918487a384a1a381a081 box17503_12_gram1238_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251 box17503_12_gram1238_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a1a92121a021a99276a2857285a9819781 box17503_12_gram1238_run16_eq (box17503_12_gram1238_run24_eq)))

def box17503_12_gram1238 : Tree 11 := .close 27 0x905295a192a1a92121a021a99276a2857285a981978182a0958050a8a087908487a175a1a251904175a851a8918487a384a1a381a081
private theorem box17503_12_gram1238_checked : box17503_12_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1236_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1238_run (by decide +kernel)

def box17503_12_gram1236 : Tree 11 := .split 2 0x408184a1 8 10 (-87961694398549) box17503_12_gram1237 box17503_12_gram1238
private theorem box17503_12_gram1236_checked : box17503_12_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1235_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1236_run box17503_12_gram1236_left_eq box17503_12_gram1236_right_eq box17503_12_gram1237_checked box17503_12_gram1238_checked

private def box17503_12_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1235_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram1239_run0 : Option (Grid 11) := box17503_12_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1239_run0_eq : (box17503_12_gram1235_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram1239_run0 := by decide +kernel

private theorem box17503_12_gram1239_run : box17503_12_gram1235_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram1239_run0 :=
  box17503_12_gram1239_run0_eq

private def box17503_12_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1239_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1239_left : Option (Grid 11) := box17503_12_gram1239_leftRows.map Grid.ofRows
private theorem box17503_12_gram1239_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1239_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1239_left := by decide +kernel

private def box17503_12_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1239_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1239_right : Option (Grid 11) := box17503_12_gram1239_rightRows.map Grid.ofRows
private theorem box17503_12_gram1239_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1239_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1239_right := by decide +kernel

private def box17503_12_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1239_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram1240_run0 : Option (Grid 11) := box17503_12_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1240_run0_eq : (box17503_12_gram1239_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081)) = box17503_12_gram1240_run0 := by decide +kernel

private def box17503_12_gram1240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1240_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1240_run8 : Option (Grid 11) := box17503_12_gram1240_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1240_run8_eq : (box17503_12_gram1240_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_12_gram1240_run8 := by decide +kernel

private theorem box17503_12_gram1240_run : box17503_12_gram1239_left.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081) = box17503_12_gram1240_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081 box17503_12_gram1240_run0_eq (box17503_12_gram1240_run8_eq)

private def box17503_12_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1240_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1240_left : Option (Grid 11) := box17503_12_gram1240_leftRows.map Grid.ofRows
private theorem box17503_12_gram1240_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1240_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1240_left := by decide +kernel

private def box17503_12_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1240_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1240_right : Option (Grid 11) := box17503_12_gram1240_rightRows.map Grid.ofRows
private theorem box17503_12_gram1240_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1240_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1240_right := by decide +kernel

private def box17503_12_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1240_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0958050a891849084908384a19381a08140818031))).map Grid.toRows)
private def box17503_12_gram1241_run0 : Option (Grid 11) := box17503_12_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1241_run0_eq : (box17503_12_gram1240_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0958050a891849084908384a19381a08140818031)) = box17503_12_gram1241_run0 := by decide +kernel

private def box17503_12_gram1241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1241_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a0958050a8))).map Grid.toRows)
private def box17503_12_gram1241_run8 : Option (Grid 11) := box17503_12_gram1241_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1241_run8_eq : (box17503_12_gram1241_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a0958050a8)) = box17503_12_gram1241_run8 := by decide +kernel

private theorem box17503_12_gram1241_run : box17503_12_gram1240_left.bind (run row17503Orientation.signs 15 0x8094905292a1a98121a0958050a891849084908384a19381a08140818031) = box17503_12_gram1241_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a98121a0958050a891849084908384a19381a08140818031 box17503_12_gram1241_run0_eq (box17503_12_gram1241_run8_eq)

def box17503_12_gram1241 : Tree 11 := .close 15 0x8094905292a1a98121a0958050a891849084908384a19381a08140818031
private theorem box17503_12_gram1241_checked : box17503_12_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1240_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1241_run (by decide +kernel)

private def box17503_12_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1240_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1242_run0 : Option (Grid 11) := box17503_12_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1242_run0_eq : (box17503_12_gram1240_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031)) = box17503_12_gram1242_run0 := by decide +kernel

private def box17503_12_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1242_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a8))).map Grid.toRows)
private def box17503_12_gram1242_run8 : Option (Grid 11) := box17503_12_gram1242_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1242_run8_eq : (box17503_12_gram1242_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a8)) = box17503_12_gram1242_run8 := by decide +kernel

private theorem box17503_12_gram1242_run : box17503_12_gram1240_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031) = box17503_12_gram1242_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031 box17503_12_gram1242_run0_eq (box17503_12_gram1242_run8_eq)

def box17503_12_gram1242 : Tree 11 := .close 16 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031
private theorem box17503_12_gram1242_checked : box17503_12_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1240_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1242_run (by decide +kernel)

def box17503_12_gram1240 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081 1 8 (139477666303064) box17503_12_gram1241 box17503_12_gram1242
private theorem box17503_12_gram1240_checked : box17503_12_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1239_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1240_run box17503_12_gram1240_left_eq box17503_12_gram1240_right_eq box17503_12_gram1241_checked box17503_12_gram1242_checked

private def box17503_12_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1239_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408182a0918454a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_12_gram1243_run0 : Option (Grid 11) := box17503_12_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1243_run0_eq : (box17503_12_gram1239_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408182a0918454a1a25153a851a884a1a081)) = box17503_12_gram1243_run0 := by decide +kernel

private def box17503_12_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1243_run0.bind (run row17503Orientation.signs 5 0xa28584a082a0a2854081))).map Grid.toRows)
private def box17503_12_gram1243_run8 : Option (Grid 11) := box17503_12_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1243_run8_eq : (box17503_12_gram1243_run0.bind (run row17503Orientation.signs 5 0xa28584a082a0a2854081)) = box17503_12_gram1243_run8 := by decide +kernel

private theorem box17503_12_gram1243_run : box17503_12_gram1239_right.bind (run row17503Orientation.signs 13 0xa28584a082a0a285408182a0918454a1a25153a851a884a1a081) = box17503_12_gram1243_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28584a082a0a285408182a0918454a1a25153a851a884a1a081 box17503_12_gram1243_run0_eq (box17503_12_gram1243_run8_eq)

private def box17503_12_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1243_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1243_left : Option (Grid 11) := box17503_12_gram1243_leftRows.map Grid.ofRows
private theorem box17503_12_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1243_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1243_left := by decide +kernel

private def box17503_12_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1243_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1243_right : Option (Grid 11) := box17503_12_gram1243_rightRows.map Grid.ofRows
private theorem box17503_12_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1243_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1243_right := by decide +kernel

private def box17503_12_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1243_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_12_gram1244_run0 : Option (Grid 11) := box17503_12_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1244_run0_eq : (box17503_12_gram1243_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031)) = box17503_12_gram1244_run0 := by decide +kernel

private def box17503_12_gram1244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1244_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8))).map Grid.toRows)
private def box17503_12_gram1244_run8 : Option (Grid 11) := box17503_12_gram1244_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1244_run8_eq : (box17503_12_gram1244_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8)) = box17503_12_gram1244_run8 := by decide +kernel

private theorem box17503_12_gram1244_run : box17503_12_gram1243_left.bind (run row17503Orientation.signs 16 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031) = box17503_12_gram1244_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031 box17503_12_gram1244_run0_eq (box17503_12_gram1244_run8_eq)

def box17503_12_gram1244 : Tree 11 := .close 16 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031
private theorem box17503_12_gram1244_checked : box17503_12_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1243_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1244_run (by decide +kernel)

private def box17503_12_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1243_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0))).map Grid.toRows)
private def box17503_12_gram1245_run0 : Option (Grid 11) := box17503_12_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1245_run0_eq : (box17503_12_gram1243_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0)) = box17503_12_gram1245_run0 := by decide +kernel

private def box17503_12_gram1245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1245_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a285))).map Grid.toRows)
private def box17503_12_gram1245_run8 : Option (Grid 11) := box17503_12_gram1245_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1245_run8_eq : (box17503_12_gram1245_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a285)) = box17503_12_gram1245_run8 := by decide +kernel

private def box17503_12_gram1245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1245_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram1245_run16 : Option (Grid 11) := box17503_12_gram1245_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1245_run16_eq : (box17503_12_gram1245_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram1245_run16 := by decide +kernel

private theorem box17503_12_gram1245_run : box17503_12_gram1243_right.bind (run row17503Orientation.signs 17 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0) = box17503_12_gram1245_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0 box17503_12_gram1245_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a981408121a050a8a285 box17503_12_gram1245_run8_eq (box17503_12_gram1245_run16_eq))

def box17503_12_gram1245 : Tree 11 := .close 17 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0
private theorem box17503_12_gram1245_checked : box17503_12_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1243_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1245_run (by decide +kernel)

def box17503_12_gram1243 : Tree 11 := .split 13 0xa28584a082a0a285408182a0918454a1a25153a851a884a1a081 1 8 (139477666303064) box17503_12_gram1244 box17503_12_gram1245
private theorem box17503_12_gram1243_checked : box17503_12_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1239_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1243_run box17503_12_gram1243_left_eq box17503_12_gram1243_right_eq box17503_12_gram1244_checked box17503_12_gram1245_checked

def box17503_12_gram1239 : Tree 11 := .split 1 0x51a4 8 10 (-87961694398549) box17503_12_gram1240 box17503_12_gram1243
private theorem box17503_12_gram1239_checked : box17503_12_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1235_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1239_run box17503_12_gram1239_left_eq box17503_12_gram1239_right_eq box17503_12_gram1240_checked box17503_12_gram1243_checked

def box17503_12_gram1235 : Tree 11 := .split 3 0xa083a3818031 1 10 (112815980040712) box17503_12_gram1236 box17503_12_gram1239
private theorem box17503_12_gram1235_checked : box17503_12_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1231_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1235_run box17503_12_gram1235_left_eq box17503_12_gram1235_right_eq box17503_12_gram1236_checked box17503_12_gram1239_checked

def box17503_12_gram1231 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1232 box17503_12_gram1235
private theorem box17503_12_gram1231_checked : box17503_12_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1230_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1231_run box17503_12_gram1231_left_eq box17503_12_gram1231_right_eq box17503_12_gram1232_checked box17503_12_gram1235_checked

private theorem box17503_12_gram1246_run : box17503_12_gram1230_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1230_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1230_right

private def box17503_12_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1230_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1246_left : Option (Grid 11) := box17503_12_gram1246_leftRows.map Grid.ofRows
private theorem box17503_12_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1230_right 0 0 1 8 (127412003606019) false = box17503_12_gram1246_left := by decide +kernel

private def box17503_12_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1230_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1246_right : Option (Grid 11) := box17503_12_gram1246_rightRows.map Grid.ofRows
private theorem box17503_12_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1230_right 0 0 1 8 (127412003606019) true = box17503_12_gram1246_right := by decide +kernel

private def box17503_12_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1246_left.bind (run row17503Orientation.signs 7 0x51a8518353a8a381a08187318031))).map Grid.toRows)
private def box17503_12_gram1247_run0 : Option (Grid 11) := box17503_12_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1247_run0_eq : (box17503_12_gram1246_left.bind (run row17503Orientation.signs 7 0x51a8518353a8a381a08187318031)) = box17503_12_gram1247_run0 := by decide +kernel

private theorem box17503_12_gram1247_run : box17503_12_gram1246_left.bind (run row17503Orientation.signs 7 0x51a8518353a8a381a08187318031) = box17503_12_gram1247_run0 :=
  box17503_12_gram1247_run0_eq

private def box17503_12_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1247_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1247_left : Option (Grid 11) := box17503_12_gram1247_leftRows.map Grid.ofRows
private theorem box17503_12_gram1247_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1247_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1247_left := by decide +kernel

private def box17503_12_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1247_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1247_right : Option (Grid 11) := box17503_12_gram1247_rightRows.map Grid.ofRows
private theorem box17503_12_gram1247_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1247_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1247_right := by decide +kernel

private def box17503_12_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1247_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_12_gram1248_run0 : Option (Grid 11) := box17503_12_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1248_run0_eq : (box17503_12_gram1247_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_12_gram1248_run0 := by decide +kernel

private theorem box17503_12_gram1248_run : box17503_12_gram1247_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_12_gram1248_run0 :=
  box17503_12_gram1248_run0_eq

def box17503_12_gram1248 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_12_gram1248_checked : box17503_12_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1247_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1248_run (by decide +kernel)

private def box17503_12_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1247_right.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8918487a384a140a1a381a251a04121a0))).map Grid.toRows)
private def box17503_12_gram1249_run0 : Option (Grid 11) := box17503_12_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1249_run0_eq : (box17503_12_gram1247_right.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8918487a384a140a1a381a251a04121a0)) = box17503_12_gram1249_run0 := by decide +kernel

private def box17503_12_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1249_run0.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8))).map Grid.toRows)
private def box17503_12_gram1249_run8 : Option (Grid 11) := box17503_12_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1249_run8_eq : (box17503_12_gram1249_run0.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8)) = box17503_12_gram1249_run8 := by decide +kernel

private def box17503_12_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1249_run8.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130a310321075a8a087a285918471837083))).map Grid.toRows)
private def box17503_12_gram1249_run16 : Option (Grid 11) := box17503_12_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1249_run16_eq : (box17503_12_gram1249_run8.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130a310321075a8a087a285918471837083)) = box17503_12_gram1249_run16 := by decide +kernel

private def box17503_12_gram1249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1249_run16.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130))).map Grid.toRows)
private def box17503_12_gram1249_run24 : Option (Grid 11) := box17503_12_gram1249_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1249_run24_eq : (box17503_12_gram1249_run16.bind (run row17503Orientation.signs 8 0x9276728575a19781923182a032a021a02130)) = box17503_12_gram1249_run24 := by decide +kernel

private def box17503_12_gram1249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1249_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_12_gram1249_run32 : Option (Grid 11) := box17503_12_gram1249_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1249_run32_eq : (box17503_12_gram1249_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_12_gram1249_run32 := by decide +kernel

private theorem box17503_12_gram1249_run : box17503_12_gram1247_right.bind (run row17503Orientation.signs 33 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8918487a384a140a1a381a251a04121a0) = box17503_12_gram1249_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8918487a384a140a1a381a251a04121a0 box17503_12_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8 box17503_12_gram1249_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276728575a19781923182a032a021a02130a310321075a8a087a285918471837083 box17503_12_gram1249_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276728575a19781923182a032a021a02130 box17503_12_gram1249_run24_eq (box17503_12_gram1249_run32_eq))))

def box17503_12_gram1249 : Tree 11 := .close 33 0x9276728575a19781923182a032a021a02130a310321075a8a087a28591847183708387a1938184a082a021a02130321051a8918487a384a140a1a381a251a04121a0
private theorem box17503_12_gram1249_checked : box17503_12_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1247_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1249_run (by decide +kernel)

def box17503_12_gram1247 : Tree 11 := .split 7 0x51a8518353a8a381a08187318031 1 10 (112815980040712) box17503_12_gram1248 box17503_12_gram1249
private theorem box17503_12_gram1247_checked : box17503_12_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1246_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1247_run box17503_12_gram1247_left_eq box17503_12_gram1247_right_eq box17503_12_gram1248_checked box17503_12_gram1249_checked

private def box17503_12_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1246_right.bind (run row17503Orientation.signs 8 0x5183a081408153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_12_gram1250_run0 : Option (Grid 11) := box17503_12_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1250_run0_eq : (box17503_12_gram1246_right.bind (run row17503Orientation.signs 8 0x5183a081408153a8a08384a1a3818031)) = box17503_12_gram1250_run0 := by decide +kernel

private theorem box17503_12_gram1250_run : box17503_12_gram1246_right.bind (run row17503Orientation.signs 8 0x5183a081408153a8a08384a1a3818031) = box17503_12_gram1250_run0 :=
  box17503_12_gram1250_run0_eq

private def box17503_12_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1250_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1250_left : Option (Grid 11) := box17503_12_gram1250_leftRows.map Grid.ofRows
private theorem box17503_12_gram1250_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1250_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1250_left := by decide +kernel

private def box17503_12_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1250_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1250_right : Option (Grid 11) := box17503_12_gram1250_rightRows.map Grid.ofRows
private theorem box17503_12_gram1250_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1250_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1250_right := by decide +kernel

private def box17503_12_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1250_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a14081a25184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1251_run0 : Option (Grid 11) := box17503_12_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1251_run0_eq : (box17503_12_gram1250_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a14081a25184a051a887a384a1a381a081)) = box17503_12_gram1251_run0 := by decide +kernel

private def box17503_12_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1251_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a1))).map Grid.toRows)
private def box17503_12_gram1251_run8 : Option (Grid 11) := box17503_12_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1251_run8_eq : (box17503_12_gram1251_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a1)) = box17503_12_gram1251_run8 := by decide +kernel

private def box17503_12_gram1251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1251_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a197817481))).map Grid.toRows)
private def box17503_12_gram1251_run16 : Option (Grid 11) := box17503_12_gram1251_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1251_run16_eq : (box17503_12_gram1251_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a197817481)) = box17503_12_gram1251_run16 := by decide +kernel

private def box17503_12_gram1251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1251_run16.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276))).map Grid.toRows)
private def box17503_12_gram1251_run24 : Option (Grid 11) := box17503_12_gram1251_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1251_run24_eq : (box17503_12_gram1251_run16.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a950a89276)) = box17503_12_gram1251_run24 := by decide +kernel

private def box17503_12_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1251_run24.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_12_gram1251_run32 : Option (Grid 11) := box17503_12_gram1251_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1251_run32_eq : (box17503_12_gram1251_run24.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_12_gram1251_run32 := by decide +kernel

private theorem box17503_12_gram1251_run : box17503_12_gram1250_left.bind (run row17503Orientation.signs 33 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a14081a25184a051a887a384a1a381a081) = box17503_12_gram1251_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a14081a25184a051a887a384a1a381a081 box17503_12_gram1251_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a1 box17503_12_gram1251_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a197817481 box17503_12_gram1251_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a251a92121305120321021a950a89276 box17503_12_gram1251_run24_eq (box17503_12_gram1251_run32_eq))))

def box17503_12_gram1251 : Tree 11 := .close 33 0x92a1a251a92121305120321021a950a89276a28572859184a97475a174a19781748184a082a075a8a08791847183708387a14081a25184a051a887a384a1a381a081
private theorem box17503_12_gram1251_checked : box17503_12_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1250_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1251_run (by decide +kernel)

private def box17503_12_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1250_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251425151a884a154a1a041))).map Grid.toRows)
private def box17503_12_gram1252_run0 : Option (Grid 11) := box17503_12_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1252_run0_eq : (box17503_12_gram1250_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251425151a884a154a1a041)) = box17503_12_gram1252_run0 := by decide +kernel

private def box17503_12_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1252_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1252_run8 : Option (Grid 11) := box17503_12_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1252_run8_eq : (box17503_12_gram1252_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_12_gram1252_run8 := by decide +kernel

private theorem box17503_12_gram1252_run : box17503_12_gram1250_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a28582a0a251425151a884a154a1a041) = box17503_12_gram1252_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a251425151a884a154a1a041 box17503_12_gram1252_run0_eq (box17503_12_gram1252_run8_eq)

private def box17503_12_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1252_run8 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1252_left : Option (Grid 11) := box17503_12_gram1252_leftRows.map Grid.ofRows
private theorem box17503_12_gram1252_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1252_run8 0 0 8 10 (-63107408756384) false = box17503_12_gram1252_left := by decide +kernel

private def box17503_12_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1252_run8 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1252_right : Option (Grid 11) := box17503_12_gram1252_rightRows.map Grid.ofRows
private theorem box17503_12_gram1252_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1252_run8 0 0 8 10 (-63107408756384) true = box17503_12_gram1252_right := by decide +kernel

private def box17503_12_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1252_left.bind (run row17503Orientation.signs 8 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1408184a082a0a28587a3a381408182a0))).map Grid.toRows)
private def box17503_12_gram1253_run0 : Option (Grid 11) := box17503_12_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1253_run0_eq : (box17503_12_gram1252_left.bind (run row17503Orientation.signs 8 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1408184a082a0a28587a3a381408182a0)) = box17503_12_gram1253_run0 := by decide +kernel

private def box17503_12_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1253_run0.bind (run row17503Orientation.signs 8 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1))).map Grid.toRows)
private def box17503_12_gram1253_run8 : Option (Grid 11) := box17503_12_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1253_run8_eq : (box17503_12_gram1253_run0.bind (run row17503Orientation.signs 8 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1)) = box17503_12_gram1253_run8 := by decide +kernel

private def box17503_12_gram1253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1253_run8.bind (run row17503Orientation.signs 8 0xa24121a9429821a772969276a285918492a172a1a9819781))).map Grid.toRows)
private def box17503_12_gram1253_run16 : Option (Grid 11) := box17503_12_gram1253_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1253_run16_eq : (box17503_12_gram1253_run8.bind (run row17503Orientation.signs 8 0xa24121a9429821a772969276a285918492a172a1a9819781)) = box17503_12_gram1253_run16 := by decide +kernel

private def box17503_12_gram1253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1253_run16.bind (run row17503Orientation.signs 4 0xa24121a9429821a7))).map Grid.toRows)
private def box17503_12_gram1253_run24 : Option (Grid 11) := box17503_12_gram1253_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1253_run24_eq : (box17503_12_gram1253_run16.bind (run row17503Orientation.signs 4 0xa24121a9429821a7)) = box17503_12_gram1253_run24 := by decide +kernel

private theorem box17503_12_gram1253_run : box17503_12_gram1252_left.bind (run row17503Orientation.signs 28 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1408184a082a0a28587a3a381408182a0) = box17503_12_gram1253_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1408184a082a0a28587a3a381408182a0 box17503_12_gram1253_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1 box17503_12_gram1253_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa24121a9429821a772969276a285918492a172a1a9819781 box17503_12_gram1253_run16_eq (box17503_12_gram1253_run24_eq)))

def box17503_12_gram1253 : Tree 11 := .close 28 0xa24121a9429821a772969276a285918492a172a1a981978184a082a021a0a087a2859184708387a1408184a082a0a28587a3a381408182a0
private theorem box17503_12_gram1253_checked : box17503_12_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1252_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1253_run (by decide +kernel)

private def box17503_12_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1252_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0))).map Grid.toRows)
private def box17503_12_gram1254_run0 : Option (Grid 11) := box17503_12_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1254_run0_eq : (box17503_12_gram1252_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0)) = box17503_12_gram1254_run0 := by decide +kernel

private def box17503_12_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1254_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a0))).map Grid.toRows)
private def box17503_12_gram1254_run8 : Option (Grid 11) := box17503_12_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1254_run8_eq : (box17503_12_gram1254_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a0)) = box17503_12_gram1254_run8 := by decide +kernel

private def box17503_12_gram1254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1254_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981))).map Grid.toRows)
private def box17503_12_gram1254_run16 : Option (Grid 11) := box17503_12_gram1254_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1254_run16_eq : (box17503_12_gram1254_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a981)) = box17503_12_gram1254_run16 := by decide +kernel

private theorem box17503_12_gram1254_run : box17503_12_gram1252_right.bind (run row17503Orientation.signs 24 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0) = box17503_12_gram1254_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0 box17503_12_gram1254_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a0 box17503_12_gram1254_run8_eq (box17503_12_gram1254_run16_eq))

def box17503_12_gram1254 : Tree 11 := .close 24 0x21a7219772969276976292a172a1a981978121a0a087a2859184718387a184a082a0a28587a384a1a381a081408182a0
private theorem box17503_12_gram1254_checked : box17503_12_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1252_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1254_run (by decide +kernel)

def box17503_12_gram1252 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a28582a0a251425151a884a154a1a041 8 10 (-63107408756384) box17503_12_gram1253 box17503_12_gram1254
private theorem box17503_12_gram1252_checked : box17503_12_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1250_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1252_run box17503_12_gram1252_left_eq box17503_12_gram1252_right_eq box17503_12_gram1253_checked box17503_12_gram1254_checked

def box17503_12_gram1250 : Tree 11 := .split 8 0x5183a081408153a8a08384a1a3818031 1 10 (112815980040712) box17503_12_gram1251 box17503_12_gram1252
private theorem box17503_12_gram1250_checked : box17503_12_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1246_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1250_run box17503_12_gram1250_left_eq box17503_12_gram1250_right_eq box17503_12_gram1251_checked box17503_12_gram1252_checked

def box17503_12_gram1246 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1247 box17503_12_gram1250
private theorem box17503_12_gram1246_checked : box17503_12_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1230_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1246_run box17503_12_gram1246_left_eq box17503_12_gram1246_right_eq box17503_12_gram1247_checked box17503_12_gram1250_checked

def box17503_12_gram1230 : Tree 11 := .split 1 0xa371 8 10 (-75534551577466) box17503_12_gram1231 box17503_12_gram1246
theorem box17503_12_gram1230_checked : box17503_12_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1229_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1230_run box17503_12_gram1230_left_eq box17503_12_gram1230_right_eq box17503_12_gram1231_checked box17503_12_gram1246_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
