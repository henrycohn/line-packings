module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1023_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_9_gram1024_run0 : Option (Grid 11) := box17503_9_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1024_run0_eq : (box17503_9_gram1023_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_9_gram1024_run0 := by decide +kernel

private theorem box17503_9_gram1024_run : box17503_9_gram1023_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_9_gram1024_run0 :=
  box17503_9_gram1024_run0_eq

private def box17503_9_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1024_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram1024_left : Option (Grid 11) := box17503_9_gram1024_leftRows.map Grid.ofRows
private theorem box17503_9_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1024_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram1024_left := by decide +kernel

private def box17503_9_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1024_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram1024_right : Option (Grid 11) := box17503_9_gram1024_rightRows.map Grid.ofRows
private theorem box17503_9_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1024_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram1024_right := by decide +kernel

private theorem box17503_9_gram1025_run : box17503_9_gram1024_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1024_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1024_left

private def box17503_9_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1024_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1025_left : Option (Grid 11) := box17503_9_gram1025_leftRows.map Grid.ofRows
private theorem box17503_9_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1024_left 0 0 1 8 (125347651575098) false = box17503_9_gram1025_left := by decide +kernel

private def box17503_9_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1024_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1025_right : Option (Grid 11) := box17503_9_gram1025_rightRows.map Grid.ofRows
private theorem box17503_9_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1024_left 0 0 1 8 (125347651575098) true = box17503_9_gram1025_right := by decide +kernel

private def box17503_9_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1025_left.bind (run row17503Orientation.signs 8 0x9041918484a051a85183a08153a8a08384a1a381408187318031))).map Grid.toRows)
private def box17503_9_gram1026_run0 : Option (Grid 11) := box17503_9_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1026_run0_eq : (box17503_9_gram1025_left.bind (run row17503Orientation.signs 8 0x9041918484a051a85183a08153a8a08384a1a381408187318031)) = box17503_9_gram1026_run0 := by decide +kernel

private def box17503_9_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1026_run0.bind (run row17503Orientation.signs 5 0x9041918484a051a85183))).map Grid.toRows)
private def box17503_9_gram1026_run8 : Option (Grid 11) := box17503_9_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1026_run8_eq : (box17503_9_gram1026_run0.bind (run row17503Orientation.signs 5 0x9041918484a051a85183)) = box17503_9_gram1026_run8 := by decide +kernel

private theorem box17503_9_gram1026_run : box17503_9_gram1025_left.bind (run row17503Orientation.signs 13 0x9041918484a051a85183a08153a8a08384a1a381408187318031) = box17503_9_gram1026_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9041918484a051a85183a08153a8a08384a1a381408187318031 box17503_9_gram1026_run0_eq (box17503_9_gram1026_run8_eq)

private def box17503_9_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1026_run8 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1026_left : Option (Grid 11) := box17503_9_gram1026_leftRows.map Grid.ofRows
private theorem box17503_9_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1026_run8 0 0 1 10 (110497207829156) false = box17503_9_gram1026_left := by decide +kernel

private def box17503_9_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1026_run8 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1026_right : Option (Grid 11) := box17503_9_gram1026_rightRows.map Grid.ofRows
private theorem box17503_9_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1026_run8 0 0 1 10 (110497207829156) true = box17503_9_gram1026_right := by decide +kernel

private def box17503_9_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1026_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0a28587a384a182a1a381a0814081a251))).map Grid.toRows)
private def box17503_9_gram1027_run0 : Option (Grid 11) := box17503_9_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1027_run0_eq : (box17503_9_gram1026_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0a28587a384a182a1a381a0814081a251)) = box17503_9_gram1027_run0 := by decide +kernel

private def box17503_9_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1027_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0))).map Grid.toRows)
private def box17503_9_gram1027_run8 : Option (Grid 11) := box17503_9_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1027_run8_eq : (box17503_9_gram1027_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0)) = box17503_9_gram1027_run8 := by decide +kernel

private def box17503_9_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1027_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a871873184a021a0958050a8a087a285))).map Grid.toRows)
private def box17503_9_gram1027_run16 : Option (Grid 11) := box17503_9_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1027_run16_eq : (box17503_9_gram1027_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a871873184a021a0958050a8a087a285)) = box17503_9_gram1027_run16 := by decide +kernel

private def box17503_9_gram1027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1027_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081))).map Grid.toRows)
private def box17503_9_gram1027_run24 : Option (Grid 11) := box17503_9_gram1027_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1027_run24_eq : (box17503_9_gram1027_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081)) = box17503_9_gram1027_run24 := by decide +kernel

private theorem box17503_9_gram1027_run : box17503_9_gram1026_left.bind (run row17503Orientation.signs 29 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0a28587a384a182a1a381a0814081a251) = box17503_9_gram1027_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0a28587a384a182a1a381a0814081a251 box17503_9_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0 box17503_9_gram1027_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a9814081a871873184a021a0958050a8a087a285 box17503_9_gram1027_run16_eq (box17503_9_gram1027_run24_eq)))

def box17503_9_gram1027 : Tree 11 := .close 29 0x8094905292a1a9814081a871873184a021a0958050a8a087a2859184908471837083817387a184a082a0a28587a384a182a1a381a0814081a251
private theorem box17503_9_gram1027_checked : box17503_9_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1026_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1027_run (by decide +kernel)

private def box17503_9_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1026_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25175a851a887a384a1a381))).map Grid.toRows)
private def box17503_9_gram1028_run0 : Option (Grid 11) := box17503_9_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1028_run0_eq : (box17503_9_gram1026_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25175a851a887a384a1a381)) = box17503_9_gram1028_run0 := by decide +kernel

private def box17503_9_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1028_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a1))).map Grid.toRows)
private def box17503_9_gram1028_run8 : Option (Grid 11) := box17503_9_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1028_run8_eq : (box17503_9_gram1028_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a1)) = box17503_9_gram1028_run8 := by decide +kernel

private def box17503_9_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1028_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731))).map Grid.toRows)
private def box17503_9_gram1028_run16 : Option (Grid 11) := box17503_9_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1028_run16_eq : (box17503_9_gram1028_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731)) = box17503_9_gram1028_run16 := by decide +kernel

private def box17503_9_gram1028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1028_run16.bind (run row17503Orientation.signs 3 0xa21021a9a087))).map Grid.toRows)
private def box17503_9_gram1028_run24 : Option (Grid 11) := box17503_9_gram1028_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1028_run24_eq : (box17503_9_gram1028_run16.bind (run row17503Orientation.signs 3 0xa21021a9a087)) = box17503_9_gram1028_run24 := by decide +kernel

private theorem box17503_9_gram1028_run : box17503_9_gram1026_right.bind (run row17503Orientation.signs 27 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25175a851a887a384a1a381) = box17503_9_gram1028_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25175a851a887a384a1a381 box17503_9_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a1 box17503_9_gram1028_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9a0879276a2857285918475a1a98197818731 box17503_9_gram1028_run16_eq (box17503_9_gram1028_run24_eq)))

def box17503_9_gram1028 : Tree 11 := .close 27 0xa21021a9a0879276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25175a851a887a384a1a381
private theorem box17503_9_gram1028_checked : box17503_9_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1026_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1028_run (by decide +kernel)

def box17503_9_gram1026 : Tree 11 := .split 13 0x9041918484a051a85183a08153a8a08384a1a381408187318031 1 10 (110497207829156) box17503_9_gram1027 box17503_9_gram1028
private theorem box17503_9_gram1026_checked : box17503_9_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1025_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1026_run box17503_9_gram1026_left_eq box17503_9_gram1026_right_eq box17503_9_gram1027_checked box17503_9_gram1028_checked

private def box17503_9_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1025_right.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_9_gram1029_run0 : Option (Grid 11) := box17503_9_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1029_run0_eq : (box17503_9_gram1025_right.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031)) = box17503_9_gram1029_run0 := by decide +kernel

private theorem box17503_9_gram1029_run : box17503_9_gram1025_right.bind (run row17503Orientation.signs 6 0xa0814081a08384a1a3818031) = box17503_9_gram1029_run0 :=
  box17503_9_gram1029_run0_eq

private def box17503_9_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1029_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1029_left : Option (Grid 11) := box17503_9_gram1029_leftRows.map Grid.ofRows
private theorem box17503_9_gram1029_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1029_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1029_left := by decide +kernel

private def box17503_9_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1029_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1029_right : Option (Grid 11) := box17503_9_gram1029_rightRows.map Grid.ofRows
private theorem box17503_9_gram1029_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1029_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1029_right := by decide +kernel

private def box17503_9_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1029_left.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1030_run0 : Option (Grid 11) := box17503_9_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1030_run0_eq : (box17503_9_gram1029_left.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081)) = box17503_9_gram1030_run0 := by decide +kernel

private def box17503_9_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1030_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081))).map Grid.toRows)
private def box17503_9_gram1030_run8 : Option (Grid 11) := box17503_9_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1030_run8_eq : (box17503_9_gram1030_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081)) = box17503_9_gram1030_run8 := by decide +kernel

private def box17503_9_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1030_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a0))).map Grid.toRows)
private def box17503_9_gram1030_run16 : Option (Grid 11) := box17503_9_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1030_run16_eq : (box17503_9_gram1030_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a0)) = box17503_9_gram1030_run16 := by decide +kernel

private def box17503_9_gram1030_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1030_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a2857285))).map Grid.toRows)
private def box17503_9_gram1030_run24 : Option (Grid 11) := box17503_9_gram1030_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1030_run24_eq : (box17503_9_gram1030_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a1a9212130321021a99276a2857285)) = box17503_9_gram1030_run24 := by decide +kernel

private def box17503_9_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1030_run24.bind (run row17503Orientation.signs 3 0x927697a49762))).map Grid.toRows)
private def box17503_9_gram1030_run32 : Option (Grid 11) := box17503_9_gram1030_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1030_run32_eq : (box17503_9_gram1030_run24.bind (run row17503Orientation.signs 3 0x927697a49762)) = box17503_9_gram1030_run32 := by decide +kernel

private theorem box17503_9_gram1030_run : box17503_9_gram1029_left.bind (run row17503Orientation.signs 35 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081) = box17503_9_gram1030_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081 box17503_9_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081 box17503_9_gram1030_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a0 box17503_9_gram1030_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a4976292a1a9212130321021a99276a2857285 box17503_9_gram1030_run24_eq (box17503_9_gram1030_run32_eq))))

def box17503_9_gram1030 : Tree 11 := .close 35 0x927697a4976292a1a9212130321021a99276a28572859184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081
private theorem box17503_9_gram1030_checked : box17503_9_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1029_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1030_run (by decide +kernel)

private def box17503_9_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1029_right.bind (run row17503Orientation.signs 3 0x408151a484a1))).map Grid.toRows)
private def box17503_9_gram1031_run0 : Option (Grid 11) := box17503_9_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1031_run0_eq : (box17503_9_gram1029_right.bind (run row17503Orientation.signs 3 0x408151a484a1)) = box17503_9_gram1031_run0 := by decide +kernel

private theorem box17503_9_gram1031_run : box17503_9_gram1029_right.bind (run row17503Orientation.signs 3 0x408151a484a1) = box17503_9_gram1031_run0 :=
  box17503_9_gram1031_run0_eq

private def box17503_9_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1031_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1031_left : Option (Grid 11) := box17503_9_gram1031_leftRows.map Grid.ofRows
private theorem box17503_9_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1031_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1031_left := by decide +kernel

private def box17503_9_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1031_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1031_right : Option (Grid 11) := box17503_9_gram1031_rightRows.map Grid.ofRows
private theorem box17503_9_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1031_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1031_right := by decide +kernel

private def box17503_9_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1031_left.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a850a882a5918487a3a381a081408184a0))).map Grid.toRows)
private def box17503_9_gram1032_run0 : Option (Grid 11) := box17503_9_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1032_run0_eq : (box17503_9_gram1031_left.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a850a882a5918487a3a381a081408184a0)) = box17503_9_gram1032_run0 := by decide +kernel

private def box17503_9_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1032_run0.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a8))).map Grid.toRows)
private def box17503_9_gram1032_run8 : Option (Grid 11) := box17503_9_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1032_run8_eq : (box17503_9_gram1032_run0.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a8)) = box17503_9_gram1032_run8 := by decide +kernel

private def box17503_9_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1032_run8.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a285))).map Grid.toRows)
private def box17503_9_gram1032_run16 : Option (Grid 11) := box17503_9_gram1032_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1032_run16_eq : (box17503_9_gram1032_run8.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a285)) = box17503_9_gram1032_run16 := by decide +kernel

private def box17503_9_gram1032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1032_run16.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a9819781))).map Grid.toRows)
private def box17503_9_gram1032_run24 : Option (Grid 11) := box17503_9_gram1032_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1032_run24_eq : (box17503_9_gram1032_run16.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a9819781)) = box17503_9_gram1032_run24 := by decide +kernel

private def box17503_9_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1032_run24.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0))).map Grid.toRows)
private def box17503_9_gram1032_run32 : Option (Grid 11) := box17503_9_gram1032_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1032_run32_eq : (box17503_9_gram1032_run24.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0)) = box17503_9_gram1032_run32 := by decide +kernel

private def box17503_9_gram1032_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1032_run32.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a285))).map Grid.toRows)
private def box17503_9_gram1032_run40 : Option (Grid 11) := box17503_9_gram1032_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1032_run40_eq : (box17503_9_gram1032_run32.bind (run row17503Orientation.signs 8 0x934292a142a193814381a941a24121a09180321042989276a285)) = box17503_9_gram1032_run40 := by decide +kernel

private def box17503_9_gram1032_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1032_run40.bind (run row17503Orientation.signs 5 0x934292a142a193814381))).map Grid.toRows)
private def box17503_9_gram1032_run48 : Option (Grid 11) := box17503_9_gram1032_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1032_run48_eq : (box17503_9_gram1032_run40.bind (run row17503Orientation.signs 5 0x934292a142a193814381)) = box17503_9_gram1032_run48 := by decide +kernel

private theorem box17503_9_gram1032_run : box17503_9_gram1031_left.bind (run row17503Orientation.signs 53 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a850a882a5918487a3a381a081408184a0) = box17503_9_gram1032_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a850a882a5918487a3a381a081408184a0 box17503_9_gram1032_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a8 box17503_9_gram1032_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a285 box17503_9_gram1032_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a9819781 box17503_9_gram1032_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0 box17503_9_gram1032_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x934292a142a193814381a941a24121a09180321042989276a285 box17503_9_gram1032_run40_eq (box17503_9_gram1032_run48_eq))))))

def box17503_9_gram1032 : Tree 11 := .close 53 0x934292a142a193814381a941a24121a09180321042989276a28521a4829491a2905292a172a142a121a0429872969276a28592a172a1a981978182a042a021a0a2859184908482a0a28584a082a087a14081a251904184a051a850a882a5918487a3a381a081408184a0
private theorem box17503_9_gram1032_checked : box17503_9_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1031_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1032_run (by decide +kernel)

private def box17503_9_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1031_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251904184a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1033_run0 : Option (Grid 11) := box17503_9_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1033_run0_eq : (box17503_9_gram1031_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251904184a075a851a887a384a1a381a081)) = box17503_9_gram1033_run0 := by decide +kernel

private def box17503_9_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1033_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251))).map Grid.toRows)
private def box17503_9_gram1033_run8 : Option (Grid 11) := box17503_9_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1033_run8_eq : (box17503_9_gram1033_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251)) = box17503_9_gram1033_run8 := by decide +kernel

private def box17503_9_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1033_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a021a99276a2857285a981))).map Grid.toRows)
private def box17503_9_gram1033_run16 : Option (Grid 11) := box17503_9_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1033_run16_eq : (box17503_9_gram1033_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a021a99276a2857285a981)) = box17503_9_gram1033_run16 := by decide +kernel

private def box17503_9_gram1033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1033_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_9_gram1033_run24 : Option (Grid 11) := box17503_9_gram1033_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1033_run24_eq : (box17503_9_gram1033_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_9_gram1033_run24 := by decide +kernel

private theorem box17503_9_gram1033_run : box17503_9_gram1031_right.bind (run row17503Orientation.signs 26 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251904184a075a851a887a384a1a381a081) = box17503_9_gram1033_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251904184a075a851a887a384a1a381a081 box17503_9_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251 box17503_9_gram1033_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a121a021a99276a2857285a981 box17503_9_gram1033_run16_eq (box17503_9_gram1033_run24_eq)))

def box17503_9_gram1033 : Tree 11 := .close 26 0x809490a2905292a121a021a99276a2857285a981978182a050a8a087918487a175a1a251904184a075a851a887a384a1a381a081
private theorem box17503_9_gram1033_checked : box17503_9_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1031_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1033_run (by decide +kernel)

def box17503_9_gram1031 : Tree 11 := .split 3 0x408151a484a1 8 10 (-85348871611687) box17503_9_gram1032 box17503_9_gram1033
private theorem box17503_9_gram1031_checked : box17503_9_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1029_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1031_run box17503_9_gram1031_left_eq box17503_9_gram1031_right_eq box17503_9_gram1032_checked box17503_9_gram1033_checked

def box17503_9_gram1029 : Tree 11 := .split 6 0xa0814081a08384a1a3818031 1 10 (110497207829156) box17503_9_gram1030 box17503_9_gram1031
private theorem box17503_9_gram1029_checked : box17503_9_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1025_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1029_run box17503_9_gram1029_left_eq box17503_9_gram1029_right_eq box17503_9_gram1030_checked box17503_9_gram1031_checked

def box17503_9_gram1025 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1026 box17503_9_gram1029
private theorem box17503_9_gram1025_checked : box17503_9_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1024_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1025_run box17503_9_gram1025_left_eq box17503_9_gram1025_right_eq box17503_9_gram1026_checked box17503_9_gram1029_checked

private def box17503_9_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1024_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_9_gram1034_run0 : Option (Grid 11) := box17503_9_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1034_run0_eq : (box17503_9_gram1024_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_9_gram1034_run0 := by decide +kernel

private theorem box17503_9_gram1034_run : box17503_9_gram1024_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_9_gram1034_run0 :=
  box17503_9_gram1034_run0_eq

private def box17503_9_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1034_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1034_left : Option (Grid 11) := box17503_9_gram1034_leftRows.map Grid.ofRows
private theorem box17503_9_gram1034_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1034_run0 0 0 1 8 (125347651575098) false = box17503_9_gram1034_left := by decide +kernel

private def box17503_9_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1034_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1034_right : Option (Grid 11) := box17503_9_gram1034_rightRows.map Grid.ofRows
private theorem box17503_9_gram1034_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1034_run0 0 0 1 8 (125347651575098) true = box17503_9_gram1034_right := by decide +kernel

private def box17503_9_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1034_left.bind (run row17503Orientation.signs 8 0x84a0408184a0408151a8518384a1a08187318031))).map Grid.toRows)
private def box17503_9_gram1035_run0 : Option (Grid 11) := box17503_9_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1035_run0_eq : (box17503_9_gram1034_left.bind (run row17503Orientation.signs 8 0x84a0408184a0408151a8518384a1a08187318031)) = box17503_9_gram1035_run0 := by decide +kernel

private def box17503_9_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1035_run0.bind (run row17503Orientation.signs 2 0x84a04081))).map Grid.toRows)
private def box17503_9_gram1035_run8 : Option (Grid 11) := box17503_9_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1035_run8_eq : (box17503_9_gram1035_run0.bind (run row17503Orientation.signs 2 0x84a04081)) = box17503_9_gram1035_run8 := by decide +kernel

private theorem box17503_9_gram1035_run : box17503_9_gram1034_left.bind (run row17503Orientation.signs 10 0x84a0408184a0408151a8518384a1a08187318031) = box17503_9_gram1035_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a0408184a0408151a8518384a1a08187318031 box17503_9_gram1035_run0_eq (box17503_9_gram1035_run8_eq)

private def box17503_9_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1035_run8 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1035_left : Option (Grid 11) := box17503_9_gram1035_leftRows.map Grid.ofRows
private theorem box17503_9_gram1035_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1035_run8 0 0 1 10 (110497207829156) false = box17503_9_gram1035_left := by decide +kernel

private def box17503_9_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1035_run8 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1035_right : Option (Grid 11) := box17503_9_gram1035_rightRows.map Grid.ofRows
private theorem box17503_9_gram1035_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1035_run8 0 0 1 10 (110497207829156) true = box17503_9_gram1035_right := by decide +kernel

private def box17503_9_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1035_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_9_gram1036_run0 : Option (Grid 11) := box17503_9_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1036_run0_eq : (box17503_9_gram1035_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_9_gram1036_run0 := by decide +kernel

private theorem box17503_9_gram1036_run : box17503_9_gram1035_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_9_gram1036_run0 :=
  box17503_9_gram1036_run0_eq

def box17503_9_gram1036 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_9_gram1036_checked : box17503_9_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1035_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1036_run (by decide +kernel)

private def box17503_9_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1035_right.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a285918487a384a182a140a1a381a251a04121a0))).map Grid.toRows)
private def box17503_9_gram1037_run0 : Option (Grid 11) := box17503_9_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1037_run0_eq : (box17503_9_gram1035_right.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a285918487a384a182a140a1a381a251a04121a0)) = box17503_9_gram1037_run0 := by decide +kernel

private def box17503_9_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1037_run0.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a2859184))).map Grid.toRows)
private def box17503_9_gram1037_run8 : Option (Grid 11) := box17503_9_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1037_run8_eq : (box17503_9_gram1037_run0.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a2859184)) = box17503_9_gram1037_run8 := by decide +kernel

private def box17503_9_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1037_run8.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a28572859184978387a175a1a98193818731))).map Grid.toRows)
private def box17503_9_gram1037_run16 : Option (Grid 11) := box17503_9_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1037_run16_eq : (box17503_9_gram1037_run8.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a28572859184978387a175a1a98193818731)) = box17503_9_gram1037_run16 := by decide +kernel

private def box17503_9_gram1037_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1037_run16.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a285))).map Grid.toRows)
private def box17503_9_gram1037_run24 : Option (Grid 11) := box17503_9_gram1037_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1037_run24_eq : (box17503_9_gram1037_run16.bind (run row17503Orientation.signs 8 0x932132a021a021a9a387a0879276a285)) = box17503_9_gram1037_run24 := by decide +kernel

private theorem box17503_9_gram1037_run : box17503_9_gram1035_right.bind (run row17503Orientation.signs 32 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a285918487a384a182a140a1a381a251a04121a0) = box17503_9_gram1037_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a285918487a384a182a140a1a381a251a04121a0 box17503_9_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a2859184 box17503_9_gram1037_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x932132a021a021a9a387a0879276a28572859184978387a175a1a98193818731 box17503_9_gram1037_run16_eq (box17503_9_gram1037_run24_eq)))

def box17503_9_gram1037 : Tree 11 := .close 32 0x932132a021a021a9a387a0879276a28572859184978387a175a1a9819381873184a082a021a075a871a851a8a285918487a384a182a140a1a381a251a04121a0
private theorem box17503_9_gram1037_checked : box17503_9_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1035_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1037_run (by decide +kernel)

def box17503_9_gram1035 : Tree 11 := .split 10 0x84a0408184a0408151a8518384a1a08187318031 1 10 (110497207829156) box17503_9_gram1036 box17503_9_gram1037
private theorem box17503_9_gram1035_checked : box17503_9_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1034_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1035_run box17503_9_gram1035_left_eq box17503_9_gram1035_right_eq box17503_9_gram1036_checked box17503_9_gram1037_checked

private def box17503_9_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1034_right.bind (run row17503Orientation.signs 6 0x51a8518353a8a381a0818031))).map Grid.toRows)
private def box17503_9_gram1038_run0 : Option (Grid 11) := box17503_9_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1038_run0_eq : (box17503_9_gram1034_right.bind (run row17503Orientation.signs 6 0x51a8518353a8a381a0818031)) = box17503_9_gram1038_run0 := by decide +kernel

private theorem box17503_9_gram1038_run : box17503_9_gram1034_right.bind (run row17503Orientation.signs 6 0x51a8518353a8a381a0818031) = box17503_9_gram1038_run0 :=
  box17503_9_gram1038_run0_eq

private def box17503_9_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1038_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1038_left : Option (Grid 11) := box17503_9_gram1038_leftRows.map Grid.ofRows
private theorem box17503_9_gram1038_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1038_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1038_left := by decide +kernel

private def box17503_9_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1038_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1038_right : Option (Grid 11) := box17503_9_gram1038_rightRows.map Grid.ofRows
private theorem box17503_9_gram1038_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1038_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1038_right := by decide +kernel

private def box17503_9_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1038_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a0a0879184718387a14081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1039_run0 : Option (Grid 11) := box17503_9_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1039_run0_eq : (box17503_9_gram1038_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a0a0879184718387a14081a25151a887a384a1a381a081)) = box17503_9_gram1039_run0 := by decide +kernel

private def box17503_9_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1039_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a0a08791847183))).map Grid.toRows)
private def box17503_9_gram1039_run8 : Option (Grid 11) := box17503_9_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1039_run8_eq : (box17503_9_gram1039_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a021a0a08791847183)) = box17503_9_gram1039_run8 := by decide +kernel

private def box17503_9_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1039_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1))).map Grid.toRows)
private def box17503_9_gram1039_run16 : Option (Grid 11) := box17503_9_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1039_run16_eq : (box17503_9_gram1039_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1)) = box17503_9_gram1039_run16 := by decide +kernel

private theorem box17503_9_gram1039_run : box17503_9_gram1038_left.bind (run row17503Orientation.signs 24 0x21a99276a28572859184a97475a174a19781748184a082a021a0a0879184718387a14081a25151a887a384a1a381a081) = box17503_9_gram1039_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a99276a28572859184a97475a174a19781748184a082a021a0a0879184718387a14081a25151a887a384a1a381a081 box17503_9_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a99276a28572859184a97475a174a19781748184a082a021a0a08791847183 box17503_9_gram1039_run8_eq (box17503_9_gram1039_run16_eq))

def box17503_9_gram1039 : Tree 11 := .close 24 0x21a99276a28572859184a97475a174a19781748184a082a021a0a0879184718387a14081a25151a887a384a1a381a081
private theorem box17503_9_gram1039_checked : box17503_9_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1038_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1039_run (by decide +kernel)

private def box17503_9_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1038_right.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a051a887a384a140a1a381a371a251a041))).map Grid.toRows)
private def box17503_9_gram1040_run0 : Option (Grid 11) := box17503_9_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1040_run0_eq : (box17503_9_gram1038_right.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a051a887a384a140a1a381a371a251a041)) = box17503_9_gram1040_run0 := by decide +kernel

private def box17503_9_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1040_run0.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a0))).map Grid.toRows)
private def box17503_9_gram1040_run8 : Option (Grid 11) := box17503_9_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1040_run8_eq : (box17503_9_gram1040_run0.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a0)) = box17503_9_gram1040_run8 := by decide +kernel

private def box17503_9_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1040_run8.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087))).map Grid.toRows)
private def box17503_9_gram1040_run16 : Option (Grid 11) := box17503_9_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1040_run16_eq : (box17503_9_gram1040_run8.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087)) = box17503_9_gram1040_run16 := by decide +kernel

private def box17503_9_gram1040_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1040_run16.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a1))).map Grid.toRows)
private def box17503_9_gram1040_run24 : Option (Grid 11) := box17503_9_gram1040_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1040_run24_eq : (box17503_9_gram1040_run16.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a1)) = box17503_9_gram1040_run24 := by decide +kernel

private def box17503_9_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1040_run24.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a9))).map Grid.toRows)
private def box17503_9_gram1040_run32 : Option (Grid 11) := box17503_9_gram1040_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1040_run32_eq : (box17503_9_gram1040_run24.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a9)) = box17503_9_gram1040_run32 := by decide +kernel

private def box17503_9_gram1040_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1040_run32.bind (run row17503Orientation.signs 2 0x953295a1))).map Grid.toRows)
private def box17503_9_gram1040_run40 : Option (Grid 11) := box17503_9_gram1040_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1040_run40_eq : (box17503_9_gram1040_run32.bind (run row17503Orientation.signs 2 0x953295a1)) = box17503_9_gram1040_run40 := by decide +kernel

private theorem box17503_9_gram1040_run : box17503_9_gram1038_right.bind (run row17503Orientation.signs 42 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a051a887a384a140a1a381a371a251a041) = box17503_9_gram1040_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a051a887a384a140a1a381a371a251a041 box17503_9_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a0 box17503_9_gram1040_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087 box17503_9_gram1040_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a1 box17503_9_gram1040_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x953295a192a132919381a92195212130321021a9 box17503_9_gram1040_run32_eq (box17503_9_gram1040_run40_eq)))))

def box17503_9_gram1040 : Tree 11 := .close 42 0x953295a192a132919381a92195212130321021a953a851879276a28572859184a97475a174a197817481a37184a082a075a8a087a28591847183708387a1408184a082a051a887a384a140a1a381a371a251a041
private theorem box17503_9_gram1040_checked : box17503_9_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1038_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1040_run (by decide +kernel)

def box17503_9_gram1038 : Tree 11 := .split 6 0x51a8518353a8a381a0818031 1 10 (110497207829156) box17503_9_gram1039 box17503_9_gram1040
private theorem box17503_9_gram1038_checked : box17503_9_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1034_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1038_run box17503_9_gram1038_left_eq box17503_9_gram1038_right_eq box17503_9_gram1039_checked box17503_9_gram1040_checked

def box17503_9_gram1034 : Tree 11 := .split 3 0x53a8a083a381 1 8 (125347651575098) box17503_9_gram1035 box17503_9_gram1038
private theorem box17503_9_gram1034_checked : box17503_9_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1024_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1034_run box17503_9_gram1034_left_eq box17503_9_gram1034_right_eq box17503_9_gram1035_checked box17503_9_gram1038_checked

def box17503_9_gram1024 : Tree 11 := .split 1 0xa371 8 10 (-72774703502951) box17503_9_gram1025 box17503_9_gram1034
theorem box17503_9_gram1024_checked : box17503_9_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1023_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1024_run box17503_9_gram1024_left_eq box17503_9_gram1024_right_eq box17503_9_gram1025_checked box17503_9_gram1034_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
