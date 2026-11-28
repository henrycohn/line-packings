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
private def box17503_15_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram869_left.bind (run row17503Orientation.signs 5 0x40314310403161834381))).map Grid.toRows)
private def box17503_15_gram870_run0 : Option (Grid 11) := box17503_15_gram870_run0Rows.map Grid.ofRows
private theorem box17503_15_gram870_run0_eq : (box17503_15_gram869_left.bind (run row17503Orientation.signs 5 0x40314310403161834381)) = box17503_15_gram870_run0 := by decide +kernel

private theorem box17503_15_gram870_run : box17503_15_gram869_left.bind (run row17503Orientation.signs 5 0x40314310403161834381) = box17503_15_gram870_run0 :=
  box17503_15_gram870_run0_eq

private def box17503_15_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram870_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
private def box17503_15_gram870_left : Option (Grid 11) := box17503_15_gram870_leftRows.map Grid.ofRows
private theorem box17503_15_gram870_left_eq : splitChild? row17503Orientation.signs box17503_15_gram870_run0 0 0 1 10 (127423732327198) false = box17503_15_gram870_left := by decide +kernel

private def box17503_15_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram870_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
private def box17503_15_gram870_right : Option (Grid 11) := box17503_15_gram870_rightRows.map Grid.ofRows
private theorem box17503_15_gram870_right_eq : splitChild? row17503Orientation.signs box17503_15_gram870_run0 0 0 1 10 (127423732327198) true = box17503_15_gram870_right := by decide +kernel

private def box17503_15_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram870_left.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a021a0a310431040a1a081a04140314310))).map Grid.toRows)
private def box17503_15_gram871_run0 : Option (Grid 11) := box17503_15_gram871_run0Rows.map Grid.ofRows
private theorem box17503_15_gram871_run0_eq : (box17503_15_gram870_left.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a021a0a310431040a1a081a04140314310)) = box17503_15_gram871_run0 := by decide +kernel

private def box17503_15_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram871_run0.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a0))).map Grid.toRows)
private def box17503_15_gram871_run8 : Option (Grid 11) := box17503_15_gram871_run8Rows.map Grid.ofRows
private theorem box17503_15_gram871_run8_eq : (box17503_15_gram871_run0.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a0)) = box17503_15_gram871_run8 := by decide +kernel

private def box17503_15_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram871_run8.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a0213061204310))).map Grid.toRows)
private def box17503_15_gram871_run16 : Option (Grid 11) := box17503_15_gram871_run16Rows.map Grid.ofRows
private theorem box17503_15_gram871_run16_eq : (box17503_15_gram871_run8.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a0213061204310)) = box17503_15_gram871_run16 := by decide +kernel

private def box17503_15_gram871_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram871_run16.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a0431043814031))).map Grid.toRows)
private def box17503_15_gram871_run24 : Option (Grid 11) := box17503_15_gram871_run24Rows.map Grid.ofRows
private theorem box17503_15_gram871_run24_eq : (box17503_15_gram871_run16.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a0431043814031)) = box17503_15_gram871_run24 := by decide +kernel

private def box17503_15_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram871_run24.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a0))).map Grid.toRows)
private def box17503_15_gram871_run32 : Option (Grid 11) := box17503_15_gram871_run32Rows.map Grid.ofRows
private theorem box17503_15_gram871_run32_eq : (box17503_15_gram871_run24.bind (run row17503Orientation.signs 8 0x403132a04310a28543814031a32184a082a043104381403184a0)) = box17503_15_gram871_run32 := by decide +kernel

private def box17503_15_gram871_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram871_run32.bind (run row17503Orientation.signs 5 0x403132a04310a2854381))).map Grid.toRows)
private def box17503_15_gram871_run40 : Option (Grid 11) := box17503_15_gram871_run40Rows.map Grid.ofRows
private theorem box17503_15_gram871_run40_eq : (box17503_15_gram871_run32.bind (run row17503Orientation.signs 5 0x403132a04310a2854381)) = box17503_15_gram871_run40 := by decide +kernel

private theorem box17503_15_gram871_run : box17503_15_gram870_left.bind (run row17503Orientation.signs 45 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a021a0a310431040a1a081a04140314310) = box17503_15_gram871_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a021a0a310431040a1a081a04140314310 box17503_15_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a0 box17503_15_gram871_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a0213061204310 box17503_15_gram871_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a0431043814031 box17503_15_gram871_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x403132a04310a28543814031a32184a082a043104381403184a0 box17503_15_gram871_run32_eq (box17503_15_gram871_run40_eq)))))

private def box17503_15_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram871_run40 0 0 1 8 (34012996873812) false).map Grid.toRows)
private def box17503_15_gram871_left : Option (Grid 11) := box17503_15_gram871_leftRows.map Grid.ofRows
private theorem box17503_15_gram871_left_eq : splitChild? row17503Orientation.signs box17503_15_gram871_run40 0 0 1 8 (34012996873812) false = box17503_15_gram871_left := by decide +kernel

private def box17503_15_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram871_run40 0 0 1 8 (34012996873812) true).map Grid.toRows)
private def box17503_15_gram871_right : Option (Grid 11) := box17503_15_gram871_rightRows.map Grid.ofRows
private theorem box17503_15_gram871_right_eq : splitChild? row17503Orientation.signs box17503_15_gram871_run40 0 0 1 8 (34012996873812) true = box17503_15_gram871_right := by decide +kernel

private def box17503_15_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram871_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_15_gram872_run0 : Option (Grid 11) := box17503_15_gram872_run0Rows.map Grid.ofRows
private theorem box17503_15_gram872_run0_eq : (box17503_15_gram871_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_15_gram872_run0 := by decide +kernel

private theorem box17503_15_gram872_run : box17503_15_gram871_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_15_gram872_run0 :=
  box17503_15_gram872_run0_eq

def box17503_15_gram872 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_15_gram872_checked : box17503_15_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram871_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram872_run (by decide +kernel)

private def box17503_15_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram871_right.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871867187318431803184a042a021304310))).map Grid.toRows)
private def box17503_15_gram873_run0 : Option (Grid 11) := box17503_15_gram873_run0Rows.map Grid.ofRows
private theorem box17503_15_gram873_run0_eq : (box17503_15_gram871_right.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871867187318431803184a042a021304310)) = box17503_15_gram873_run0 := by decide +kernel

private def box17503_15_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram873_run0.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871))).map Grid.toRows)
private def box17503_15_gram873_run8 : Option (Grid 11) := box17503_15_gram873_run8Rows.map Grid.ofRows
private theorem box17503_15_gram873_run8_eq : (box17503_15_gram873_run0.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871)) = box17503_15_gram873_run8 := by decide +kernel

private def box17503_15_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram873_run8.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5))).map Grid.toRows)
private def box17503_15_gram873_run16 : Option (Grid 11) := box17503_15_gram873_run16Rows.map Grid.ofRows
private theorem box17503_15_gram873_run16_eq : (box17503_15_gram873_run8.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5)) = box17503_15_gram873_run16 := by decide +kernel

private def box17503_15_gram873_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram873_run16.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a0))).map Grid.toRows)
private def box17503_15_gram873_run24 : Option (Grid 11) := box17503_15_gram873_run24Rows.map Grid.ofRows
private theorem box17503_15_gram873_run24_eq : (box17503_15_gram873_run16.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a0)) = box17503_15_gram873_run24 := by decide +kernel

private def box17503_15_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram873_run24.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a285))).map Grid.toRows)
private def box17503_15_gram873_run32 : Option (Grid 11) := box17503_15_gram873_run32Rows.map Grid.ofRows
private theorem box17503_15_gram873_run32_eq : (box17503_15_gram873_run24.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a285)) = box17503_15_gram873_run32 := by decide +kernel

private def box17503_15_gram873_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram873_run32.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a0))).map Grid.toRows)
private def box17503_15_gram873_run40 : Option (Grid 11) := box17503_15_gram873_run40Rows.map Grid.ofRows
private theorem box17503_15_gram873_run40_eq : (box17503_15_gram873_run32.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a0)) = box17503_15_gram873_run40 := by decide +kernel

private def box17503_15_gram873_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram873_run40.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a28560949184))).map Grid.toRows)
private def box17503_15_gram873_run48 : Option (Grid 11) := box17503_15_gram873_run48Rows.map Grid.ofRows
private theorem box17503_15_gram873_run48_eq : (box17503_15_gram873_run40.bind (run row17503Orientation.signs 8 0x4296927697a172a192a042a09180a940213064204296a28560949184)) = box17503_15_gram873_run48 := by decide +kernel

private def box17503_15_gram873_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram873_run48.bind (run row17503Orientation.signs 6 0x4296927697a172a192a042a0))).map Grid.toRows)
private def box17503_15_gram873_run56 : Option (Grid 11) := box17503_15_gram873_run56Rows.map Grid.ofRows
private theorem box17503_15_gram873_run56_eq : (box17503_15_gram873_run48.bind (run row17503Orientation.signs 6 0x4296927697a172a192a042a0)) = box17503_15_gram873_run56 := by decide +kernel

private theorem box17503_15_gram873_run : box17503_15_gram871_right.bind (run row17503Orientation.signs 62 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871867187318431803184a042a021304310) = box17503_15_gram873_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871867187318431803184a042a021304310 box17503_15_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871 box17503_15_gram873_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5 box17503_15_gram873_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a0 box17503_15_gram873_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a285 box17503_15_gram873_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a0 box17503_15_gram873_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927697a172a192a042a09180a940213064204296a28560949184 box17503_15_gram873_run48_eq (box17503_15_gram873_run56_eq)))))))

def box17503_15_gram873 : Tree 11 := .close 62 0x4296927697a172a192a042a09180a940213064204296a285609491849084906292a140819041843184a082a042a032a0a980a340213064204310a28591846084408186719041843184a082a042a032a021a0a34064206120431082a5a28591846084a381a08190814081a871867187318431803184a042a021304310
private theorem box17503_15_gram873_checked : box17503_15_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram871_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram873_run (by decide +kernel)

def box17503_15_gram871 : Tree 11 := .split 45 0x403132a04310a28543814031a32184a082a043104381403184a04310a2854381403184a043104381403184a082a14381403184a02130612043103210a2854031213082103210438184a021a0a310431040a1a081a04140314310 1 8 (34012996873812) box17503_15_gram872 box17503_15_gram873
private theorem box17503_15_gram871_checked : box17503_15_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram870_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram871_run box17503_15_gram871_left_eq box17503_15_gram871_right_eq box17503_15_gram872_checked box17503_15_gram873_checked

private def box17503_15_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram870_right.bind (run row17503Orientation.signs 6 0x9041843191a4a04140314310))).map Grid.toRows)
private def box17503_15_gram874_run0 : Option (Grid 11) := box17503_15_gram874_run0Rows.map Grid.ofRows
private theorem box17503_15_gram874_run0_eq : (box17503_15_gram870_right.bind (run row17503Orientation.signs 6 0x9041843191a4a04140314310)) = box17503_15_gram874_run0 := by decide +kernel

private theorem box17503_15_gram874_run : box17503_15_gram870_right.bind (run row17503Orientation.signs 6 0x9041843191a4a04140314310) = box17503_15_gram874_run0 :=
  box17503_15_gram874_run0_eq

private def box17503_15_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram874_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram874_left : Option (Grid 11) := box17503_15_gram874_leftRows.map Grid.ofRows
private theorem box17503_15_gram874_left_eq : splitChild? row17503Orientation.signs box17503_15_gram874_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram874_left := by decide +kernel

private def box17503_15_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram874_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram874_right : Option (Grid 11) := box17503_15_gram874_rightRows.map Grid.ofRows
private theorem box17503_15_gram874_right_eq : splitChild? row17503Orientation.signs box17503_15_gram874_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram874_right := by decide +kernel

private def box17503_15_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram874_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_15_gram875_run0 : Option (Grid 11) := box17503_15_gram875_run0Rows.map Grid.ofRows
private theorem box17503_15_gram875_run0_eq : (box17503_15_gram874_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_15_gram875_run0 := by decide +kernel

private theorem box17503_15_gram875_run : box17503_15_gram874_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_15_gram875_run0 :=
  box17503_15_gram875_run0_eq

private def box17503_15_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram875_run0 0 0 1 8 (34012996873812) false).map Grid.toRows)
private def box17503_15_gram875_left : Option (Grid 11) := box17503_15_gram875_leftRows.map Grid.ofRows
private theorem box17503_15_gram875_left_eq : splitChild? row17503Orientation.signs box17503_15_gram875_run0 0 0 1 8 (34012996873812) false = box17503_15_gram875_left := by decide +kernel

private def box17503_15_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram875_run0 0 0 1 8 (34012996873812) true).map Grid.toRows)
private def box17503_15_gram875_right : Option (Grid 11) := box17503_15_gram875_rightRows.map Grid.ofRows
private theorem box17503_15_gram875_right_eq : splitChild? row17503Orientation.signs box17503_15_gram875_run0 0 0 1 8 (34012996873812) true = box17503_15_gram875_right := by decide +kernel

private def box17503_15_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram875_left.bind (run row17503Orientation.signs 5 0x1083804184a0a0818041))).map Grid.toRows)
private def box17503_15_gram876_run0 : Option (Grid 11) := box17503_15_gram876_run0Rows.map Grid.ofRows
private theorem box17503_15_gram876_run0_eq : (box17503_15_gram875_left.bind (run row17503Orientation.signs 5 0x1083804184a0a0818041)) = box17503_15_gram876_run0 := by decide +kernel

private theorem box17503_15_gram876_run : box17503_15_gram875_left.bind (run row17503Orientation.signs 5 0x1083804184a0a0818041) = box17503_15_gram876_run0 :=
  box17503_15_gram876_run0_eq

def box17503_15_gram876 : Tree 11 := .close 5 0x1083804184a0a0818041
private theorem box17503_15_gram876_checked : box17503_15_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram875_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram876_run (by decide +kernel)

private def box17503_15_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram875_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a021808240213042103210918460844081867184a042a021a09781a081408187318031))).map Grid.toRows)
private def box17503_15_gram877_run0 : Option (Grid 11) := box17503_15_gram877_run0Rows.map Grid.ofRows
private theorem box17503_15_gram877_run0_eq : (box17503_15_gram875_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a021808240213042103210918460844081867184a042a021a09781a081408187318031)) = box17503_15_gram877_run0 := by decide +kernel

private def box17503_15_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram877_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a0218082402130421032109184608440818671))).map Grid.toRows)
private def box17503_15_gram877_run8 : Option (Grid 11) := box17503_15_gram877_run8Rows.map Grid.ofRows
private theorem box17503_15_gram877_run8_eq : (box17503_15_gram877_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a0218082402130421032109184608440818671)) = box17503_15_gram877_run8 := by decide +kernel

private def box17503_15_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram877_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a02180))).map Grid.toRows)
private def box17503_15_gram877_run16 : Option (Grid 11) := box17503_15_gram877_run16Rows.map Grid.ofRows
private theorem box17503_15_gram877_run16_eq : (box17503_15_gram877_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a02180)) = box17503_15_gram877_run16 := by decide +kernel

private def box17503_15_gram877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram877_run16.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a2859062))).map Grid.toRows)
private def box17503_15_gram877_run24 : Option (Grid 11) := box17503_15_gram877_run24Rows.map Grid.ofRows
private theorem box17503_15_gram877_run24_eq : (box17503_15_gram877_run16.bind (run row17503Orientation.signs 8 0xa940a920a2859084804390a284a082a0a9404310a2859062)) = box17503_15_gram877_run24 := by decide +kernel

private def box17503_15_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram877_run24.bind (run row17503Orientation.signs 4 0xa940a920a2859084))).map Grid.toRows)
private def box17503_15_gram877_run32 : Option (Grid 11) := box17503_15_gram877_run32Rows.map Grid.ofRows
private theorem box17503_15_gram877_run32_eq : (box17503_15_gram877_run24.bind (run row17503Orientation.signs 4 0xa940a920a2859084)) = box17503_15_gram877_run32 := by decide +kernel

private theorem box17503_15_gram877_run : box17503_15_gram875_right.bind (run row17503Orientation.signs 36 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a021808240213042103210918460844081867184a042a021a09781a081408187318031) = box17503_15_gram877_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a021808240213042103210918460844081867184a042a021a09781a081408187318031 box17503_15_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a0218082402130421032109184608440818671 box17503_15_gram877_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a02180 box17503_15_gram877_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a920a2859084804390a284a082a0a9404310a2859062 box17503_15_gram877_run24_eq (box17503_15_gram877_run32_eq))))

def box17503_15_gram877 : Tree 11 := .close 36 0xa940a920a2859084804390a284a082a0a9404310a285906282a1438192814081927184a082a021808240213042103210918460844081867184a042a021a09781a081408187318031
private theorem box17503_15_gram877_checked : box17503_15_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram875_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram877_run (by decide +kernel)

def box17503_15_gram875 : Tree 11 := .split 2 0x82a5a285 1 8 (34012996873812) box17503_15_gram876 box17503_15_gram877
private theorem box17503_15_gram875_checked : box17503_15_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram874_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram875_run box17503_15_gram875_left_eq box17503_15_gram875_right_eq box17503_15_gram876_checked box17503_15_gram877_checked

private def box17503_15_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram874_right.bind (run row17503Orientation.signs 8 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a082a0a980a250a31050a850a240a1a081))).map Grid.toRows)
private def box17503_15_gram878_run0 : Option (Grid 11) := box17503_15_gram878_run0Rows.map Grid.ofRows
private theorem box17503_15_gram878_run0_eq : (box17503_15_gram874_right.bind (run row17503Orientation.signs 8 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a082a0a980a250a31050a850a240a1a081)) = box17503_15_gram878_run0 := by decide +kernel

private def box17503_15_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram878_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a0))).map Grid.toRows)
private def box17503_15_gram878_run8 : Option (Grid 11) := box17503_15_gram878_run8Rows.map Grid.ofRows
private theorem box17503_15_gram878_run8_eq : (box17503_15_gram878_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a0)) = box17503_15_gram878_run8 := by decide +kernel

private def box17503_15_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram878_run8.bind (run row17503Orientation.signs 8 0xa940a920a285908490626052603292a1403184a082a0))).map Grid.toRows)
private def box17503_15_gram878_run16 : Option (Grid 11) := box17503_15_gram878_run16Rows.map Grid.ofRows
private theorem box17503_15_gram878_run16_eq : (box17503_15_gram878_run8.bind (run row17503Orientation.signs 8 0xa940a920a285908490626052603292a1403184a082a0)) = box17503_15_gram878_run16 := by decide +kernel

private def box17503_15_gram878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram878_run16.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_15_gram878_run24 : Option (Grid 11) := box17503_15_gram878_run24Rows.map Grid.ofRows
private theorem box17503_15_gram878_run24_eq : (box17503_15_gram878_run16.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_15_gram878_run24 := by decide +kernel

private theorem box17503_15_gram878_run : box17503_15_gram874_right.bind (run row17503Orientation.signs 27 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a082a0a980a250a31050a850a240a1a081) = box17503_15_gram878_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a082a0a980a250a31050a850a240a1a081 box17503_15_gram878_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a0 box17503_15_gram878_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a285908490626052603292a1403184a082a0 box17503_15_gram878_run16_eq (box17503_15_gram878_run24_eq)))

def box17503_15_gram878 : Tree 11 := .close 27 0xa940a920a285908490626052603292a1403184a082a032a021a050a8a28591844381804184a082a0a980a250a31050a850a240a1a081
private theorem box17503_15_gram878_checked : box17503_15_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram874_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram878_run (by decide +kernel)

def box17503_15_gram874 : Tree 11 := .split 6 0x9041843191a4a04140314310 8 10 (-127423732327198) box17503_15_gram875 box17503_15_gram878
private theorem box17503_15_gram874_checked : box17503_15_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram870_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram874_run box17503_15_gram874_left_eq box17503_15_gram874_right_eq box17503_15_gram875_checked box17503_15_gram878_checked

def box17503_15_gram870 : Tree 11 := .split 5 0x40314310403161834381 1 10 (127423732327198) box17503_15_gram871 box17503_15_gram874
theorem box17503_15_gram870_checked : box17503_15_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram869_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram870_run box17503_15_gram870_left_eq box17503_15_gram870_right_eq box17503_15_gram871_checked box17503_15_gram874_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
