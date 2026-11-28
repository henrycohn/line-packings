module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_15_gram119_run : box12133_15_gram93_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram93_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram93_right

private def box12133_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram93_right 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram119_left : Option (Grid 12) := box12133_15_gram119_leftRows.map Grid.ofRows
private theorem box12133_15_gram119_left_eq : splitChild? row12133Orientation.signs box12133_15_gram93_right 0 0 1 8 (143719492372233) false = box12133_15_gram119_left := by decide +kernel

private def box12133_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram93_right 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram119_right : Option (Grid 12) := box12133_15_gram119_rightRows.map Grid.ofRows
private theorem box12133_15_gram119_right_eq : splitChild? row12133Orientation.signs box12133_15_gram93_right 0 0 1 8 (143719492372233) true = box12133_15_gram119_right := by decide +kernel

private def box12133_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram119_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031))).map Grid.toRows)
private def box12133_15_gram120_run0 : Option (Grid 12) := box12133_15_gram120_run0Rows.map Grid.ofRows
private theorem box12133_15_gram120_run0_eq : (box12133_15_gram119_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031)) = box12133_15_gram120_run0 := by decide +kernel

private theorem box12133_15_gram120_run : box12133_15_gram119_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031) = box12133_15_gram120_run0 :=
  box12133_15_gram120_run0_eq

private def box12133_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram120_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram120_left : Option (Grid 12) := box12133_15_gram120_leftRows.map Grid.ofRows
private theorem box12133_15_gram120_left_eq : splitChild? row12133Orientation.signs box12133_15_gram120_run0 0 0 4 8 (48582726188716) false = box12133_15_gram120_left := by decide +kernel

private def box12133_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram120_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram120_right : Option (Grid 12) := box12133_15_gram120_rightRows.map Grid.ofRows
private theorem box12133_15_gram120_right_eq : splitChild? row12133Orientation.signs box12133_15_gram120_run0 0 0 4 8 (48582726188716) true = box12133_15_gram120_right := by decide +kernel

private def box12133_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram120_left.bind (run row12133Orientation.signs 7 0xb580b198b0989184908443814081))).map Grid.toRows)
private def box12133_15_gram121_run0 : Option (Grid 12) := box12133_15_gram121_run0Rows.map Grid.ofRows
private theorem box12133_15_gram121_run0_eq : (box12133_15_gram120_left.bind (run row12133Orientation.signs 7 0xb580b198b0989184908443814081)) = box12133_15_gram121_run0 := by decide +kernel

private theorem box12133_15_gram121_run : box12133_15_gram120_left.bind (run row12133Orientation.signs 7 0xb580b198b0989184908443814081) = box12133_15_gram121_run0 :=
  box12133_15_gram121_run0_eq

private def box12133_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram121_run0 0 0 1 10 (63593088021571) false).map Grid.toRows)
private def box12133_15_gram121_left : Option (Grid 12) := box12133_15_gram121_leftRows.map Grid.ofRows
private theorem box12133_15_gram121_left_eq : splitChild? row12133Orientation.signs box12133_15_gram121_run0 0 0 1 10 (63593088021571) false = box12133_15_gram121_left := by decide +kernel

private def box12133_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram121_run0 0 0 1 10 (63593088021571) true).map Grid.toRows)
private def box12133_15_gram121_right : Option (Grid 12) := box12133_15_gram121_rightRows.map Grid.ofRows
private theorem box12133_15_gram121_right_eq : splitChild? row12133Orientation.signs box12133_15_gram121_run0 0 0 1 10 (63593088021571) true = box12133_15_gram121_right := by decide +kernel

private def box12133_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram121_left.bind (run row12133Orientation.signs 9 0x3240421021303240421021303240421042a1))).map Grid.toRows)
private def box12133_15_gram122_run0 : Option (Grid 12) := box12133_15_gram122_run0Rows.map Grid.ofRows
private theorem box12133_15_gram122_run0_eq : (box12133_15_gram121_left.bind (run row12133Orientation.signs 9 0x3240421021303240421021303240421042a1)) = box12133_15_gram122_run0 := by decide +kernel

private theorem box12133_15_gram122_run : box12133_15_gram121_left.bind (run row12133Orientation.signs 9 0x3240421021303240421021303240421042a1) = box12133_15_gram122_run0 :=
  box12133_15_gram122_run0_eq

private def box12133_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram122_run0 0 0 1 8 (132722931492699) false).map Grid.toRows)
private def box12133_15_gram122_left : Option (Grid 12) := box12133_15_gram122_leftRows.map Grid.ofRows
private theorem box12133_15_gram122_left_eq : splitChild? row12133Orientation.signs box12133_15_gram122_run0 0 0 1 8 (132722931492699) false = box12133_15_gram122_left := by decide +kernel

private def box12133_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram122_run0 0 0 1 8 (132722931492699) true).map Grid.toRows)
private def box12133_15_gram122_right : Option (Grid 12) := box12133_15_gram122_rightRows.map Grid.ofRows
private theorem box12133_15_gram122_right_eq : splitChild? row12133Orientation.signs box12133_15_gram122_run0 0 0 1 8 (132722931492699) true = box12133_15_gram122_right := by decide +kernel

private def box12133_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram122_left.bind (run row12133Orientation.signs 31 0xb062603232b1b23132402130321021baba85a28542b3b481ba71b731b580824032404210b398b198b098938442a1ba819381438190814081a84180312130))).map Grid.toRows)
private def box12133_15_gram123_run0 : Option (Grid 12) := box12133_15_gram123_run0Rows.map Grid.ofRows
private theorem box12133_15_gram123_run0_eq : (box12133_15_gram122_left.bind (run row12133Orientation.signs 31 0xb062603232b1b23132402130321021baba85a28542b3b481ba71b731b580824032404210b398b198b098938442a1ba819381438190814081a84180312130)) = box12133_15_gram123_run0 := by decide +kernel

private theorem box12133_15_gram123_run : box12133_15_gram122_left.bind (run row12133Orientation.signs 31 0xb062603232b1b23132402130321021baba85a28542b3b481ba71b731b580824032404210b398b198b098938442a1ba819381438190814081a84180312130) = box12133_15_gram123_run0 :=
  box12133_15_gram123_run0_eq

def box12133_15_gram123 : Tree 12 := .close 31 0xb062603232b1b23132402130321021baba85a28542b3b481ba71b731b580824032404210b398b198b098938442a1ba819381438190814081a84180312130
private theorem box12133_15_gram123_checked : box12133_15_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram122_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram123_run (by decide +kernel)

private def box12133_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram122_right.bind (run row12133Orientation.signs 16 0xb3212130321021b3324042b332404210b398b1989384b481938143814081b231))).map Grid.toRows)
private def box12133_15_gram124_run0 : Option (Grid 12) := box12133_15_gram124_run0Rows.map Grid.ofRows
private theorem box12133_15_gram124_run0_eq : (box12133_15_gram122_right.bind (run row12133Orientation.signs 16 0xb3212130321021b3324042b332404210b398b1989384b481938143814081b231)) = box12133_15_gram124_run0 := by decide +kernel

private theorem box12133_15_gram124_run : box12133_15_gram122_right.bind (run row12133Orientation.signs 16 0xb3212130321021b3324042b332404210b398b1989384b481938143814081b231) = box12133_15_gram124_run0 :=
  box12133_15_gram124_run0_eq

def box12133_15_gram124 : Tree 12 := .close 16 0xb3212130321021b3324042b332404210b398b1989384b481938143814081b231
private theorem box12133_15_gram124_checked : box12133_15_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram124_run (by decide +kernel)

def box12133_15_gram122 : Tree 12 := .split 9 0x3240421021303240421021303240421042a1 1 8 (132722931492699) box12133_15_gram123 box12133_15_gram124
private theorem box12133_15_gram122_checked : box12133_15_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram122_run box12133_15_gram122_left_eq box12133_15_gram122_right_eq box12133_15_gram123_checked box12133_15_gram124_checked

private def box12133_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram121_right.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1))).map Grid.toRows)
private def box12133_15_gram125_run0 : Option (Grid 12) := box12133_15_gram125_run0Rows.map Grid.ofRows
private theorem box12133_15_gram125_run0_eq : (box12133_15_gram121_right.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1)) = box12133_15_gram125_run0 := by decide +kernel

private theorem box12133_15_gram125_run : box12133_15_gram121_right.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1) = box12133_15_gram125_run0 :=
  box12133_15_gram125_run0_eq

private def box12133_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram125_run0 0 0 1 8 (132722931492699) false).map Grid.toRows)
private def box12133_15_gram125_left : Option (Grid 12) := box12133_15_gram125_leftRows.map Grid.ofRows
private theorem box12133_15_gram125_left_eq : splitChild? row12133Orientation.signs box12133_15_gram125_run0 0 0 1 8 (132722931492699) false = box12133_15_gram125_left := by decide +kernel

private def box12133_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram125_run0 0 0 1 8 (132722931492699) true).map Grid.toRows)
private def box12133_15_gram125_right : Option (Grid 12) := box12133_15_gram125_rightRows.map Grid.ofRows
private theorem box12133_15_gram125_right_eq : splitChild? row12133Orientation.signs box12133_15_gram125_run0 0 0 1 8 (132722931492699) true = box12133_15_gram125_right := by decide +kernel

private def box12133_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram125_left.bind (run row12133Orientation.signs 29 0x90b8b06260323240421042b3b2a142a1213021baba85a285ba81b481b580824032404210b398b198b098938442a19381438190814081a8418031))).map Grid.toRows)
private def box12133_15_gram126_run0 : Option (Grid 12) := box12133_15_gram126_run0Rows.map Grid.ofRows
private theorem box12133_15_gram126_run0_eq : (box12133_15_gram125_left.bind (run row12133Orientation.signs 29 0x90b8b06260323240421042b3b2a142a1213021baba85a285ba81b481b580824032404210b398b198b098938442a19381438190814081a8418031)) = box12133_15_gram126_run0 := by decide +kernel

private theorem box12133_15_gram126_run : box12133_15_gram125_left.bind (run row12133Orientation.signs 29 0x90b8b06260323240421042b3b2a142a1213021baba85a285ba81b481b580824032404210b398b198b098938442a19381438190814081a8418031) = box12133_15_gram126_run0 :=
  box12133_15_gram126_run0_eq

def box12133_15_gram126 : Tree 12 := .close 29 0x90b8b06260323240421042b3b2a142a1213021baba85a285ba81b481b580824032404210b398b198b098938442a19381438190814081a8418031
private theorem box12133_15_gram126_checked : box12133_15_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram126_run (by decide +kernel)

private def box12133_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram125_right.bind (run row12133Orientation.signs 32 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251324021baba85b5a142a1a251a890213051a9ba8551a460b3ba819381a941a041b580324054b851b8b198b09850989184908442a1b48190814081a84180312130))).map Grid.toRows)
private def box12133_15_gram127_run0 : Option (Grid 12) := box12133_15_gram127_run0Rows.map Grid.ofRows
private theorem box12133_15_gram127_run0_eq : (box12133_15_gram125_right.bind (run row12133Orientation.signs 32 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251324021baba85b5a142a1a251a890213051a9ba8551a460b3ba819381a941a041b580324054b851b8b198b09850989184908442a1b48190814081a84180312130)) = box12133_15_gram127_run0 := by decide +kernel

private def box12133_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram127_run0.bind (run row12133Orientation.signs 32 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251))).map Grid.toRows)
private def box12133_15_gram127_run32 : Option (Grid 12) := box12133_15_gram127_run32Rows.map Grid.ofRows
private theorem box12133_15_gram127_run32_eq : (box12133_15_gram127_run0.bind (run row12133Orientation.signs 32 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251)) = box12133_15_gram127_run32 := by decide +kernel

private def box12133_15_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram127_run32.bind (run row12133Orientation.signs 30 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a25132402130))).map Grid.toRows)
private def box12133_15_gram127_run64 : Option (Grid 12) := box12133_15_gram127_run64Rows.map Grid.ofRows
private theorem box12133_15_gram127_run64_eq : (box12133_15_gram127_run32.bind (run row12133Orientation.signs 30 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a25132402130)) = box12133_15_gram127_run64 := by decide +kernel

private theorem box12133_15_gram127_run : box12133_15_gram125_right.bind (run row12133Orientation.signs 94 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251324021baba85b5a142a1a251a890213051a9ba8551a460b3ba819381a941a041b580324054b851b8b198b09850989184908442a1b48190814081a84180312130) = box12133_15_gram127_run64 :=
  run_from_eq row12133Orientation.signs 32 62 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251324021baba85b5a142a1a251a890213051a9ba8551a460b3ba819381a941a041b580324054b851b8b198b09850989184908442a1b48190814081a84180312130 box12133_15_gram127_run0_eq (run_from_eq row12133Orientation.signs 32 30 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251 box12133_15_gram127_run32_eq (box12133_15_gram127_run64_eq))

private def box12133_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram127_run64 0 0 4 8 (39229549071159) false).map Grid.toRows)
private def box12133_15_gram127_left : Option (Grid 12) := box12133_15_gram127_leftRows.map Grid.ofRows
private theorem box12133_15_gram127_left_eq : splitChild? row12133Orientation.signs box12133_15_gram127_run64 0 0 4 8 (39229549071159) false = box12133_15_gram127_left := by decide +kernel

private def box12133_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram127_run64 0 0 4 8 (39229549071159) true).map Grid.toRows)
private def box12133_15_gram127_right : Option (Grid 12) := box12133_15_gram127_rightRows.map Grid.ofRows
private theorem box12133_15_gram127_right_eq : splitChild? row12133Orientation.signs box12133_15_gram127_run64 0 0 4 8 (39229549071159) true = box12133_15_gram127_right := by decide +kernel

private def box12133_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram127_left.bind (run row12133Orientation.signs 18 0x32b12130321021bab398b198ba85a28593849184b5a1ba814381a841a890824021304210))).map Grid.toRows)
private def box12133_15_gram128_run0 : Option (Grid 12) := box12133_15_gram128_run0Rows.map Grid.ofRows
private theorem box12133_15_gram128_run0_eq : (box12133_15_gram127_left.bind (run row12133Orientation.signs 18 0x32b12130321021bab398b198ba85a28593849184b5a1ba814381a841a890824021304210)) = box12133_15_gram128_run0 := by decide +kernel

private theorem box12133_15_gram128_run : box12133_15_gram127_left.bind (run row12133Orientation.signs 18 0x32b12130321021bab398b198ba85a28593849184b5a1ba814381a841a890824021304210) = box12133_15_gram128_run0 :=
  box12133_15_gram128_run0_eq

def box12133_15_gram128 : Tree 12 := .close 18 0x32b12130321021bab398b198ba85a28593849184b5a1ba814381a841a890824021304210
private theorem box12133_15_gram128_checked : box12133_15_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram128_run (by decide +kernel)

private def box12133_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram127_right.bind (run row12133Orientation.signs 16 0x51a451a2a2b1a251ba412130321021ba54b851b8b498b198ba859184ba81a841))).map Grid.toRows)
private def box12133_15_gram129_run0 : Option (Grid 12) := box12133_15_gram129_run0Rows.map Grid.ofRows
private theorem box12133_15_gram129_run0_eq : (box12133_15_gram127_right.bind (run row12133Orientation.signs 16 0x51a451a2a2b1a251ba412130321021ba54b851b8b498b198ba859184ba81a841)) = box12133_15_gram129_run0 := by decide +kernel

private theorem box12133_15_gram129_run : box12133_15_gram127_right.bind (run row12133Orientation.signs 16 0x51a451a2a2b1a251ba412130321021ba54b851b8b498b198ba859184ba81a841) = box12133_15_gram129_run0 :=
  box12133_15_gram129_run0_eq

def box12133_15_gram129 : Tree 12 := .close 16 0x51a451a2a2b1a251ba412130321021ba54b851b8b498b198ba859184ba81a841
private theorem box12133_15_gram129_checked : box12133_15_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram129_run (by decide +kernel)

def box12133_15_gram127 : Tree 12 := .split 94 0xa095ba8550b2b062b2a142a1a251a8903240213021baa095ba8550b2b5a1b2a142a1a251a8903240213021baa09550b2b062b2a142a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021ba42a1a2513240213021baba85b5a142a1a2513240213021baba85b5a142a1a251324021baba85b5a142a1a251a890213051a9ba8551a460b3ba819381a941a041b580324054b851b8b198b09850989184908442a1b48190814081a84180312130 4 8 (39229549071159) box12133_15_gram128 box12133_15_gram129
private theorem box12133_15_gram127_checked : box12133_15_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram125_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram127_run box12133_15_gram127_left_eq box12133_15_gram127_right_eq box12133_15_gram128_checked box12133_15_gram129_checked

def box12133_15_gram125 : Tree 12 := .split 6 0x3240421021303240421042a1 1 8 (132722931492699) box12133_15_gram126 box12133_15_gram127
private theorem box12133_15_gram125_checked : box12133_15_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram125_run box12133_15_gram125_left_eq box12133_15_gram125_right_eq box12133_15_gram126_checked box12133_15_gram127_checked

def box12133_15_gram121 : Tree 12 := .split 7 0xb580b198b0989184908443814081 1 10 (63593088021571) box12133_15_gram122 box12133_15_gram125
private theorem box12133_15_gram121_checked : box12133_15_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram120_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram121_run box12133_15_gram121_left_eq box12133_15_gram121_right_eq box12133_15_gram122_checked box12133_15_gram125_checked

private def box12133_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram120_right.bind (run row12133Orientation.signs 26 0x32b12130b1203210b062b2312140213042b3324042a5421054b860b3b5802130b384b184b08432404210b498b19842a143814081))).map Grid.toRows)
private def box12133_15_gram130_run0 : Option (Grid 12) := box12133_15_gram130_run0Rows.map Grid.ofRows
private theorem box12133_15_gram130_run0_eq : (box12133_15_gram120_right.bind (run row12133Orientation.signs 26 0x32b12130b1203210b062b2312140213042b3324042a5421054b860b3b5802130b384b184b08432404210b498b19842a143814081)) = box12133_15_gram130_run0 := by decide +kernel

private theorem box12133_15_gram130_run : box12133_15_gram120_right.bind (run row12133Orientation.signs 26 0x32b12130b1203210b062b2312140213042b3324042a5421054b860b3b5802130b384b184b08432404210b498b19842a143814081) = box12133_15_gram130_run0 :=
  box12133_15_gram130_run0_eq

def box12133_15_gram130 : Tree 12 := .close 26 0x32b12130b1203210b062b2312140213042b3324042a5421054b860b3b5802130b384b184b08432404210b498b19842a143814081
private theorem box12133_15_gram130_checked : box12133_15_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram130_run (by decide +kernel)

def box12133_15_gram120 : Tree 12 := .split 6 0x908190319384938143818031 4 8 (48582726188716) box12133_15_gram121 box12133_15_gram130
private theorem box12133_15_gram120_checked : box12133_15_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram119_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram120_run box12133_15_gram120_left_eq box12133_15_gram120_right_eq box12133_15_gram121_checked box12133_15_gram130_checked

private def box12133_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram119_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_15_gram131_run0 : Option (Grid 12) := box12133_15_gram131_run0Rows.map Grid.ofRows
private theorem box12133_15_gram131_run0_eq : (box12133_15_gram119_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_15_gram131_run0 := by decide +kernel

private theorem box12133_15_gram131_run : box12133_15_gram119_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_15_gram131_run0 :=
  box12133_15_gram131_run0_eq

private def box12133_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram131_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram131_left : Option (Grid 12) := box12133_15_gram131_leftRows.map Grid.ofRows
private theorem box12133_15_gram131_left_eq : splitChild? row12133Orientation.signs box12133_15_gram131_run0 0 0 4 8 (48582726188716) false = box12133_15_gram131_left := by decide +kernel

private def box12133_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram131_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram131_right : Option (Grid 12) := box12133_15_gram131_rightRows.map Grid.ofRows
private theorem box12133_15_gram131_right_eq : splitChild? row12133Orientation.signs box12133_15_gram131_run0 0 0 4 8 (48582726188716) true = box12133_15_gram131_right := by decide +kernel

private def box12133_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram131_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b0989031b481938151b8b198938491844381))).map Grid.toRows)
private def box12133_15_gram132_run0 : Option (Grid 12) := box12133_15_gram132_run0Rows.map Grid.ofRows
private theorem box12133_15_gram132_run0_eq : (box12133_15_gram131_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b0989031b481938151b8b198938491844381)) = box12133_15_gram132_run0 := by decide +kernel

private theorem box12133_15_gram132_run : box12133_15_gram131_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b0989031b481938151b8b198938491844381) = box12133_15_gram132_run0 :=
  box12133_15_gram132_run0_eq

private def box12133_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram132_run0 0 0 1 10 (63593088021571) false).map Grid.toRows)
private def box12133_15_gram132_left : Option (Grid 12) := box12133_15_gram132_leftRows.map Grid.ofRows
private theorem box12133_15_gram132_left_eq : splitChild? row12133Orientation.signs box12133_15_gram132_run0 0 0 1 10 (63593088021571) false = box12133_15_gram132_left := by decide +kernel

private def box12133_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram132_run0 0 0 1 10 (63593088021571) true).map Grid.toRows)
private def box12133_15_gram132_right : Option (Grid 12) := box12133_15_gram132_rightRows.map Grid.ofRows
private theorem box12133_15_gram132_right_eq : splitChild? row12133Orientation.signs box12133_15_gram132_run0 0 0 1 10 (63593088021571) true = box12133_15_gram132_right := by decide +kernel

private def box12133_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram132_left.bind (run row12133Orientation.signs 2 0x42a1a941))).map Grid.toRows)
private def box12133_15_gram133_run0 : Option (Grid 12) := box12133_15_gram133_run0Rows.map Grid.ofRows
private theorem box12133_15_gram133_run0_eq : (box12133_15_gram132_left.bind (run row12133Orientation.signs 2 0x42a1a941)) = box12133_15_gram133_run0 := by decide +kernel

private theorem box12133_15_gram133_run : box12133_15_gram132_left.bind (run row12133Orientation.signs 2 0x42a1a941) = box12133_15_gram133_run0 :=
  box12133_15_gram133_run0_eq

private def box12133_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram133_run0 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram133_left : Option (Grid 12) := box12133_15_gram133_leftRows.map Grid.ofRows
private theorem box12133_15_gram133_left_eq : splitChild? row12133Orientation.signs box12133_15_gram133_run0 0 0 1 8 (154716053251767) false = box12133_15_gram133_left := by decide +kernel

private def box12133_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram133_run0 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram133_right : Option (Grid 12) := box12133_15_gram133_rightRows.map Grid.ofRows
private theorem box12133_15_gram133_right_eq : splitChild? row12133Orientation.signs box12133_15_gram133_run0 0 0 1 8 (154716053251767) true = box12133_15_gram133_right := by decide +kernel

private def box12133_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram133_left.bind (run row12133Orientation.signs 32 0xb3212130321021b3324042b34210321021ba42a1a2512130321021baa2512130ba853240b5a1b2a142a121baba85b5a1a2512130ba85b5a13240421042a1a890213051a9ba8551a4ba81b481a0413240421054b851b8b398b198b4819381438190814081a8418031))).map Grid.toRows)
private def box12133_15_gram134_run0 : Option (Grid 12) := box12133_15_gram134_run0Rows.map Grid.ofRows
private theorem box12133_15_gram134_run0_eq : (box12133_15_gram133_left.bind (run row12133Orientation.signs 32 0xb3212130321021b3324042b34210321021ba42a1a2512130321021baa2512130ba853240b5a1b2a142a121baba85b5a1a2512130ba85b5a13240421042a1a890213051a9ba8551a4ba81b481a0413240421054b851b8b398b198b4819381438190814081a8418031)) = box12133_15_gram134_run0 := by decide +kernel

private def box12133_15_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram134_run0.bind (run row12133Orientation.signs 20 0xb3212130321021b3324042b34210321021ba42a1a2512130321021baa2512130ba853240b5a1b2a1))).map Grid.toRows)
private def box12133_15_gram134_run32 : Option (Grid 12) := box12133_15_gram134_run32Rows.map Grid.ofRows
private theorem box12133_15_gram134_run32_eq : (box12133_15_gram134_run0.bind (run row12133Orientation.signs 20 0xb3212130321021b3324042b34210321021ba42a1a2512130321021baa2512130ba853240b5a1b2a1)) = box12133_15_gram134_run32 := by decide +kernel

private theorem box12133_15_gram134_run : box12133_15_gram133_left.bind (run row12133Orientation.signs 52 0xb3212130321021b3324042b34210321021ba42a1a2512130321021baa2512130ba853240b5a1b2a142a121baba85b5a1a2512130ba85b5a13240421042a1a890213051a9ba8551a4ba81b481a0413240421054b851b8b398b198b4819381438190814081a8418031) = box12133_15_gram134_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0xb3212130321021b3324042b34210321021ba42a1a2512130321021baa2512130ba853240b5a1b2a142a121baba85b5a1a2512130ba85b5a13240421042a1a890213051a9ba8551a4ba81b481a0413240421054b851b8b398b198b4819381438190814081a8418031 box12133_15_gram134_run0_eq (box12133_15_gram134_run32_eq)

def box12133_15_gram134 : Tree 12 := .close 52 0xb3212130321021b3324042b34210321021ba42a1a2512130321021baa2512130ba853240b5a1b2a142a121baba85b5a1a2512130ba85b5a13240421042a1a890213051a9ba8551a4ba81b481a0413240421054b851b8b398b198b4819381438190814081a8418031
private theorem box12133_15_gram134_checked : box12133_15_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram133_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram134_run (by decide +kernel)

private def box12133_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram133_right.bind (run row12133Orientation.signs 29 0xb052b5a1b2a1ba51a251ba412130321021ba51a950a9ba81b481ba51a251a941a04151a951b8b198b0985098ba859184908490814081a8418031))).map Grid.toRows)
private def box12133_15_gram135_run0 : Option (Grid 12) := box12133_15_gram135_run0Rows.map Grid.ofRows
private theorem box12133_15_gram135_run0_eq : (box12133_15_gram133_right.bind (run row12133Orientation.signs 29 0xb052b5a1b2a1ba51a251ba412130321021ba51a950a9ba81b481ba51a251a941a04151a951b8b198b0985098ba859184908490814081a8418031)) = box12133_15_gram135_run0 := by decide +kernel

private theorem box12133_15_gram135_run : box12133_15_gram133_right.bind (run row12133Orientation.signs 29 0xb052b5a1b2a1ba51a251ba412130321021ba51a950a9ba81b481ba51a251a941a04151a951b8b198b0985098ba859184908490814081a8418031) = box12133_15_gram135_run0 :=
  box12133_15_gram135_run0_eq

def box12133_15_gram135 : Tree 12 := .close 29 0xb052b5a1b2a1ba51a251ba412130321021ba51a950a9ba81b481ba51a251a941a04151a951b8b198b0985098ba859184908490814081a8418031
private theorem box12133_15_gram135_checked : box12133_15_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram133_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram135_run (by decide +kernel)

def box12133_15_gram133 : Tree 12 := .split 2 0x42a1a941 1 8 (154716053251767) box12133_15_gram134 box12133_15_gram135
private theorem box12133_15_gram133_checked : box12133_15_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram132_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram133_run box12133_15_gram133_left_eq box12133_15_gram133_right_eq box12133_15_gram134_checked box12133_15_gram135_checked

private def box12133_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram132_right.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a151a9ba8551a4ba81a941a841))).map Grid.toRows)
private def box12133_15_gram136_run0 : Option (Grid 12) := box12133_15_gram136_run0Rows.map Grid.ofRows
private theorem box12133_15_gram136_run0_eq : (box12133_15_gram132_right.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a151a9ba8551a4ba81a941a841)) = box12133_15_gram136_run0 := by decide +kernel

private theorem box12133_15_gram136_run : box12133_15_gram132_right.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a151a9ba8551a4ba81a941a841) = box12133_15_gram136_run0 :=
  box12133_15_gram136_run0_eq

private def box12133_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram136_run0 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram136_left : Option (Grid 12) := box12133_15_gram136_leftRows.map Grid.ofRows
private theorem box12133_15_gram136_left_eq : splitChild? row12133Orientation.signs box12133_15_gram136_run0 0 0 1 8 (154716053251767) false = box12133_15_gram136_left := by decide +kernel

private def box12133_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram136_run0 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram136_right : Option (Grid 12) := box12133_15_gram136_rightRows.map Grid.ofRows
private theorem box12133_15_gram136_right_eq : splitChild? row12133Orientation.signs box12133_15_gram136_run0 0 0 1 8 (154716053251767) true = box12133_15_gram136_right := by decide +kernel

private def box12133_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram136_left.bind (run row12133Orientation.signs 19 0x81b0b180b052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba814081a8418031))).map Grid.toRows)
private def box12133_15_gram137_run0 : Option (Grid 12) := box12133_15_gram137_run0Rows.map Grid.ofRows
private theorem box12133_15_gram137_run0_eq : (box12133_15_gram136_left.bind (run row12133Orientation.signs 19 0x81b0b180b052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba814081a8418031)) = box12133_15_gram137_run0 := by decide +kernel

private theorem box12133_15_gram137_run : box12133_15_gram136_left.bind (run row12133Orientation.signs 19 0x81b0b180b052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba814081a8418031) = box12133_15_gram137_run0 :=
  box12133_15_gram137_run0_eq

def box12133_15_gram137 : Tree 12 := .close 19 0x81b0b180b052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba814081a8418031
private theorem box12133_15_gram137_checked : box12133_15_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram137_run (by decide +kernel)

private def box12133_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram136_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a04151b8b198b09850984081a8418031))).map Grid.toRows)
private def box12133_15_gram138_run0 : Option (Grid 12) := box12133_15_gram138_run0Rows.map Grid.ofRows
private theorem box12133_15_gram138_run0_eq : (box12133_15_gram136_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a04151b8b198b09850984081a8418031)) = box12133_15_gram138_run0 := by decide +kernel

private theorem box12133_15_gram138_run : box12133_15_gram136_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a04151b8b198b09850984081a8418031) = box12133_15_gram138_run0 :=
  box12133_15_gram138_run0_eq

def box12133_15_gram138 : Tree 12 := .close 14 0xb052b5a1b2a150a1ba81ba51a04151b8b198b09850984081a8418031
private theorem box12133_15_gram138_checked : box12133_15_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram138_run (by decide +kernel)

def box12133_15_gram136 : Tree 12 := .split 10 0xba85b5a1ba85b5a151a9ba8551a4ba81a941a841 1 8 (154716053251767) box12133_15_gram137 box12133_15_gram138
private theorem box12133_15_gram136_checked : box12133_15_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram132_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram136_run box12133_15_gram136_left_eq box12133_15_gram136_right_eq box12133_15_gram137_checked box12133_15_gram138_checked

def box12133_15_gram132 : Tree 12 := .split 12 0x51a454b8b580b0989031b481938151b8b198938491844381 1 10 (63593088021571) box12133_15_gram133 box12133_15_gram136
private theorem box12133_15_gram132_checked : box12133_15_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram131_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram132_run box12133_15_gram132_left_eq box12133_15_gram132_right_eq box12133_15_gram133_checked box12133_15_gram136_checked

private def box12133_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram131_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_15_gram139_run0 : Option (Grid 12) := box12133_15_gram139_run0Rows.map Grid.ofRows
private theorem box12133_15_gram139_run0_eq : (box12133_15_gram131_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_15_gram139_run0 := by decide +kernel

private theorem box12133_15_gram139_run : box12133_15_gram131_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_15_gram139_run0 :=
  box12133_15_gram139_run0_eq

private def box12133_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram139_run0 0 0 1 10 (63593088021571) false).map Grid.toRows)
private def box12133_15_gram139_left : Option (Grid 12) := box12133_15_gram139_leftRows.map Grid.ofRows
private theorem box12133_15_gram139_left_eq : splitChild? row12133Orientation.signs box12133_15_gram139_run0 0 0 1 10 (63593088021571) false = box12133_15_gram139_left := by decide +kernel

private def box12133_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram139_run0 0 0 1 10 (63593088021571) true).map Grid.toRows)
private def box12133_15_gram139_right : Option (Grid 12) := box12133_15_gram139_rightRows.map Grid.ofRows
private theorem box12133_15_gram139_right_eq : splitChild? row12133Orientation.signs box12133_15_gram139_run0 0 0 1 10 (63593088021571) true = box12133_15_gram139_right := by decide +kernel

private def box12133_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram139_left.bind (run row12133Orientation.signs 9 0xa25142a551a454b8b5a1ba41ba85ba84a841))).map Grid.toRows)
private def box12133_15_gram140_run0 : Option (Grid 12) := box12133_15_gram140_run0Rows.map Grid.ofRows
private theorem box12133_15_gram140_run0_eq : (box12133_15_gram139_left.bind (run row12133Orientation.signs 9 0xa25142a551a454b8b5a1ba41ba85ba84a841)) = box12133_15_gram140_run0 := by decide +kernel

private theorem box12133_15_gram140_run : box12133_15_gram139_left.bind (run row12133Orientation.signs 9 0xa25142a551a454b8b5a1ba41ba85ba84a841) = box12133_15_gram140_run0 :=
  box12133_15_gram140_run0_eq

private def box12133_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram140_run0 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram140_left : Option (Grid 12) := box12133_15_gram140_leftRows.map Grid.ofRows
private theorem box12133_15_gram140_left_eq : splitChild? row12133Orientation.signs box12133_15_gram140_run0 0 0 1 8 (154716053251767) false = box12133_15_gram140_left := by decide +kernel

private def box12133_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram140_run0 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram140_right : Option (Grid 12) := box12133_15_gram140_rightRows.map Grid.ofRows
private theorem box12133_15_gram140_right_eq : splitChild? row12133Orientation.signs box12133_15_gram140_run0 0 0 1 8 (154716053251767) true = box12133_15_gram140_right := by decide +kernel

private def box12133_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram140_left.bind (run row12133Orientation.signs 29 0x218021308210321082a521b3a2b121402130321021baba8542b3b5a1a251ba41324021304210321021bab198ba85b384918443814081a8418031))).map Grid.toRows)
private def box12133_15_gram141_run0 : Option (Grid 12) := box12133_15_gram141_run0Rows.map Grid.ofRows
private theorem box12133_15_gram141_run0_eq : (box12133_15_gram140_left.bind (run row12133Orientation.signs 29 0x218021308210321082a521b3a2b121402130321021baba8542b3b5a1a251ba41324021304210321021bab198ba85b384918443814081a8418031)) = box12133_15_gram141_run0 := by decide +kernel

private theorem box12133_15_gram141_run : box12133_15_gram140_left.bind (run row12133Orientation.signs 29 0x218021308210321082a521b3a2b121402130321021baba8542b3b5a1a251ba41324021304210321021bab198ba85b384918443814081a8418031) = box12133_15_gram141_run0 :=
  box12133_15_gram141_run0_eq

def box12133_15_gram141 : Tree 12 := .close 29 0x218021308210321082a521b3a2b121402130321021baba8542b3b5a1a251ba41324021304210321021bab198ba85b384918443814081a8418031
private theorem box12133_15_gram141_checked : box12133_15_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram141_run (by decide +kernel)

private def box12133_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram140_right.bind (run row12133Orientation.signs 19 0x312021a442b3a25142512130321021baba85b5a154a1a251ba41b198ba85918451834381a841))).map Grid.toRows)
private def box12133_15_gram142_run0 : Option (Grid 12) := box12133_15_gram142_run0Rows.map Grid.ofRows
private theorem box12133_15_gram142_run0_eq : (box12133_15_gram140_right.bind (run row12133Orientation.signs 19 0x312021a442b3a25142512130321021baba85b5a154a1a251ba41b198ba85918451834381a841)) = box12133_15_gram142_run0 := by decide +kernel

private theorem box12133_15_gram142_run : box12133_15_gram140_right.bind (run row12133Orientation.signs 19 0x312021a442b3a25142512130321021baba85b5a154a1a251ba41b198ba85918451834381a841) = box12133_15_gram142_run0 :=
  box12133_15_gram142_run0_eq

def box12133_15_gram142 : Tree 12 := .close 19 0x312021a442b3a25142512130321021baba85b5a154a1a251ba41b198ba85918451834381a841
private theorem box12133_15_gram142_checked : box12133_15_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram142_run (by decide +kernel)

def box12133_15_gram140 : Tree 12 := .split 9 0xa25142a551a454b8b5a1ba41ba85ba84a841 1 8 (154716053251767) box12133_15_gram141 box12133_15_gram142
private theorem box12133_15_gram140_checked : box12133_15_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram140_run box12133_15_gram140_left_eq box12133_15_gram140_right_eq box12133_15_gram141_checked box12133_15_gram142_checked

private def box12133_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram139_right.bind (run row12133Orientation.signs 18 0x814343b2b2a142a1a25142512130321021baba8554a1b581a25151a454b8b5a1ba41a841))).map Grid.toRows)
private def box12133_15_gram143_run0 : Option (Grid 12) := box12133_15_gram143_run0Rows.map Grid.ofRows
private theorem box12133_15_gram143_run0_eq : (box12133_15_gram139_right.bind (run row12133Orientation.signs 18 0x814343b2b2a142a1a25142512130321021baba8554a1b581a25151a454b8b5a1ba41a841)) = box12133_15_gram143_run0 := by decide +kernel

private theorem box12133_15_gram143_run : box12133_15_gram139_right.bind (run row12133Orientation.signs 18 0x814343b2b2a142a1a25142512130321021baba8554a1b581a25151a454b8b5a1ba41a841) = box12133_15_gram143_run0 :=
  box12133_15_gram143_run0_eq

def box12133_15_gram143 : Tree 12 := .close 18 0x814343b2b2a142a1a25142512130321021baba8554a1b581a25151a454b8b5a1ba41a841
private theorem box12133_15_gram143_checked : box12133_15_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram143_run (by decide +kernel)

def box12133_15_gram139 : Tree 12 := .split 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (63593088021571) box12133_15_gram140 box12133_15_gram143
private theorem box12133_15_gram139_checked : box12133_15_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram131_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram139_run box12133_15_gram139_left_eq box12133_15_gram139_right_eq box12133_15_gram140_checked box12133_15_gram143_checked

def box12133_15_gram131 : Tree 12 := .split 1 0x8031 4 8 (48582726188716) box12133_15_gram132 box12133_15_gram139
private theorem box12133_15_gram131_checked : box12133_15_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram119_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram131_run box12133_15_gram131_left_eq box12133_15_gram131_right_eq box12133_15_gram132_checked box12133_15_gram139_checked

def box12133_15_gram119 : Tree 12 := .split 0 0x0 1 8 (143719492372233) box12133_15_gram120 box12133_15_gram131
theorem box12133_15_gram119_checked : box12133_15_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram119_run box12133_15_gram119_left_eq box12133_15_gram119_right_eq box12133_15_gram120_checked box12133_15_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
