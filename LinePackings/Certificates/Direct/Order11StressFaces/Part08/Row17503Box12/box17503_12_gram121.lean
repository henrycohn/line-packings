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
private theorem box17503_12_gram121_run : box17503_12_gram111_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram111_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram111_right

private def box17503_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram111_right 0 0 1 10 (25825980293135) false).map Grid.toRows)
private def box17503_12_gram121_left : Option (Grid 11) := box17503_12_gram121_leftRows.map Grid.ofRows
private theorem box17503_12_gram121_left_eq : splitChild? row17503Orientation.signs box17503_12_gram111_right 0 0 1 10 (25825980293135) false = box17503_12_gram121_left := by decide +kernel

private def box17503_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram111_right 0 0 1 10 (25825980293135) true).map Grid.toRows)
private def box17503_12_gram121_right : Option (Grid 11) := box17503_12_gram121_rightRows.map Grid.ofRows
private theorem box17503_12_gram121_right_eq : splitChild? row17503Orientation.signs box17503_12_gram111_right 0 0 1 10 (25825980293135) true = box17503_12_gram121_right := by decide +kernel

private def box17503_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram121_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_12_gram122_run0 : Option (Grid 11) := box17503_12_gram122_run0Rows.map Grid.ofRows
private theorem box17503_12_gram122_run0_eq : (box17503_12_gram121_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_12_gram122_run0 := by decide +kernel

private theorem box17503_12_gram122_run : box17503_12_gram121_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_12_gram122_run0 :=
  box17503_12_gram122_run0_eq

private def box17503_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram122_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram122_left : Option (Grid 11) := box17503_12_gram122_leftRows.map Grid.ofRows
private theorem box17503_12_gram122_left_eq : splitChild? row17503Orientation.signs box17503_12_gram122_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram122_left := by decide +kernel

private def box17503_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram122_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram122_right : Option (Grid 11) := box17503_12_gram122_rightRows.map Grid.ofRows
private theorem box17503_12_gram122_right_eq : splitChild? row17503Orientation.signs box17503_12_gram122_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram122_right := by decide +kernel

private def box17503_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram122_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_12_gram123_run0 : Option (Grid 11) := box17503_12_gram123_run0Rows.map Grid.ofRows
private theorem box17503_12_gram123_run0_eq : (box17503_12_gram122_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_12_gram123_run0 := by decide +kernel

private theorem box17503_12_gram123_run : box17503_12_gram122_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_12_gram123_run0 :=
  box17503_12_gram123_run0_eq

private def box17503_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram123_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram123_left : Option (Grid 11) := box17503_12_gram123_leftRows.map Grid.ofRows
private theorem box17503_12_gram123_left_eq : splitChild? row17503Orientation.signs box17503_12_gram123_run0 0 0 1 8 (175674654394200) false = box17503_12_gram123_left := by decide +kernel

private def box17503_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram123_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram123_right : Option (Grid 11) := box17503_12_gram123_rightRows.map Grid.ofRows
private theorem box17503_12_gram123_right_eq : splitChild? row17503Orientation.signs box17503_12_gram123_run0 0 0 1 8 (175674654394200) true = box17503_12_gram123_right := by decide +kernel

private def box17503_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram123_left.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a087708387a175a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram124_run0 : Option (Grid 11) := box17503_12_gram124_run0Rows.map Grid.ofRows
private theorem box17503_12_gram124_run0_eq : (box17503_12_gram123_left.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a087708387a175a8918487a384a1a381a0818031)) = box17503_12_gram124_run0 := by decide +kernel

private def box17503_12_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram124_run0.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a0877083))).map Grid.toRows)
private def box17503_12_gram124_run8 : Option (Grid 11) := box17503_12_gram124_run8Rows.map Grid.ofRows
private theorem box17503_12_gram124_run8_eq : (box17503_12_gram124_run0.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a0877083)) = box17503_12_gram124_run8 := by decide +kernel

private def box17503_12_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram124_run8.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a1))).map Grid.toRows)
private def box17503_12_gram124_run16 : Option (Grid 11) := box17503_12_gram124_run16Rows.map Grid.ofRows
private theorem box17503_12_gram124_run16_eq : (box17503_12_gram124_run8.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a1)) = box17503_12_gram124_run16 := by decide +kernel

private def box17503_12_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram124_run16.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980))).map Grid.toRows)
private def box17503_12_gram124_run24 : Option (Grid 11) := box17503_12_gram124_run24Rows.map Grid.ofRows
private theorem box17503_12_gram124_run24_eq : (box17503_12_gram124_run16.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980)) = box17503_12_gram124_run24 := by decide +kernel

private def box17503_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram124_run24.bind (run row17503Orientation.signs 6 0xa92121a0a9809276a28590a2))).map Grid.toRows)
private def box17503_12_gram124_run32 : Option (Grid 11) := box17503_12_gram124_run32Rows.map Grid.ofRows
private theorem box17503_12_gram124_run32_eq : (box17503_12_gram124_run24.bind (run row17503Orientation.signs 6 0xa92121a0a9809276a28590a2)) = box17503_12_gram124_run32 := by decide +kernel

private theorem box17503_12_gram124_run : box17503_12_gram123_left.bind (run row17503Orientation.signs 38 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a087708387a175a8918487a384a1a381a0818031) = box17503_12_gram124_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a087708387a175a8918487a384a1a381a0818031 box17503_12_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a0877083 box17503_12_gram124_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a1 box17503_12_gram124_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980 box17503_12_gram124_run24_eq (box17503_12_gram124_run32_eq))))

def box17503_12_gram124 : Tree 11 := .close 38 0xa92121a0a9809276a28590a2905282a172a1a2519541904121a0a980518750879276a28550a275a154a182a172a140a19781a25151a85187a087708387a175a8918487a384a1a381a0818031
private theorem box17503_12_gram124_checked : box17503_12_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram123_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram124_run (by decide +kernel)

private def box17503_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram123_right.bind (run row17503Orientation.signs 8 0x50a8a07370a170a8a041403151a8a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram125_run0 : Option (Grid 11) := box17503_12_gram125_run0Rows.map Grid.ofRows
private theorem box17503_12_gram125_run0_eq : (box17503_12_gram123_right.bind (run row17503Orientation.signs 8 0x50a8a07370a170a8a041403151a8a3814381a08184318031)) = box17503_12_gram125_run0 := by decide +kernel

private def box17503_12_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram125_run0.bind (run row17503Orientation.signs 4 0x50a8a07370a170a8))).map Grid.toRows)
private def box17503_12_gram125_run8 : Option (Grid 11) := box17503_12_gram125_run8Rows.map Grid.ofRows
private theorem box17503_12_gram125_run8_eq : (box17503_12_gram125_run0.bind (run row17503Orientation.signs 4 0x50a8a07370a170a8)) = box17503_12_gram125_run8 := by decide +kernel

private theorem box17503_12_gram125_run : box17503_12_gram123_right.bind (run row17503Orientation.signs 12 0x50a8a07370a170a8a041403151a8a3814381a08184318031) = box17503_12_gram125_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x50a8a07370a170a8a041403151a8a3814381a08184318031 box17503_12_gram125_run0_eq (box17503_12_gram125_run8_eq)

private def box17503_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram125_run8 0 0 1 10 (13398837472052) false).map Grid.toRows)
private def box17503_12_gram125_left : Option (Grid 11) := box17503_12_gram125_leftRows.map Grid.ofRows
private theorem box17503_12_gram125_left_eq : splitChild? row17503Orientation.signs box17503_12_gram125_run8 0 0 1 10 (13398837472052) false = box17503_12_gram125_left := by decide +kernel

private def box17503_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram125_run8 0 0 1 10 (13398837472052) true).map Grid.toRows)
private def box17503_12_gram125_right : Option (Grid 11) := box17503_12_gram125_rightRows.map Grid.ofRows
private theorem box17503_12_gram125_right_eq : splitChild? row17503Orientation.signs box17503_12_gram125_run8 0 0 1 10 (13398837472052) true = box17503_12_gram125_right := by decide +kernel

private def box17503_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram125_left.bind (run row17503Orientation.signs 8 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120))).map Grid.toRows)
private def box17503_12_gram126_run0 : Option (Grid 11) := box17503_12_gram126_run0Rows.map Grid.ofRows
private theorem box17503_12_gram126_run0_eq : (box17503_12_gram125_left.bind (run row17503Orientation.signs 8 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120)) = box17503_12_gram126_run0 := by decide +kernel

private def box17503_12_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram126_run0.bind (run row17503Orientation.signs 8 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a8))).map Grid.toRows)
private def box17503_12_gram126_run8 : Option (Grid 11) := box17503_12_gram126_run8Rows.map Grid.ofRows
private theorem box17503_12_gram126_run8_eq : (box17503_12_gram126_run0.bind (run row17503Orientation.signs 8 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a8)) = box17503_12_gram126_run8 := by decide +kernel

private def box17503_12_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram126_run8.bind (run row17503Orientation.signs 8 0x512021a95087927675a172a1a25121505187))).map Grid.toRows)
private def box17503_12_gram126_run16 : Option (Grid 11) := box17503_12_gram126_run16Rows.map Grid.ofRows
private theorem box17503_12_gram126_run16_eq : (box17503_12_gram126_run8.bind (run row17503Orientation.signs 8 0x512021a95087927675a172a1a25121505187)) = box17503_12_gram126_run16 := by decide +kernel

private def box17503_12_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram126_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_12_gram126_run24 : Option (Grid 11) := box17503_12_gram126_run24Rows.map Grid.ofRows
private theorem box17503_12_gram126_run24_eq : (box17503_12_gram126_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_12_gram126_run24 := by decide +kernel

private theorem box17503_12_gram126_run : box17503_12_gram125_left.bind (run row17503Orientation.signs 25 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120) = box17503_12_gram126_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120 box17503_12_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a8 box17503_12_gram126_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a95087927675a172a1a25121505187 box17503_12_gram126_run16_eq (box17503_12_gram126_run24_eq)))

def box17503_12_gram126 : Tree 11 := .close 25 0x512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120
private theorem box17503_12_gram126_checked : box17503_12_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram125_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram126_run (by decide +kernel)

private def box17503_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram125_right.bind (run row17503Orientation.signs 8 0x97a175a1512050a8a9849184a07384a170a1))).map Grid.toRows)
private def box17503_12_gram127_run0 : Option (Grid 11) := box17503_12_gram127_run0Rows.map Grid.ofRows
private theorem box17503_12_gram127_run0_eq : (box17503_12_gram125_right.bind (run row17503Orientation.signs 8 0x97a175a1512050a8a9849184a07384a170a1)) = box17503_12_gram127_run0 := by decide +kernel

private def box17503_12_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram127_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_12_gram127_run8 : Option (Grid 11) := box17503_12_gram127_run8Rows.map Grid.ofRows
private theorem box17503_12_gram127_run8_eq : (box17503_12_gram127_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_12_gram127_run8 := by decide +kernel

private theorem box17503_12_gram127_run : box17503_12_gram125_right.bind (run row17503Orientation.signs 9 0x97a175a1512050a8a9849184a07384a170a1) = box17503_12_gram127_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a175a1512050a8a9849184a07384a170a1 box17503_12_gram127_run0_eq (box17503_12_gram127_run8_eq)

private def box17503_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram127_run8 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram127_left : Option (Grid 11) := box17503_12_gram127_leftRows.map Grid.ofRows
private theorem box17503_12_gram127_left_eq : splitChild? row17503Orientation.signs box17503_12_gram127_run8 0 0 8 10 (-137670265682879) false = box17503_12_gram127_left := by decide +kernel

private def box17503_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram127_run8 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram127_right : Option (Grid 11) := box17503_12_gram127_rightRows.map Grid.ofRows
private theorem box17503_12_gram127_right_eq : splitChild? row17503Orientation.signs box17503_12_gram127_run8 0 0 8 10 (-137670265682879) true = box17503_12_gram127_right := by decide +kernel

private def box17503_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram127_left.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a187a14381a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram128_run0 : Option (Grid 11) := box17503_12_gram128_run0Rows.map Grid.ofRows
private theorem box17503_12_gram128_run0_eq : (box17503_12_gram127_left.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a187a14381a984918487a384a1a381a081)) = box17503_12_gram128_run0 := by decide +kernel

private def box17503_12_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram128_run0.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a1))).map Grid.toRows)
private def box17503_12_gram128_run8 : Option (Grid 11) := box17503_12_gram128_run8Rows.map Grid.ofRows
private theorem box17503_12_gram128_run8_eq : (box17503_12_gram128_run0.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a1)) = box17503_12_gram128_run8 := by decide +kernel

private def box17503_12_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram128_run8.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a851879276))).map Grid.toRows)
private def box17503_12_gram128_run16 : Option (Grid 11) := box17503_12_gram128_run16Rows.map Grid.ofRows
private theorem box17503_12_gram128_run16_eq : (box17503_12_gram128_run8.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a851879276)) = box17503_12_gram128_run16 := by decide +kernel

private def box17503_12_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram128_run16.bind (run row17503Orientation.signs 3 0x729692a172a1))).map Grid.toRows)
private def box17503_12_gram128_run24 : Option (Grid 11) := box17503_12_gram128_run24Rows.map Grid.ofRows
private theorem box17503_12_gram128_run24_eq : (box17503_12_gram128_run16.bind (run row17503Orientation.signs 3 0x729692a172a1)) = box17503_12_gram128_run24 := by decide +kernel

private theorem box17503_12_gram128_run : box17503_12_gram127_left.bind (run row17503Orientation.signs 27 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a187a14381a984918487a384a1a381a081) = box17503_12_gram128_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a187a14381a984918487a384a1a381a081 box17503_12_gram128_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a1 box17503_12_gram128_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x729692a172a1a25121305120321021a950a851879276 box17503_12_gram128_run16_eq (box17503_12_gram128_run24_eq)))

def box17503_12_gram128 : Tree 11 := .close 27 0x729692a172a1a25121305120321021a950a85187927675a172a1a251a041403151a8518797a187a14381a984918487a384a1a381a081
private theorem box17503_12_gram128_checked : box17503_12_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram127_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram128_run (by decide +kernel)

private def box17503_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram127_right.bind (run row17503Orientation.signs 8 0x512021a9518750879276976275a192a172a1a25121a05187a087927687a175a172a1a25151a8518787a3a381))).map Grid.toRows)
private def box17503_12_gram129_run0 : Option (Grid 11) := box17503_12_gram129_run0Rows.map Grid.ofRows
private theorem box17503_12_gram129_run0_eq : (box17503_12_gram127_right.bind (run row17503Orientation.signs 8 0x512021a9518750879276976275a192a172a1a25121a05187a087927687a175a172a1a25151a8518787a3a381)) = box17503_12_gram129_run0 := by decide +kernel

private def box17503_12_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram129_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276976275a192a172a1a25121a05187a0879276))).map Grid.toRows)
private def box17503_12_gram129_run8 : Option (Grid 11) := box17503_12_gram129_run8Rows.map Grid.ofRows
private theorem box17503_12_gram129_run8_eq : (box17503_12_gram129_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276976275a192a172a1a25121a05187a0879276)) = box17503_12_gram129_run8 := by decide +kernel

private def box17503_12_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram129_run8.bind (run row17503Orientation.signs 6 0x512021a95187508792769762))).map Grid.toRows)
private def box17503_12_gram129_run16 : Option (Grid 11) := box17503_12_gram129_run16Rows.map Grid.ofRows
private theorem box17503_12_gram129_run16_eq : (box17503_12_gram129_run8.bind (run row17503Orientation.signs 6 0x512021a95187508792769762)) = box17503_12_gram129_run16 := by decide +kernel

private theorem box17503_12_gram129_run : box17503_12_gram127_right.bind (run row17503Orientation.signs 22 0x512021a9518750879276976275a192a172a1a25121a05187a087927687a175a172a1a25151a8518787a3a381) = box17503_12_gram129_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a9518750879276976275a192a172a1a25121a05187a087927687a175a172a1a25151a8518787a3a381 box17503_12_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a9518750879276976275a192a172a1a25121a05187a0879276 box17503_12_gram129_run8_eq (box17503_12_gram129_run16_eq))

def box17503_12_gram129 : Tree 11 := .close 22 0x512021a9518750879276976275a192a172a1a25121a05187a087927687a175a172a1a25151a8518787a3a381
private theorem box17503_12_gram129_checked : box17503_12_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram129_run (by decide +kernel)

def box17503_12_gram127 : Tree 11 := .split 9 0x97a175a1512050a8a9849184a07384a170a1 8 10 (-137670265682879) box17503_12_gram128 box17503_12_gram129
private theorem box17503_12_gram127_checked : box17503_12_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram125_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram127_run box17503_12_gram127_left_eq box17503_12_gram127_right_eq box17503_12_gram128_checked box17503_12_gram129_checked

def box17503_12_gram125 : Tree 11 := .split 12 0x50a8a07370a170a8a041403151a8a3814381a08184318031 1 10 (13398837472052) box17503_12_gram126 box17503_12_gram127
private theorem box17503_12_gram125_checked : box17503_12_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram125_run box17503_12_gram125_left_eq box17503_12_gram125_right_eq box17503_12_gram126_checked box17503_12_gram127_checked

def box17503_12_gram123 : Tree 11 := .split 3 0xa04140314381 1 8 (175674654394200) box17503_12_gram124 box17503_12_gram125
private theorem box17503_12_gram123_checked : box17503_12_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram122_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram123_run box17503_12_gram123_left_eq box17503_12_gram123_right_eq box17503_12_gram124_checked box17503_12_gram125_checked

private def box17503_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram122_right.bind (run row17503Orientation.signs 5 0x75a1518375a853a8a381))).map Grid.toRows)
private def box17503_12_gram130_run0 : Option (Grid 11) := box17503_12_gram130_run0Rows.map Grid.ofRows
private theorem box17503_12_gram130_run0_eq : (box17503_12_gram122_right.bind (run row17503Orientation.signs 5 0x75a1518375a853a8a381)) = box17503_12_gram130_run0 := by decide +kernel

private theorem box17503_12_gram130_run : box17503_12_gram122_right.bind (run row17503Orientation.signs 5 0x75a1518375a853a8a381) = box17503_12_gram130_run0 :=
  box17503_12_gram130_run0_eq

private def box17503_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram130_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram130_left : Option (Grid 11) := box17503_12_gram130_leftRows.map Grid.ofRows
private theorem box17503_12_gram130_left_eq : splitChild? row17503Orientation.signs box17503_12_gram130_run0 0 0 1 8 (175674654394200) false = box17503_12_gram130_left := by decide +kernel

private def box17503_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram130_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram130_right : Option (Grid 11) := box17503_12_gram130_rightRows.map Grid.ofRows
private theorem box17503_12_gram130_right_eq : splitChild? row17503Orientation.signs box17503_12_gram130_run0 0 0 1 8 (175674654394200) true = box17503_12_gram130_right := by decide +kernel

private def box17503_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram130_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a2518731803171a851a881a7918487a3a381))).map Grid.toRows)
private def box17503_12_gram131_run0 : Option (Grid 11) := box17503_12_gram131_run0Rows.map Grid.ofRows
private theorem box17503_12_gram131_run0_eq : (box17503_12_gram130_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a2518731803171a851a881a7918487a3a381)) = box17503_12_gram131_run0 := by decide +kernel

private def box17503_12_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram131_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a251))).map Grid.toRows)
private def box17503_12_gram131_run8 : Option (Grid 11) := box17503_12_gram131_run8Rows.map Grid.ofRows
private theorem box17503_12_gram131_run8_eq : (box17503_12_gram131_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a251)) = box17503_12_gram131_run8 := by decide +kernel

private def box17503_12_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram131_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083))).map Grid.toRows)
private def box17503_12_gram131_run16 : Option (Grid 11) := box17503_12_gram131_run16Rows.map Grid.ofRows
private theorem box17503_12_gram131_run16_eq : (box17503_12_gram131_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083)) = box17503_12_gram131_run16 := by decide +kernel

private def box17503_12_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram131_run16.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a187))).map Grid.toRows)
private def box17503_12_gram131_run24 : Option (Grid 11) := box17503_12_gram131_run24Rows.map Grid.ofRows
private theorem box17503_12_gram131_run24_eq : (box17503_12_gram131_run16.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a980a187)) = box17503_12_gram131_run24 := by decide +kernel

private theorem box17503_12_gram131_run : box17503_12_gram130_left.bind (run row17503Orientation.signs 32 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a2518731803171a851a881a7918487a3a381) = box17503_12_gram131_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a2518731803171a851a881a7918487a3a381 box17503_12_gram131_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a251 box17503_12_gram131_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083 box17503_12_gram131_run16_eq (box17503_12_gram131_run24_eq)))

def box17503_12_gram131 : Tree 11 := .close 32 0x976292a172a19781a25121a0a980a1875187a0879276a2857285918471839083708387a175a184a182a197819381a2518731803171a851a881a7918487a3a381
private theorem box17503_12_gram131_checked : box17503_12_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram130_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram131_run (by decide +kernel)

private def box17503_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram130_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a0419041403151a85187918487a384a1a38143818431))).map Grid.toRows)
private def box17503_12_gram132_run0 : Option (Grid 11) := box17503_12_gram132_run0Rows.map Grid.ofRows
private theorem box17503_12_gram132_run0_eq : (box17503_12_gram130_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a0419041403151a85187918487a384a1a38143818431)) = box17503_12_gram132_run0 := by decide +kernel

private def box17503_12_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram132_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a04190414031))).map Grid.toRows)
private def box17503_12_gram132_run8 : Option (Grid 11) := box17503_12_gram132_run8Rows.map Grid.ofRows
private theorem box17503_12_gram132_run8_eq : (box17503_12_gram132_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a04190414031)) = box17503_12_gram132_run8 := by decide +kernel

private def box17503_12_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram132_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a087))).map Grid.toRows)
private def box17503_12_gram132_run16 : Option (Grid 11) := box17503_12_gram132_run16Rows.map Grid.ofRows
private theorem box17503_12_gram132_run16_eq : (box17503_12_gram132_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a087)) = box17503_12_gram132_run16 := by decide +kernel

private def box17503_12_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram132_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a98092769043))).map Grid.toRows)
private def box17503_12_gram132_run24 : Option (Grid 11) := box17503_12_gram132_run24Rows.map Grid.ofRows
private theorem box17503_12_gram132_run24_eq : (box17503_12_gram132_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a251a92121a0a98092769043)) = box17503_12_gram132_run24 := by decide +kernel

private def box17503_12_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram132_run24.bind (run row17503Orientation.signs 3 0x927697a49762))).map Grid.toRows)
private def box17503_12_gram132_run32 : Option (Grid 11) := box17503_12_gram132_run32Rows.map Grid.ofRows
private theorem box17503_12_gram132_run32_eq : (box17503_12_gram132_run24.bind (run row17503Orientation.signs 3 0x927697a49762)) = box17503_12_gram132_run32 := by decide +kernel

private theorem box17503_12_gram132_run : box17503_12_gram130_right.bind (run row17503Orientation.signs 35 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a0419041403151a85187918487a384a1a38143818431) = box17503_12_gram132_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a0419041403151a85187918487a384a1a38143818431 box17503_12_gram132_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a04190414031 box17503_12_gram132_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a087 box17503_12_gram132_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a4976292a172a1a251a92121a0a98092769043 box17503_12_gram132_run24_eq (box17503_12_gram132_run32_eq))))

def box17503_12_gram132 : Tree 11 := .close 35 0x927697a4976292a172a1a251a92121a0a9809276904372a140a197817481a25121a05187a0877083a07387a175a1a251a0419041403151a85187918487a384a1a38143818431
private theorem box17503_12_gram132_checked : box17503_12_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram130_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram132_run (by decide +kernel)

def box17503_12_gram130 : Tree 11 := .split 5 0x75a1518375a853a8a381 1 8 (175674654394200) box17503_12_gram131 box17503_12_gram132
private theorem box17503_12_gram130_checked : box17503_12_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram122_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram130_run box17503_12_gram130_left_eq box17503_12_gram130_right_eq box17503_12_gram131_checked box17503_12_gram132_checked

def box17503_12_gram122 : Tree 11 := .split 2 0x84a1a371 8 10 (-125243122861796) box17503_12_gram123 box17503_12_gram130
private theorem box17503_12_gram122_checked : box17503_12_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram121_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram122_run box17503_12_gram122_left_eq box17503_12_gram122_right_eq box17503_12_gram123_checked box17503_12_gram130_checked

private theorem box17503_12_gram133_run : box17503_12_gram121_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram121_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram121_right

private def box17503_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram121_right 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram133_left : Option (Grid 11) := box17503_12_gram133_leftRows.map Grid.ofRows
private theorem box17503_12_gram133_left_eq : splitChild? row17503Orientation.signs box17503_12_gram121_right 0 0 8 10 (-125243122861796) false = box17503_12_gram133_left := by decide +kernel

private def box17503_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram121_right 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram133_right : Option (Grid 11) := box17503_12_gram133_rightRows.map Grid.ofRows
private theorem box17503_12_gram133_right_eq : splitChild? row17503Orientation.signs box17503_12_gram121_right 0 0 8 10 (-125243122861796) true = box17503_12_gram133_right := by decide +kernel

private def box17503_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram133_left.bind (run row17503Orientation.signs 3 0x75a8a28584a1))).map Grid.toRows)
private def box17503_12_gram134_run0 : Option (Grid 11) := box17503_12_gram134_run0Rows.map Grid.ofRows
private theorem box17503_12_gram134_run0_eq : (box17503_12_gram133_left.bind (run row17503Orientation.signs 3 0x75a8a28584a1)) = box17503_12_gram134_run0 := by decide +kernel

private theorem box17503_12_gram134_run : box17503_12_gram133_left.bind (run row17503Orientation.signs 3 0x75a8a28584a1) = box17503_12_gram134_run0 :=
  box17503_12_gram134_run0_eq

private def box17503_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram134_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram134_left : Option (Grid 11) := box17503_12_gram134_leftRows.map Grid.ofRows
private theorem box17503_12_gram134_left_eq : splitChild? row17503Orientation.signs box17503_12_gram134_run0 0 0 1 8 (175674654394200) false = box17503_12_gram134_left := by decide +kernel

private def box17503_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram134_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram134_right : Option (Grid 11) := box17503_12_gram134_rightRows.map Grid.ofRows
private theorem box17503_12_gram134_right_eq : splitChild? row17503Orientation.signs box17503_12_gram134_run0 0 0 1 8 (175674654394200) true = box17503_12_gram134_right := by decide +kernel

private def box17503_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram134_left.bind (run row17503Orientation.signs 4 0xa041403143818031))).map Grid.toRows)
private def box17503_12_gram135_run0 : Option (Grid 11) := box17503_12_gram135_run0Rows.map Grid.ofRows
private theorem box17503_12_gram135_run0_eq : (box17503_12_gram134_left.bind (run row17503Orientation.signs 4 0xa041403143818031)) = box17503_12_gram135_run0 := by decide +kernel

private theorem box17503_12_gram135_run : box17503_12_gram134_left.bind (run row17503Orientation.signs 4 0xa041403143818031) = box17503_12_gram135_run0 :=
  box17503_12_gram135_run0_eq

private def box17503_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram135_run0 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram135_left : Option (Grid 11) := box17503_12_gram135_leftRows.map Grid.ofRows
private theorem box17503_12_gram135_left_eq : splitChild? row17503Orientation.signs box17503_12_gram135_run0 0 0 1 10 (38253123114217) false = box17503_12_gram135_left := by decide +kernel

private def box17503_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram135_run0 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram135_right : Option (Grid 11) := box17503_12_gram135_rightRows.map Grid.ofRows
private theorem box17503_12_gram135_right_eq : splitChild? row17503Orientation.signs box17503_12_gram135_run0 0 0 1 10 (38253123114217) true = box17503_12_gram135_right := by decide +kernel

private def box17503_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram135_left.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a1512051a850a8918487a384a1a981a381a081))).map Grid.toRows)
private def box17503_12_gram136_run0 : Option (Grid 11) := box17503_12_gram136_run0Rows.map Grid.ofRows
private theorem box17503_12_gram136_run0_eq : (box17503_12_gram135_left.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a1512051a850a8918487a384a1a981a381a081)) = box17503_12_gram136_run0 := by decide +kernel

private def box17503_12_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram136_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a15120))).map Grid.toRows)
private def box17503_12_gram136_run8 : Option (Grid 11) := box17503_12_gram136_run8Rows.map Grid.ofRows
private theorem box17503_12_gram136_run8_eq : (box17503_12_gram136_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a15120)) = box17503_12_gram136_run8 := by decide +kernel

private def box17503_12_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram136_run8.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a1))).map Grid.toRows)
private def box17503_12_gram136_run16 : Option (Grid 11) := box17503_12_gram136_run16Rows.map Grid.ofRows
private theorem box17503_12_gram136_run16_eq : (box17503_12_gram136_run8.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a1)) = box17503_12_gram136_run16 := by decide +kernel

private def box17503_12_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram136_run16.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a251))).map Grid.toRows)
private def box17503_12_gram136_run24 : Option (Grid 11) := box17503_12_gram136_run24Rows.map Grid.ofRows
private theorem box17503_12_gram136_run24_eq : (box17503_12_gram136_run16.bind (run row17503Orientation.signs 8 0xa941a92121a0927691a2976292a172a1a251)) = box17503_12_gram136_run24 := by decide +kernel

private def box17503_12_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram136_run24.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_12_gram136_run32 : Option (Grid 11) := box17503_12_gram136_run32Rows.map Grid.ofRows
private theorem box17503_12_gram136_run32_eq : (box17503_12_gram136_run24.bind (run row17503Orientation.signs 1 0xa941)) = box17503_12_gram136_run32 := by decide +kernel

private theorem box17503_12_gram136_run : box17503_12_gram135_left.bind (run row17503Orientation.signs 33 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a1512051a850a8918487a384a1a981a381a081) = box17503_12_gram136_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a1512051a850a8918487a384a1a981a381a081 box17503_12_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a15120 box17503_12_gram136_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a1 box17503_12_gram136_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a92121a0927691a2976292a172a1a251 box17503_12_gram136_run24_eq (box17503_12_gram136_run32_eq))))

def box17503_12_gram136 : Tree 11 := .close 33 0xa941a92121a0927691a2976292a172a1a25121a0927672a1a25121a05187a07375a19781a25151a85187708387a175a1512051a850a8918487a384a1a981a381a081
private theorem box17503_12_gram136_checked : box17503_12_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram135_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram136_run (by decide +kernel)

private theorem box17503_12_gram137_run : box17503_12_gram135_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram135_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram135_right

private def box17503_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram135_right 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram137_left : Option (Grid 11) := box17503_12_gram137_leftRows.map Grid.ofRows
private theorem box17503_12_gram137_left_eq : splitChild? row17503Orientation.signs box17503_12_gram135_right 0 0 8 10 (-137670265682879) false = box17503_12_gram137_left := by decide +kernel

private def box17503_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram135_right 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram137_right : Option (Grid 11) := box17503_12_gram137_rightRows.map Grid.ofRows
private theorem box17503_12_gram137_right_eq : splitChild? row17503Orientation.signs box17503_12_gram135_right 0 0 8 10 (-137670265682879) true = box17503_12_gram137_right := by decide +kernel

private def box17503_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram137_left.bind (run row17503Orientation.signs 8 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a187a153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram138_run0 : Option (Grid 11) := box17503_12_gram138_run0Rows.map Grid.ofRows
private theorem box17503_12_gram138_run0_eq : (box17503_12_gram137_left.bind (run row17503Orientation.signs 8 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a187a153a8a984918487a384a1a381a081)) = box17503_12_gram138_run0 := by decide +kernel

private def box17503_12_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram138_run0.bind (run row17503Orientation.signs 8 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a1))).map Grid.toRows)
private def box17503_12_gram138_run8 : Option (Grid 11) := box17503_12_gram138_run8Rows.map Grid.ofRows
private theorem box17503_12_gram138_run8_eq : (box17503_12_gram138_run0.bind (run row17503Orientation.signs 8 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a1)) = box17503_12_gram138_run8 := by decide +kernel

private def box17503_12_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram138_run8.bind (run row17503Orientation.signs 8 0x729697a492a172a1a251a92121a021a99276a285725182a021a0))).map Grid.toRows)
private def box17503_12_gram138_run16 : Option (Grid 11) := box17503_12_gram138_run16Rows.map Grid.ofRows
private theorem box17503_12_gram138_run16_eq : (box17503_12_gram138_run8.bind (run row17503Orientation.signs 8 0x729697a492a172a1a251a92121a021a99276a285725182a021a0)) = box17503_12_gram138_run16 := by decide +kernel

private def box17503_12_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram138_run16.bind (run row17503Orientation.signs 5 0x729697a492a172a1a251))).map Grid.toRows)
private def box17503_12_gram138_run24 : Option (Grid 11) := box17503_12_gram138_run24Rows.map Grid.ofRows
private theorem box17503_12_gram138_run24_eq : (box17503_12_gram138_run16.bind (run row17503Orientation.signs 5 0x729697a492a172a1a251)) = box17503_12_gram138_run24 := by decide +kernel

private theorem box17503_12_gram138_run : box17503_12_gram137_left.bind (run row17503Orientation.signs 29 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a187a153a8a984918487a384a1a381a081) = box17503_12_gram138_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a187a153a8a984918487a384a1a381a081 box17503_12_gram138_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a1 box17503_12_gram138_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x729697a492a172a1a251a92121a021a99276a285725182a021a0 box17503_12_gram138_run16_eq (box17503_12_gram138_run24_eq)))

def box17503_12_gram138 : Tree 11 := .close 29 0x729697a492a172a1a251a92121a021a99276a285725182a021a0518775a174a17481a25151a8518397a187a153a8a984918487a384a1a381a081
private theorem box17503_12_gram138_checked : box17503_12_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram137_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram138_run (by decide +kernel)

private def box17503_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram137_right.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1512050a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram139_run0 : Option (Grid 11) := box17503_12_gram139_run0Rows.map Grid.ofRows
private theorem box17503_12_gram139_run0_eq : (box17503_12_gram137_right.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1512050a8a984918487a384a1a381a081)) = box17503_12_gram139_run0 := by decide +kernel

private def box17503_12_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram139_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1))).map Grid.toRows)
private def box17503_12_gram139_run8 : Option (Grid 11) := box17503_12_gram139_run8Rows.map Grid.ofRows
private theorem box17503_12_gram139_run8_eq : (box17503_12_gram139_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1)) = box17503_12_gram139_run8 := by decide +kernel

private def box17503_12_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram139_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a1))).map Grid.toRows)
private def box17503_12_gram139_run16 : Option (Grid 11) := box17503_12_gram139_run16Rows.map Grid.ofRows
private theorem box17503_12_gram139_run16_eq : (box17503_12_gram139_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a1)) = box17503_12_gram139_run16 := by decide +kernel

private def box17503_12_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram139_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2))).map Grid.toRows)
private def box17503_12_gram139_run24 : Option (Grid 11) := box17503_12_gram139_run24Rows.map Grid.ofRows
private theorem box17503_12_gram139_run24_eq : (box17503_12_gram139_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2)) = box17503_12_gram139_run24 := by decide +kernel

private def box17503_12_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram139_run24.bind (run row17503Orientation.signs 7 0x943292a142a19381a25142514321))).map Grid.toRows)
private def box17503_12_gram139_run32 : Option (Grid 11) := box17503_12_gram139_run32Rows.map Grid.ofRows
private theorem box17503_12_gram139_run32_eq : (box17503_12_gram139_run24.bind (run row17503Orientation.signs 7 0x943292a142a19381a25142514321)) = box17503_12_gram139_run32 := by decide +kernel

private theorem box17503_12_gram139_run : box17503_12_gram137_right.bind (run row17503Orientation.signs 39 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1512050a8a984918487a384a1a381a081) = box17503_12_gram139_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1512050a8a984918487a384a1a381a081 box17503_12_gram139_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1 box17503_12_gram139_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a1 box17503_12_gram139_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2 box17503_12_gram139_run24_eq (box17503_12_gram139_run32_eq))))

def box17503_12_gram139 : Tree 11 := .close 39 0x943292a142a19381a2514251432142a021a0321021a942989276a28591a2a251725182a021a05187927682a575a154a172a19781a25151a8a087708387a1512050a8a984918487a384a1a381a081
private theorem box17503_12_gram139_checked : box17503_12_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram137_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram139_run (by decide +kernel)

def box17503_12_gram137 : Tree 11 := .split 0 0x0 8 10 (-137670265682879) box17503_12_gram138 box17503_12_gram139
private theorem box17503_12_gram137_checked : box17503_12_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram135_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram137_run box17503_12_gram137_left_eq box17503_12_gram137_right_eq box17503_12_gram138_checked box17503_12_gram139_checked

def box17503_12_gram135 : Tree 11 := .split 4 0xa041403143818031 1 10 (38253123114217) box17503_12_gram136 box17503_12_gram137
private theorem box17503_12_gram135_checked : box17503_12_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram134_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram135_run box17503_12_gram135_left_eq box17503_12_gram135_right_eq box17503_12_gram136_checked box17503_12_gram137_checked

private def box17503_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram134_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031))).map Grid.toRows)
private def box17503_12_gram140_run0 : Option (Grid 11) := box17503_12_gram140_run0Rows.map Grid.ofRows
private theorem box17503_12_gram140_run0_eq : (box17503_12_gram134_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031)) = box17503_12_gram140_run0 := by decide +kernel

private theorem box17503_12_gram140_run : box17503_12_gram134_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031) = box17503_12_gram140_run0 :=
  box17503_12_gram140_run0_eq

private def box17503_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram140_run0 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram140_left : Option (Grid 11) := box17503_12_gram140_leftRows.map Grid.ofRows
private theorem box17503_12_gram140_left_eq : splitChild? row17503Orientation.signs box17503_12_gram140_run0 0 0 1 10 (38253123114217) false = box17503_12_gram140_left := by decide +kernel

private def box17503_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram140_run0 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram140_right : Option (Grid 11) := box17503_12_gram140_rightRows.map Grid.ofRows
private theorem box17503_12_gram140_right_eq : splitChild? row17503Orientation.signs box17503_12_gram140_run0 0 0 1 10 (38253123114217) true = box17503_12_gram140_right := by decide +kernel

private def box17503_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram140_left.bind (run row17503Orientation.signs 7 0xa041403197a14381a984918484a1))).map Grid.toRows)
private def box17503_12_gram141_run0 : Option (Grid 11) := box17503_12_gram141_run0Rows.map Grid.ofRows
private theorem box17503_12_gram141_run0_eq : (box17503_12_gram140_left.bind (run row17503Orientation.signs 7 0xa041403197a14381a984918484a1)) = box17503_12_gram141_run0 := by decide +kernel

private theorem box17503_12_gram141_run : box17503_12_gram140_left.bind (run row17503Orientation.signs 7 0xa041403197a14381a984918484a1) = box17503_12_gram141_run0 :=
  box17503_12_gram141_run0_eq

private def box17503_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram141_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram141_left : Option (Grid 11) := box17503_12_gram141_leftRows.map Grid.ofRows
private theorem box17503_12_gram141_left_eq : splitChild? row17503Orientation.signs box17503_12_gram141_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram141_left := by decide +kernel

private def box17503_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram141_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram141_right : Option (Grid 11) := box17503_12_gram141_rightRows.map Grid.ofRows
private theorem box17503_12_gram141_right_eq : splitChild? row17503Orientation.signs box17503_12_gram141_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram141_right := by decide +kernel

private def box17503_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram141_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1a25151a897a1512050a8a98484a1a081))).map Grid.toRows)
private def box17503_12_gram142_run0 : Option (Grid 11) := box17503_12_gram142_run0Rows.map Grid.ofRows
private theorem box17503_12_gram142_run0_eq : (box17503_12_gram141_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1a25151a897a1512050a8a98484a1a081)) = box17503_12_gram142_run0 := by decide +kernel

private def box17503_12_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram142_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1))).map Grid.toRows)
private def box17503_12_gram142_run8 : Option (Grid 11) := box17503_12_gram142_run8Rows.map Grid.ofRows
private theorem box17503_12_gram142_run8_eq : (box17503_12_gram142_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1)) = box17503_12_gram142_run8 := by decide +kernel

private def box17503_12_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram142_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a251823121a0))).map Grid.toRows)
private def box17503_12_gram142_run16 : Option (Grid 11) := box17503_12_gram142_run16Rows.map Grid.ofRows
private theorem box17503_12_gram142_run16_eq : (box17503_12_gram142_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a251823121a0)) = box17503_12_gram142_run16 := by decide +kernel

private theorem box17503_12_gram142_run : box17503_12_gram141_left.bind (run row17503Orientation.signs 23 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1a25151a897a1512050a8a98484a1a081) = box17503_12_gram142_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1a25151a897a1512050a8a98484a1a081 box17503_12_gram142_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1 box17503_12_gram142_run8_eq (box17503_12_gram142_run16_eq))

def box17503_12_gram142 : Tree 11 := .close 23 0x21a77296a28592a1a251823121a05120321021a99276a251725121a075a1a25151a897a1512050a8a98484a1a081
private theorem box17503_12_gram142_checked : box17503_12_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram141_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram142_run (by decide +kernel)

private def box17503_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram141_right.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1a25121a087a575a1a25151a8512050a8))).map Grid.toRows)
private def box17503_12_gram143_run0 : Option (Grid 11) := box17503_12_gram143_run0Rows.map Grid.ofRows
private theorem box17503_12_gram143_run0_eq : (box17503_12_gram141_right.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1a25121a087a575a1a25151a8512050a8)) = box17503_12_gram143_run0 := by decide +kernel

private def box17503_12_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram143_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1))).map Grid.toRows)
private def box17503_12_gram143_run8 : Option (Grid 11) := box17503_12_gram143_run8Rows.map Grid.ofRows
private theorem box17503_12_gram143_run8_eq : (box17503_12_gram143_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1)) = box17503_12_gram143_run8 := by decide +kernel

private def box17503_12_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram143_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a09276a28591a2a2517251))).map Grid.toRows)
private def box17503_12_gram143_run16 : Option (Grid 11) := box17503_12_gram143_run16Rows.map Grid.ofRows
private theorem box17503_12_gram143_run16_eq : (box17503_12_gram143_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a09276a28591a2a2517251)) = box17503_12_gram143_run16 := by decide +kernel

private def box17503_12_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram143_run16.bind (run row17503Orientation.signs 3 0x91a491a2a251))).map Grid.toRows)
private def box17503_12_gram143_run24 : Option (Grid 11) := box17503_12_gram143_run24Rows.map Grid.ofRows
private theorem box17503_12_gram143_run24_eq : (box17503_12_gram143_run16.bind (run row17503Orientation.signs 3 0x91a491a2a251)) = box17503_12_gram143_run24 := by decide +kernel

private theorem box17503_12_gram143_run : box17503_12_gram141_right.bind (run row17503Orientation.signs 27 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1a25121a087a575a1a25151a8512050a8) = box17503_12_gram143_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1a25121a087a575a1a25151a8512050a8 box17503_12_gram143_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1 box17503_12_gram143_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x91a491a2a251a941a92121a09276a28591a2a2517251 box17503_12_gram143_run16_eq (box17503_12_gram143_run24_eq)))

def box17503_12_gram143 : Tree 11 := .close 27 0x91a491a2a251a941a92121a09276a28591a2a251725182a021a09276a251725121a0518787a1a25121a087a575a1a25151a8512050a8
private theorem box17503_12_gram143_checked : box17503_12_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram141_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram143_run (by decide +kernel)

def box17503_12_gram141 : Tree 11 := .split 7 0xa041403197a14381a984918484a1 8 10 (-137670265682879) box17503_12_gram142 box17503_12_gram143
private theorem box17503_12_gram141_checked : box17503_12_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram140_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram141_run box17503_12_gram141_left_eq box17503_12_gram141_right_eq box17503_12_gram142_checked box17503_12_gram143_checked

private def box17503_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram140_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081))).map Grid.toRows)
private def box17503_12_gram144_run0 : Option (Grid 11) := box17503_12_gram144_run0Rows.map Grid.ofRows
private theorem box17503_12_gram144_run0_eq : (box17503_12_gram140_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081)) = box17503_12_gram144_run0 := by decide +kernel

private theorem box17503_12_gram144_run : box17503_12_gram140_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081) = box17503_12_gram144_run0 :=
  box17503_12_gram144_run0_eq

private def box17503_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram144_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram144_left : Option (Grid 11) := box17503_12_gram144_leftRows.map Grid.ofRows
private theorem box17503_12_gram144_left_eq : splitChild? row17503Orientation.signs box17503_12_gram144_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram144_left := by decide +kernel

private def box17503_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram144_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram144_right : Option (Grid 11) := box17503_12_gram144_rightRows.map Grid.ofRows
private theorem box17503_12_gram144_right_eq : splitChild? row17503Orientation.signs box17503_12_gram144_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram144_right := by decide +kernel

private def box17503_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram144_left.bind (run row17503Orientation.signs 4 0x512050a8a285a984))).map Grid.toRows)
private def box17503_12_gram145_run0 : Option (Grid 11) := box17503_12_gram145_run0Rows.map Grid.ofRows
private theorem box17503_12_gram145_run0_eq : (box17503_12_gram144_left.bind (run row17503Orientation.signs 4 0x512050a8a285a984)) = box17503_12_gram145_run0 := by decide +kernel

private theorem box17503_12_gram145_run : box17503_12_gram144_left.bind (run row17503Orientation.signs 4 0x512050a8a285a984) = box17503_12_gram145_run0 :=
  box17503_12_gram145_run0_eq

private def box17503_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram145_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram145_left : Option (Grid 11) := box17503_12_gram145_leftRows.map Grid.ofRows
private theorem box17503_12_gram145_left_eq : splitChild? row17503Orientation.signs box17503_12_gram145_run0 0 0 1 8 (187740317091245) false = box17503_12_gram145_left := by decide +kernel

private def box17503_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram145_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram145_right : Option (Grid 11) := box17503_12_gram145_rightRows.map Grid.ofRows
private theorem box17503_12_gram145_right_eq : splitChild? row17503Orientation.signs box17503_12_gram145_run0 0 0 1 8 (187740317091245) true = box17503_12_gram145_right := by decide +kernel

private def box17503_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram145_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a890a1a0818031))).map Grid.toRows)
private def box17503_12_gram146_run0 : Option (Grid 11) := box17503_12_gram146_run0Rows.map Grid.ofRows
private theorem box17503_12_gram146_run0_eq : (box17503_12_gram145_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a890a1a0818031)) = box17503_12_gram146_run0 := by decide +kernel

private def box17503_12_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram146_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_12_gram146_run8 : Option (Grid 11) := box17503_12_gram146_run8Rows.map Grid.ofRows
private theorem box17503_12_gram146_run8_eq : (box17503_12_gram146_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_12_gram146_run8 := by decide +kernel

private theorem box17503_12_gram146_run : box17503_12_gram145_left.bind (run row17503Orientation.signs 12 0xa21021a9927697a172a1a25121a0a98051a890a1a0818031) = box17503_12_gram146_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a25121a0a98051a890a1a0818031 box17503_12_gram146_run0_eq (box17503_12_gram146_run8_eq)

def box17503_12_gram146 : Tree 11 := .close 12 0xa21021a9927697a172a1a25121a0a98051a890a1a0818031
private theorem box17503_12_gram146_checked : box17503_12_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram145_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram146_run (by decide +kernel)

private def box17503_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram145_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a0818431))).map Grid.toRows)
private def box17503_12_gram147_run0 : Option (Grid 11) := box17503_12_gram147_run0Rows.map Grid.ofRows
private theorem box17503_12_gram147_run0_eq : (box17503_12_gram145_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a0818431)) = box17503_12_gram147_run0 := by decide +kernel

private def box17503_12_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram147_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_12_gram147_run8 : Option (Grid 11) := box17503_12_gram147_run8Rows.map Grid.ofRows
private theorem box17503_12_gram147_run8_eq : (box17503_12_gram147_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120)) = box17503_12_gram147_run8 := by decide +kernel

private theorem box17503_12_gram147_run : box17503_12_gram145_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a0818431) = box17503_12_gram147_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a0818431 box17503_12_gram147_run0_eq (box17503_12_gram147_run8_eq)

def box17503_12_gram147 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a0818431
private theorem box17503_12_gram147_checked : box17503_12_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram147_run (by decide +kernel)

def box17503_12_gram145 : Tree 11 := .split 4 0x512050a8a285a984 1 8 (187740317091245) box17503_12_gram146 box17503_12_gram147
private theorem box17503_12_gram145_checked : box17503_12_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram144_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram145_run box17503_12_gram145_left_eq box17503_12_gram145_right_eq box17503_12_gram146_checked box17503_12_gram147_checked

private def box17503_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram144_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_12_gram148_run0 : Option (Grid 11) := box17503_12_gram148_run0Rows.map Grid.ofRows
private theorem box17503_12_gram148_run0_eq : (box17503_12_gram144_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_12_gram148_run0 := by decide +kernel

private theorem box17503_12_gram148_run : box17503_12_gram144_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_12_gram148_run0 :=
  box17503_12_gram148_run0_eq

private def box17503_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram148_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram148_left : Option (Grid 11) := box17503_12_gram148_leftRows.map Grid.ofRows
private theorem box17503_12_gram148_left_eq : splitChild? row17503Orientation.signs box17503_12_gram148_run0 0 0 1 8 (187740317091245) false = box17503_12_gram148_left := by decide +kernel

private def box17503_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram148_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram148_right : Option (Grid 11) := box17503_12_gram148_rightRows.map Grid.ofRows
private theorem box17503_12_gram148_right_eq : splitChild? row17503Orientation.signs box17503_12_gram148_run0 0 0 1 8 (187740317091245) true = box17503_12_gram148_right := by decide +kernel

private def box17503_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram148_left.bind (run row17503Orientation.signs 8 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a850a8904384a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram149_run0 : Option (Grid 11) := box17503_12_gram149_run0Rows.map Grid.ofRows
private theorem box17503_12_gram149_run0_eq : (box17503_12_gram148_left.bind (run row17503Orientation.signs 8 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a850a8904384a190a140a1a981a0818031)) = box17503_12_gram149_run0 := by decide +kernel

private def box17503_12_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram149_run0.bind (run row17503Orientation.signs 8 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a8))).map Grid.toRows)
private def box17503_12_gram149_run8 : Option (Grid 11) := box17503_12_gram149_run8Rows.map Grid.ofRows
private theorem box17503_12_gram149_run8_eq : (box17503_12_gram149_run0.bind (run row17503Orientation.signs 8 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a8)) = box17503_12_gram149_run8 := by decide +kernel

private def box17503_12_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram149_run8.bind (run row17503Orientation.signs 8 0xa092a94292a142a1a251425121a0a9804298927682a590849043))).map Grid.toRows)
private def box17503_12_gram149_run16 : Option (Grid 11) := box17503_12_gram149_run16Rows.map Grid.ofRows
private theorem box17503_12_gram149_run16_eq : (box17503_12_gram149_run8.bind (run row17503Orientation.signs 8 0xa092a94292a142a1a251425121a0a9804298927682a590849043)) = box17503_12_gram149_run16 := by decide +kernel

private def box17503_12_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram149_run16.bind (run row17503Orientation.signs 5 0xa092a94292a142a1a251))).map Grid.toRows)
private def box17503_12_gram149_run24 : Option (Grid 11) := box17503_12_gram149_run24Rows.map Grid.ofRows
private theorem box17503_12_gram149_run24_eq : (box17503_12_gram149_run16.bind (run row17503Orientation.signs 5 0xa092a94292a142a1a251)) = box17503_12_gram149_run24 := by decide +kernel

private theorem box17503_12_gram149_run : box17503_12_gram148_left.bind (run row17503Orientation.signs 29 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a850a8904384a190a140a1a981a0818031) = box17503_12_gram149_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a850a8904384a190a140a1a981a0818031 box17503_12_gram149_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a8 box17503_12_gram149_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa092a94292a142a1a251425121a0a9804298927682a590849043 box17503_12_gram149_run16_eq (box17503_12_gram149_run24_eq)))

def box17503_12_gram149 : Tree 11 := .close 29 0xa092a94292a142a1a251425121a0a9804298927682a59084904397a154a172a14381a251a980215051a850a8904384a190a140a1a981a0818031
private theorem box17503_12_gram149_checked : box17503_12_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram148_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram149_run (by decide +kernel)

private def box17503_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram148_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89184908484a1a081408184318031))).map Grid.toRows)
private def box17503_12_gram150_run0 : Option (Grid 11) := box17503_12_gram150_run0Rows.map Grid.ofRows
private theorem box17503_12_gram150_run0_eq : (box17503_12_gram148_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89184908484a1a081408184318031)) = box17503_12_gram150_run0 := by decide +kernel

private def box17503_12_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram150_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a980))).map Grid.toRows)
private def box17503_12_gram150_run8 : Option (Grid 11) := box17503_12_gram150_run8Rows.map Grid.ofRows
private theorem box17503_12_gram150_run8_eq : (box17503_12_gram150_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a980)) = box17503_12_gram150_run8 := by decide +kernel

private def box17503_12_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram150_run8.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_12_gram150_run16 : Option (Grid 11) := box17503_12_gram150_run16Rows.map Grid.ofRows
private theorem box17503_12_gram150_run16_eq : (box17503_12_gram150_run8.bind (run row17503Orientation.signs 1 0x5120)) = box17503_12_gram150_run16 := by decide +kernel

private theorem box17503_12_gram150_run : box17503_12_gram148_right.bind (run row17503Orientation.signs 17 0x512021a950a8927697a172a1a25121a0a98051a89184908484a1a081408184318031) = box17503_12_gram150_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x512021a950a8927697a172a1a25121a0a98051a89184908484a1a081408184318031 box17503_12_gram150_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a950a8927697a172a1a25121a0a980 box17503_12_gram150_run8_eq (box17503_12_gram150_run16_eq))

def box17503_12_gram150 : Tree 11 := .close 17 0x512021a950a8927697a172a1a25121a0a98051a89184908484a1a081408184318031
private theorem box17503_12_gram150_checked : box17503_12_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram148_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram150_run (by decide +kernel)

def box17503_12_gram148 : Tree 11 := .split 2 0x512050a8 1 8 (187740317091245) box17503_12_gram149 box17503_12_gram150
private theorem box17503_12_gram148_checked : box17503_12_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram144_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram148_run box17503_12_gram148_left_eq box17503_12_gram148_right_eq box17503_12_gram149_checked box17503_12_gram150_checked

def box17503_12_gram144 : Tree 11 := .split 8 0xa041403143819041918484a140a1a081 8 10 (-137670265682879) box17503_12_gram145 box17503_12_gram148
private theorem box17503_12_gram144_checked : box17503_12_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram140_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram144_run box17503_12_gram144_left_eq box17503_12_gram144_right_eq box17503_12_gram145_checked box17503_12_gram148_checked

def box17503_12_gram140 : Tree 11 := .split 5 0x40314381a08184318031 1 10 (38253123114217) box17503_12_gram141 box17503_12_gram144
private theorem box17503_12_gram140_checked : box17503_12_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram140_run box17503_12_gram140_left_eq box17503_12_gram140_right_eq box17503_12_gram141_checked box17503_12_gram144_checked

def box17503_12_gram134 : Tree 11 := .split 3 0x75a8a28584a1 1 8 (175674654394200) box17503_12_gram135 box17503_12_gram140
private theorem box17503_12_gram134_checked : box17503_12_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram133_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram134_run box17503_12_gram134_left_eq box17503_12_gram134_right_eq box17503_12_gram135_checked box17503_12_gram140_checked

private theorem box17503_12_gram151_run : box17503_12_gram133_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram133_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram133_right

private def box17503_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram133_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram151_left : Option (Grid 11) := box17503_12_gram151_leftRows.map Grid.ofRows
private theorem box17503_12_gram151_left_eq : splitChild? row17503Orientation.signs box17503_12_gram133_right 0 0 1 8 (175674654394200) false = box17503_12_gram151_left := by decide +kernel

private def box17503_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram133_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram151_right : Option (Grid 11) := box17503_12_gram151_rightRows.map Grid.ofRows
private theorem box17503_12_gram151_right_eq : splitChild? row17503Orientation.signs box17503_12_gram133_right 0 0 1 8 (175674654394200) true = box17503_12_gram151_right := by decide +kernel

private def box17503_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram151_left.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1a08175a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_12_gram152_run0 : Option (Grid 11) := box17503_12_gram152_run0Rows.map Grid.ofRows
private theorem box17503_12_gram152_run0_eq : (box17503_12_gram151_left.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1a08175a8918487a3a08384a1a3818031)) = box17503_12_gram152_run0 := by decide +kernel

private def box17503_12_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram152_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1))).map Grid.toRows)
private def box17503_12_gram152_run8 : Option (Grid 11) := box17503_12_gram152_run8Rows.map Grid.ofRows
private theorem box17503_12_gram152_run8_eq : (box17503_12_gram152_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1)) = box17503_12_gram152_run8 := by decide +kernel

private def box17503_12_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram152_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a98051879276a285728575a19781))).map Grid.toRows)
private def box17503_12_gram152_run16 : Option (Grid 11) := box17503_12_gram152_run16Rows.map Grid.ofRows
private theorem box17503_12_gram152_run16_eq : (box17503_12_gram152_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a98051879276a285728575a19781)) = box17503_12_gram152_run16 := by decide +kernel

private def box17503_12_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram152_run16.bind (run row17503Orientation.signs 4 0x91a491a2a251a921))).map Grid.toRows)
private def box17503_12_gram152_run24 : Option (Grid 11) := box17503_12_gram152_run24Rows.map Grid.ofRows
private theorem box17503_12_gram152_run24_eq : (box17503_12_gram152_run16.bind (run row17503Orientation.signs 4 0x91a491a2a251a921)) = box17503_12_gram152_run24 := by decide +kernel

private theorem box17503_12_gram152_run : box17503_12_gram151_left.bind (run row17503Orientation.signs 28 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1a08175a8918487a3a08384a1a3818031) = box17503_12_gram152_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1a08175a8918487a3a08384a1a3818031 box17503_12_gram152_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1 box17503_12_gram152_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a491a2a251a92121a0a98051879276a285728575a19781 box17503_12_gram152_run16_eq (box17503_12_gram152_run24_eq)))

def box17503_12_gram152 : Tree 11 := .close 28 0x91a491a2a251a92121a0a98051879276a285728575a1978182a0a25151a85187a0875183708387a1a08175a8918487a3a08384a1a3818031
private theorem box17503_12_gram152_checked : box17503_12_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram152_run (by decide +kernel)

private def box17503_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram151_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_12_gram153_run0 : Option (Grid 11) := box17503_12_gram153_run0Rows.map Grid.ofRows
private theorem box17503_12_gram153_run0_eq : (box17503_12_gram151_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_12_gram153_run0 := by decide +kernel

private theorem box17503_12_gram153_run : box17503_12_gram151_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_12_gram153_run0 :=
  box17503_12_gram153_run0_eq

private def box17503_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram153_run0 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram153_left : Option (Grid 11) := box17503_12_gram153_leftRows.map Grid.ofRows
private theorem box17503_12_gram153_left_eq : splitChild? row17503Orientation.signs box17503_12_gram153_run0 0 0 1 10 (38253123114217) false = box17503_12_gram153_left := by decide +kernel

private def box17503_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram153_run0 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram153_right : Option (Grid 11) := box17503_12_gram153_rightRows.map Grid.ofRows
private theorem box17503_12_gram153_right_eq : splitChild? row17503Orientation.signs box17503_12_gram153_run0 0 0 1 10 (38253123114217) true = box17503_12_gram153_right := by decide +kernel

private def box17503_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram153_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a0875183708387a1438153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram154_run0 : Option (Grid 11) := box17503_12_gram154_run0Rows.map Grid.ofRows
private theorem box17503_12_gram154_run0_eq : (box17503_12_gram153_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a0875183708387a1438153a8918487a384a1a381a081)) = box17503_12_gram154_run0 := by decide +kernel

private def box17503_12_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram154_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a08751837083))).map Grid.toRows)
private def box17503_12_gram154_run8 : Option (Grid 11) := box17503_12_gram154_run8Rows.map Grid.ofRows
private theorem box17503_12_gram154_run8_eq : (box17503_12_gram154_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a08751837083)) = box17503_12_gram154_run8 := by decide +kernel

private def box17503_12_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram154_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a1))).map Grid.toRows)
private def box17503_12_gram154_run16 : Option (Grid 11) := box17503_12_gram154_run16Rows.map Grid.ofRows
private theorem box17503_12_gram154_run16_eq : (box17503_12_gram154_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a1)) = box17503_12_gram154_run16 := by decide +kernel

private def box17503_12_gram154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram154_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980))).map Grid.toRows)
private def box17503_12_gram154_run24 : Option (Grid 11) := box17503_12_gram154_run24Rows.map Grid.ofRows
private theorem box17503_12_gram154_run24_eq : (box17503_12_gram154_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980)) = box17503_12_gram154_run24 := by decide +kernel

private def box17503_12_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram154_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a251))).map Grid.toRows)
private def box17503_12_gram154_run32 : Option (Grid 11) := box17503_12_gram154_run32Rows.map Grid.ofRows
private theorem box17503_12_gram154_run32_eq : (box17503_12_gram154_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a19781a251a94121a091a2a251)) = box17503_12_gram154_run32 := by decide +kernel

private def box17503_12_gram154_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram154_run32.bind (run row17503Orientation.signs 5 0xa21021a99276a9749762))).map Grid.toRows)
private def box17503_12_gram154_run40 : Option (Grid 11) := box17503_12_gram154_run40Rows.map Grid.ofRows
private theorem box17503_12_gram154_run40_eq : (box17503_12_gram154_run32.bind (run row17503Orientation.signs 5 0xa21021a99276a9749762)) = box17503_12_gram154_run40 := by decide +kernel

private theorem box17503_12_gram154_run : box17503_12_gram153_left.bind (run row17503Orientation.signs 45 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a0875183708387a1438153a8918487a384a1a381a081) = box17503_12_gram154_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a0875183708387a1438153a8918487a384a1a381a081 box17503_12_gram154_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a08751837083 box17503_12_gram154_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a1 box17503_12_gram154_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980 box17503_12_gram154_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a974976292a172a19781a251a94121a091a2a251 box17503_12_gram154_run32_eq (box17503_12_gram154_run40_eq)))))

def box17503_12_gram154 : Tree 11 := .close 45 0xa21021a99276a974976292a172a19781a251a94121a091a2a25121a0927674a17451a251725121a0a980518775a154a1a25190415187904375a140a19781a041403151a8a0875183708387a1438153a8918487a384a1a381a081
private theorem box17503_12_gram154_checked : box17503_12_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram154_run (by decide +kernel)

private def box17503_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram153_right.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_12_gram155_run0 : Option (Grid 11) := box17503_12_gram155_run0Rows.map Grid.ofRows
private theorem box17503_12_gram155_run0_eq : (box17503_12_gram153_right.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_12_gram155_run0 := by decide +kernel

private theorem box17503_12_gram155_run : box17503_12_gram153_right.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_12_gram155_run0 :=
  box17503_12_gram155_run0_eq

private def box17503_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram155_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram155_left : Option (Grid 11) := box17503_12_gram155_leftRows.map Grid.ofRows
private theorem box17503_12_gram155_left_eq : splitChild? row17503Orientation.signs box17503_12_gram155_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram155_left := by decide +kernel

private def box17503_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram155_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram155_right : Option (Grid 11) := box17503_12_gram155_rightRows.map Grid.ofRows
private theorem box17503_12_gram155_right_eq : splitChild? row17503Orientation.signs box17503_12_gram155_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram155_right := by decide +kernel

private def box17503_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram155_left.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_12_gram156_run0 : Option (Grid 11) := box17503_12_gram156_run0Rows.map Grid.ofRows
private theorem box17503_12_gram156_run0_eq : (box17503_12_gram155_left.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381)) = box17503_12_gram156_run0 := by decide +kernel

private theorem box17503_12_gram156_run : box17503_12_gram155_left.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381) = box17503_12_gram156_run0 :=
  box17503_12_gram156_run0_eq

private def box17503_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram156_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram156_left : Option (Grid 11) := box17503_12_gram156_leftRows.map Grid.ofRows
private theorem box17503_12_gram156_left_eq : splitChild? row17503Orientation.signs box17503_12_gram156_run0 0 0 1 8 (187740317091245) false = box17503_12_gram156_left := by decide +kernel

private def box17503_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram156_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram156_right : Option (Grid 11) := box17503_12_gram156_rightRows.map Grid.ofRows
private theorem box17503_12_gram156_right_eq : splitChild? row17503Orientation.signs box17503_12_gram156_run0 0 0 1 8 (187740317091245) true = box17503_12_gram156_right := by decide +kernel

private def box17503_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram156_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2859781725182a021a0a984918487a184a1a0818031))).map Grid.toRows)
private def box17503_12_gram157_run0 : Option (Grid 11) := box17503_12_gram157_run0Rows.map Grid.ofRows
private theorem box17503_12_gram157_run0_eq : (box17503_12_gram156_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2859781725182a021a0a984918487a184a1a0818031)) = box17503_12_gram157_run0 := by decide +kernel

private def box17503_12_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram157_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597817251))).map Grid.toRows)
private def box17503_12_gram157_run8 : Option (Grid 11) := box17503_12_gram157_run8Rows.map Grid.ofRows
private theorem box17503_12_gram157_run8_eq : (box17503_12_gram157_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597817251)) = box17503_12_gram157_run8 := by decide +kernel

private theorem box17503_12_gram157_run : box17503_12_gram156_left.bind (run row17503Orientation.signs 14 0xa21021a99276a2859781725182a021a0a984918487a184a1a0818031) = box17503_12_gram157_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a2859781725182a021a0a984918487a184a1a0818031 box17503_12_gram157_run0_eq (box17503_12_gram157_run8_eq)

def box17503_12_gram157 : Tree 11 := .close 14 0xa21021a99276a2859781725182a021a0a984918487a184a1a0818031
private theorem box17503_12_gram157_checked : box17503_12_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram156_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram157_run (by decide +kernel)

private def box17503_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram156_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram158_run0 : Option (Grid 11) := box17503_12_gram158_run0Rows.map Grid.ofRows
private theorem box17503_12_gram158_run0_eq : (box17503_12_gram156_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a051a850a8918484a1a0818031)) = box17503_12_gram158_run0 := by decide +kernel

private def box17503_12_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram158_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a1a2517251))).map Grid.toRows)
private def box17503_12_gram158_run8 : Option (Grid 11) := box17503_12_gram158_run8Rows.map Grid.ofRows
private theorem box17503_12_gram158_run8_eq : (box17503_12_gram158_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a1a2517251)) = box17503_12_gram158_run8 := by decide +kernel

private theorem box17503_12_gram158_run : box17503_12_gram156_right.bind (run row17503Orientation.signs 14 0x512021a9927697a1a2517251a94121a051a850a8918484a1a0818031) = box17503_12_gram158_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a1a2517251a94121a051a850a8918484a1a0818031 box17503_12_gram158_run0_eq (box17503_12_gram158_run8_eq)

def box17503_12_gram158 : Tree 11 := .close 14 0x512021a9927697a1a2517251a94121a051a850a8918484a1a0818031
private theorem box17503_12_gram158_checked : box17503_12_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram158_run (by decide +kernel)

def box17503_12_gram156 : Tree 11 := .split 7 0x875375a1a25151a8518353a8a381 1 8 (187740317091245) box17503_12_gram157 box17503_12_gram158
private theorem box17503_12_gram156_checked : box17503_12_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram155_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram156_run box17503_12_gram156_left_eq box17503_12_gram156_right_eq box17503_12_gram157_checked box17503_12_gram158_checked

private def box17503_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram155_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1438153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram159_run0 : Option (Grid 11) := box17503_12_gram159_run0Rows.map Grid.ofRows
private theorem box17503_12_gram159_run0_eq : (box17503_12_gram155_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1438153a8a984918487a384a1a381a081)) = box17503_12_gram159_run0 := by decide +kernel

private def box17503_12_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram159_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1))).map Grid.toRows)
private def box17503_12_gram159_run8 : Option (Grid 11) := box17503_12_gram159_run8Rows.map Grid.ofRows
private theorem box17503_12_gram159_run8_eq : (box17503_12_gram159_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1)) = box17503_12_gram159_run8 := by decide +kernel

private def box17503_12_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram159_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a05187))).map Grid.toRows)
private def box17503_12_gram159_run16 : Option (Grid 11) := box17503_12_gram159_run16Rows.map Grid.ofRows
private theorem box17503_12_gram159_run16_eq : (box17503_12_gram159_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a05187)) = box17503_12_gram159_run16 := by decide +kernel

private def box17503_12_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram159_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210))).map Grid.toRows)
private def box17503_12_gram159_run24 : Option (Grid 11) := box17503_12_gram159_run24Rows.map Grid.ofRows
private theorem box17503_12_gram159_run24_eq : (box17503_12_gram159_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210)) = box17503_12_gram159_run24 := by decide +kernel

private def box17503_12_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram159_run24.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276))).map Grid.toRows)
private def box17503_12_gram159_run32 : Option (Grid 11) := box17503_12_gram159_run32Rows.map Grid.ofRows
private theorem box17503_12_gram159_run32_eq : (box17503_12_gram159_run24.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276)) = box17503_12_gram159_run32 := by decide +kernel

private def box17503_12_gram159_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram159_run32.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a0))).map Grid.toRows)
private def box17503_12_gram159_run40 : Option (Grid 11) := box17503_12_gram159_run40Rows.map Grid.ofRows
private theorem box17503_12_gram159_run40_eq : (box17503_12_gram159_run32.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a0)) = box17503_12_gram159_run40 := by decide +kernel

private def box17503_12_gram159_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram159_run40.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a0))).map Grid.toRows)
private def box17503_12_gram159_run48 : Option (Grid 11) := box17503_12_gram159_run48Rows.map Grid.ofRows
private theorem box17503_12_gram159_run48_eq : (box17503_12_gram159_run40.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a285924391a2976242a19781725182a0)) = box17503_12_gram159_run48 := by decide +kernel

private def box17503_12_gram159_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram159_run48.bind (run row17503Orientation.signs 6 0xa94242a1a92121a042989276))).map Grid.toRows)
private def box17503_12_gram159_run56 : Option (Grid 11) := box17503_12_gram159_run56Rows.map Grid.ofRows
private theorem box17503_12_gram159_run56_eq : (box17503_12_gram159_run48.bind (run row17503Orientation.signs 6 0xa94242a1a92121a042989276)) = box17503_12_gram159_run56 := by decide +kernel

private theorem box17503_12_gram159_run : box17503_12_gram155_right.bind (run row17503Orientation.signs 62 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1438153a8a984918487a384a1a381a081) = box17503_12_gram159_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1438153a8a984918487a384a1a381a081 box17503_12_gram159_run0_eq (run_from_eq row17503Orientation.signs 8 46 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1 box17503_12_gram159_run8_eq (run_from_eq row17503Orientation.signs 8 38 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a05187 box17503_12_gram159_run16_eq (run_from_eq row17503Orientation.signs 8 30 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210 box17503_12_gram159_run24_eq (run_from_eq row17503Orientation.signs 8 22 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276 box17503_12_gram159_run32_eq (run_from_eq row17503Orientation.signs 8 14 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a0 box17503_12_gram159_run40_eq (run_from_eq row17503Orientation.signs 8 6 0xa94242a1a92121a042989276a285924391a2976242a19781725182a0 box17503_12_gram159_run48_eq (box17503_12_gram159_run56_eq)))))))

def box17503_12_gram159 : Tree 11 := .close 62 0xa94242a1a92121a042989276a285924391a2976242a19781725182a021a03210a285924391a242a1a25182a021a09276a2859762725182a021a09276924392a142a1a2517251425121a03210a25121a0a25121a054a1a25121a0518775a1a25151a8a08793845183708387a1438153a8a984918487a384a1a381a081
private theorem box17503_12_gram159_checked : box17503_12_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram155_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram159_run (by decide +kernel)

def box17503_12_gram155 : Tree 11 := .split 3 0xa04140314381 8 10 (-112815980040714) box17503_12_gram156 box17503_12_gram159
private theorem box17503_12_gram155_checked : box17503_12_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram153_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram155_run box17503_12_gram155_left_eq box17503_12_gram155_right_eq box17503_12_gram156_checked box17503_12_gram159_checked

def box17503_12_gram153 : Tree 11 := .split 2 0x84318031 1 10 (38253123114217) box17503_12_gram154 box17503_12_gram155
private theorem box17503_12_gram153_checked : box17503_12_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram151_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram153_run box17503_12_gram153_left_eq box17503_12_gram153_right_eq box17503_12_gram154_checked box17503_12_gram155_checked

def box17503_12_gram151 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram152 box17503_12_gram153
private theorem box17503_12_gram151_checked : box17503_12_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram151_run box17503_12_gram151_left_eq box17503_12_gram151_right_eq box17503_12_gram152_checked box17503_12_gram153_checked

def box17503_12_gram133 : Tree 11 := .split 0 0x0 8 10 (-125243122861796) box17503_12_gram134 box17503_12_gram151
private theorem box17503_12_gram133_checked : box17503_12_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram121_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram133_run box17503_12_gram133_left_eq box17503_12_gram133_right_eq box17503_12_gram134_checked box17503_12_gram151_checked

def box17503_12_gram121 : Tree 11 := .split 0 0x0 1 10 (25825980293135) box17503_12_gram122 box17503_12_gram133
theorem box17503_12_gram121_checked : box17503_12_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram121_run box17503_12_gram121_left_eq box17503_12_gram121_right_eq box17503_12_gram122_checked box17503_12_gram133_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
