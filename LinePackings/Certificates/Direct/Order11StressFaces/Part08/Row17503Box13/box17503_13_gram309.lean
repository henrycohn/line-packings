module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram309_run : box17503_13_gram293_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram293_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram293_right

private def box17503_13_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram293_right 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram309_left : Option (Grid 11) := box17503_13_gram309_leftRows.map Grid.ofRows
private theorem box17503_13_gram309_left_eq : splitChild? row17503Orientation.signs box17503_13_gram293_right 0 0 8 10 (-125969007956764) false = box17503_13_gram309_left := by decide +kernel

private def box17503_13_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram293_right 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram309_right : Option (Grid 11) := box17503_13_gram309_rightRows.map Grid.ofRows
private theorem box17503_13_gram309_right_eq : splitChild? row17503Orientation.signs box17503_13_gram293_right 0 0 8 10 (-125969007956764) true = box17503_13_gram309_right := by decide +kernel

private def box17503_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram309_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_13_gram310_run0 : Option (Grid 11) := box17503_13_gram310_run0Rows.map Grid.ofRows
private theorem box17503_13_gram310_run0_eq : (box17503_13_gram309_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_13_gram310_run0 := by decide +kernel

private theorem box17503_13_gram310_run : box17503_13_gram309_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_13_gram310_run0 :=
  box17503_13_gram310_run0_eq

private def box17503_13_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram310_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram310_left : Option (Grid 11) := box17503_13_gram310_leftRows.map Grid.ofRows
private theorem box17503_13_gram310_left_eq : splitChild? row17503Orientation.signs box17503_13_gram310_run0 0 0 1 8 (128102879811978) false = box17503_13_gram310_left := by decide +kernel

private def box17503_13_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram310_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram310_right : Option (Grid 11) := box17503_13_gram310_rightRows.map Grid.ofRows
private theorem box17503_13_gram310_right_eq : splitChild? row17503Orientation.signs box17503_13_gram310_run0 0 0 1 8 (128102879811978) true = box17503_13_gram310_right := by decide +kernel

private def box17503_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram310_left.bind (run row17503Orientation.signs 5 0x5183a083a38187318031))).map Grid.toRows)
private def box17503_13_gram311_run0 : Option (Grid 11) := box17503_13_gram311_run0Rows.map Grid.ofRows
private theorem box17503_13_gram311_run0_eq : (box17503_13_gram310_left.bind (run row17503Orientation.signs 5 0x5183a083a38187318031)) = box17503_13_gram311_run0 := by decide +kernel

private theorem box17503_13_gram311_run : box17503_13_gram310_left.bind (run row17503Orientation.signs 5 0x5183a083a38187318031) = box17503_13_gram311_run0 :=
  box17503_13_gram311_run0_eq

private def box17503_13_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram311_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram311_left : Option (Grid 11) := box17503_13_gram311_leftRows.map Grid.ofRows
private theorem box17503_13_gram311_left_eq : splitChild? row17503Orientation.signs box17503_13_gram311_run0 0 0 1 10 (88835589508000) false = box17503_13_gram311_left := by decide +kernel

private def box17503_13_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram311_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram311_right : Option (Grid 11) := box17503_13_gram311_rightRows.map Grid.ofRows
private theorem box17503_13_gram311_right_eq : splitChild? row17503Orientation.signs box17503_13_gram311_run0 0 0 1 10 (88835589508000) true = box17503_13_gram311_right := by decide +kernel

private def box17503_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram311_left.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187873184a0718387a1408175a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_13_gram312_run0 : Option (Grid 11) := box17503_13_gram312_run0Rows.map Grid.ofRows
private theorem box17503_13_gram312_run0_eq : (box17503_13_gram311_left.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187873184a0718387a1408175a887a384a1a381a081a371)) = box17503_13_gram312_run0 := by decide +kernel

private def box17503_13_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram312_run0.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187873184a07183))).map Grid.toRows)
private def box17503_13_gram312_run8 : Option (Grid 11) := box17503_13_gram312_run8Rows.map Grid.ofRows
private theorem box17503_13_gram312_run8_eq : (box17503_13_gram312_run0.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187873184a07183)) = box17503_13_gram312_run8 := by decide +kernel

private def box17503_13_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram312_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_13_gram312_run16 : Option (Grid 11) := box17503_13_gram312_run16Rows.map Grid.ofRows
private theorem box17503_13_gram312_run16_eq : (box17503_13_gram312_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_13_gram312_run16 := by decide +kernel

private theorem box17503_13_gram312_run : box17503_13_gram311_left.bind (run row17503Orientation.signs 17 0xa251518775a1518775a15187873184a0718387a1408175a887a384a1a381a081a371) = box17503_13_gram312_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa251518775a1518775a15187873184a0718387a1408175a887a384a1a381a081a371 box17503_13_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa251518775a1518775a15187873184a07183 box17503_13_gram312_run8_eq (box17503_13_gram312_run16_eq))

private def box17503_13_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram312_run16 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram312_left : Option (Grid 11) := box17503_13_gram312_leftRows.map Grid.ofRows
private theorem box17503_13_gram312_left_eq : splitChild? row17503Orientation.signs box17503_13_gram312_run16 0 0 8 10 (-138346814106351) false = box17503_13_gram312_left := by decide +kernel

private def box17503_13_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram312_run16 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram312_right : Option (Grid 11) := box17503_13_gram312_rightRows.map Grid.ofRows
private theorem box17503_13_gram312_right_eq : splitChild? row17503Orientation.signs box17503_13_gram312_run16 0 0 8 10 (-138346814106351) true = box17503_13_gram312_right := by decide +kernel

private def box17503_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram312_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285978182a0a285918475a182a1a25184a0a98051a882a5a381a081))).map Grid.toRows)
private def box17503_13_gram313_run0 : Option (Grid 11) := box17503_13_gram313_run0Rows.map Grid.ofRows
private theorem box17503_13_gram313_run0_eq : (box17503_13_gram312_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285978182a0a285918475a182a1a25184a0a98051a882a5a381a081)) = box17503_13_gram313_run0 := by decide +kernel

private def box17503_13_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram313_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285978182a0a285918475a1))).map Grid.toRows)
private def box17503_13_gram313_run8 : Option (Grid 11) := box17503_13_gram313_run8Rows.map Grid.ofRows
private theorem box17503_13_gram313_run8_eq : (box17503_13_gram313_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285978182a0a285918475a1)) = box17503_13_gram313_run8 := by decide +kernel

private def box17503_13_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram313_run8.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_13_gram313_run16 : Option (Grid 11) := box17503_13_gram313_run16Rows.map Grid.ofRows
private theorem box17503_13_gram313_run16_eq : (box17503_13_gram313_run8.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_13_gram313_run16 := by decide +kernel

private theorem box17503_13_gram313_run : box17503_13_gram312_left.bind (run row17503Orientation.signs 19 0x312021a932a89276a2857285978182a0a285918475a182a1a25184a0a98051a882a5a381a081) = box17503_13_gram313_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312021a932a89276a2857285978182a0a285918475a182a1a25184a0a98051a882a5a381a081 box17503_13_gram313_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a89276a2857285978182a0a285918475a1 box17503_13_gram313_run8_eq (box17503_13_gram313_run16_eq))

def box17503_13_gram313 : Tree 11 := .close 19 0x312021a932a89276a2857285978182a0a285918475a182a1a25184a0a98051a882a5a381a081
private theorem box17503_13_gram313_checked : box17503_13_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram312_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram313_run (by decide +kernel)

private def box17503_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram312_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a28591847183708350a287a184a182a1a081))).map Grid.toRows)
private def box17503_13_gram314_run0 : Option (Grid 11) := box17503_13_gram314_run0Rows.map Grid.ofRows
private theorem box17503_13_gram314_run0_eq : (box17503_13_gram312_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a28591847183708350a287a184a182a1a081)) = box17503_13_gram314_run0 := by decide +kernel

private def box17503_13_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram314_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a285))).map Grid.toRows)
private def box17503_13_gram314_run8 : Option (Grid 11) := box17503_13_gram314_run8Rows.map Grid.ofRows
private theorem box17503_13_gram314_run8_eq : (box17503_13_gram314_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a285)) = box17503_13_gram314_run8 := by decide +kernel

private def box17503_13_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram314_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a285728592a1))).map Grid.toRows)
private def box17503_13_gram314_run16 : Option (Grid 11) := box17503_13_gram314_run16Rows.map Grid.ofRows
private theorem box17503_13_gram314_run16_eq : (box17503_13_gram314_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a285728592a1)) = box17503_13_gram314_run16 := by decide +kernel

private theorem box17503_13_gram314_run : box17503_13_gram312_right.bind (run row17503Orientation.signs 23 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a28591847183708350a287a184a182a1a081) = box17503_13_gram314_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a28591847183708350a287a184a182a1a081 box17503_13_gram314_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a285 box17503_13_gram314_run8_eq (box17503_13_gram314_run16_eq))

def box17503_13_gram314 : Tree 11 := .close 23 0x21a921a772969276a285728592a1a981978182a0215050a85187a087a28591847183708350a287a184a182a1a081
private theorem box17503_13_gram314_checked : box17503_13_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram312_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram314_run (by decide +kernel)

def box17503_13_gram312 : Tree 11 := .split 17 0xa251518775a1518775a15187873184a0718387a1408175a887a384a1a381a081a371 8 10 (-138346814106351) box17503_13_gram313 box17503_13_gram314
private theorem box17503_13_gram312_checked : box17503_13_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram311_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram312_run box17503_13_gram312_left_eq box17503_13_gram312_right_eq box17503_13_gram313_checked box17503_13_gram314_checked

private def box17503_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram311_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081))).map Grid.toRows)
private def box17503_13_gram315_run0 : Option (Grid 11) := box17503_13_gram315_run0Rows.map Grid.ofRows
private theorem box17503_13_gram315_run0_eq : (box17503_13_gram311_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081)) = box17503_13_gram315_run0 := by decide +kernel

private theorem box17503_13_gram315_run : box17503_13_gram311_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081) = box17503_13_gram315_run0 :=
  box17503_13_gram315_run0_eq

private def box17503_13_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram315_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram315_left : Option (Grid 11) := box17503_13_gram315_leftRows.map Grid.ofRows
private theorem box17503_13_gram315_left_eq : splitChild? row17503Orientation.signs box17503_13_gram315_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram315_left := by decide +kernel

private def box17503_13_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram315_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram315_right : Option (Grid 11) := box17503_13_gram315_rightRows.map Grid.ofRows
private theorem box17503_13_gram315_right_eq : splitChild? row17503Orientation.signs box17503_13_gram315_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram315_right := by decide +kernel

private def box17503_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram315_left.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1a25151a882a591849084a381a08184a0))).map Grid.toRows)
private def box17503_13_gram316_run0 : Option (Grid 11) := box17503_13_gram316_run0Rows.map Grid.ofRows
private theorem box17503_13_gram316_run0_eq : (box17503_13_gram315_left.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1a25151a882a591849084a381a08184a0)) = box17503_13_gram316_run0 := by decide +kernel

private def box17503_13_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram316_run0.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1))).map Grid.toRows)
private def box17503_13_gram316_run8 : Option (Grid 11) := box17503_13_gram316_run8Rows.map Grid.ofRows
private theorem box17503_13_gram316_run8_eq : (box17503_13_gram316_run0.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1)) = box17503_13_gram316_run8 := by decide +kernel

private def box17503_13_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram316_run8.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0))).map Grid.toRows)
private def box17503_13_gram316_run16 : Option (Grid 11) := box17503_13_gram316_run16Rows.map Grid.ofRows
private theorem box17503_13_gram316_run16_eq : (box17503_13_gram316_run8.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0)) = box17503_13_gram316_run16 := by decide +kernel

private def box17503_13_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram316_run16.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276))).map Grid.toRows)
private def box17503_13_gram316_run24 : Option (Grid 11) := box17503_13_gram316_run24Rows.map Grid.ofRows
private theorem box17503_13_gram316_run24_eq : (box17503_13_gram316_run16.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276)) = box17503_13_gram316_run24 := by decide +kernel

private def box17503_13_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram316_run24.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a1))).map Grid.toRows)
private def box17503_13_gram316_run32 : Option (Grid 11) := box17503_13_gram316_run32Rows.map Grid.ofRows
private theorem box17503_13_gram316_run32_eq : (box17503_13_gram316_run24.bind (run row17503Orientation.signs 8 0xa164a6926492648261726452615292a172a1)) = box17503_13_gram316_run32 := by decide +kernel

private def box17503_13_gram316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram316_run32.bind (run row17503Orientation.signs 1 0xa164))).map Grid.toRows)
private def box17503_13_gram316_run40 : Option (Grid 11) := box17503_13_gram316_run40Rows.map Grid.ofRows
private theorem box17503_13_gram316_run40_eq : (box17503_13_gram316_run32.bind (run row17503Orientation.signs 1 0xa164)) = box17503_13_gram316_run40 := by decide +kernel

private theorem box17503_13_gram316_run : box17503_13_gram315_left.bind (run row17503Orientation.signs 41 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1a25151a882a591849084a381a08184a0) = box17503_13_gram316_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1a25151a882a591849084a381a08184a0 box17503_13_gram316_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1 box17503_13_gram316_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0 box17503_13_gram316_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276 box17503_13_gram316_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa164a6926492648261726452615292a172a1 box17503_13_gram316_run32_eq (box17503_13_gram316_run40_eq)))))

def box17503_13_gram316 : Tree 11 := .close 41 0xa164a6926492648261726452615292a172a142a182a042a021a0a980429872969276a28590a491a26582a08292a172a182a0a9802180213032a8a285904182a054a1a25151a882a591849084a381a08184a0
private theorem box17503_13_gram316_checked : box17503_13_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram315_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram316_run (by decide +kernel)

private def box17503_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram315_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285a981978182a0918475a1a25184a075a851a8718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram317_run0 : Option (Grid 11) := box17503_13_gram317_run0Rows.map Grid.ofRows
private theorem box17503_13_gram317_run0_eq : (box17503_13_gram315_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285a981978182a0918475a1a25184a075a851a8718387a184a1a081)) = box17503_13_gram317_run0 := by decide +kernel

private def box17503_13_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram317_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285a981978182a0918475a1))).map Grid.toRows)
private def box17503_13_gram317_run8 : Option (Grid 11) := box17503_13_gram317_run8Rows.map Grid.ofRows
private theorem box17503_13_gram317_run8_eq : (box17503_13_gram317_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285a981978182a0918475a1)) = box17503_13_gram317_run8 := by decide +kernel

private def box17503_13_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram317_run8.bind (run row17503Orientation.signs 6 0xa921218021308210321021a9))).map Grid.toRows)
private def box17503_13_gram317_run16 : Option (Grid 11) := box17503_13_gram317_run16Rows.map Grid.ofRows
private theorem box17503_13_gram317_run16_eq : (box17503_13_gram317_run8.bind (run row17503Orientation.signs 6 0xa921218021308210321021a9)) = box17503_13_gram317_run16 := by decide +kernel

private theorem box17503_13_gram317_run : box17503_13_gram315_right.bind (run row17503Orientation.signs 22 0xa921218021308210321021a99276a2857285a981978182a0918475a1a25184a075a851a8718387a184a1a081) = box17503_13_gram317_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa921218021308210321021a99276a2857285a981978182a0918475a1a25184a075a851a8718387a184a1a081 box17503_13_gram317_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa921218021308210321021a99276a2857285a981978182a0918475a1 box17503_13_gram317_run8_eq (box17503_13_gram317_run16_eq))

def box17503_13_gram317 : Tree 11 := .close 22 0xa921218021308210321021a99276a2857285a981978182a0918475a1a25184a075a851a8718387a184a1a081
private theorem box17503_13_gram317_checked : box17503_13_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram315_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram317_run (by decide +kernel)

def box17503_13_gram315 : Tree 11 := .split 5 0x408151a050a884a1a081 8 10 (-138346814106351) box17503_13_gram316 box17503_13_gram317
private theorem box17503_13_gram315_checked : box17503_13_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram311_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram315_run box17503_13_gram315_left_eq box17503_13_gram315_right_eq box17503_13_gram316_checked box17503_13_gram317_checked

def box17503_13_gram311 : Tree 11 := .split 5 0x5183a083a38187318031 1 10 (88835589508000) box17503_13_gram312 box17503_13_gram315
private theorem box17503_13_gram311_checked : box17503_13_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram310_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram311_run box17503_13_gram311_left_eq box17503_13_gram311_right_eq box17503_13_gram312_checked box17503_13_gram315_checked

private def box17503_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram310_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram318_run0 : Option (Grid 11) := box17503_13_gram318_run0Rows.map Grid.ofRows
private theorem box17503_13_gram318_run0_eq : (box17503_13_gram310_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram318_run0 := by decide +kernel

private theorem box17503_13_gram318_run : box17503_13_gram310_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram318_run0 :=
  box17503_13_gram318_run0_eq

private def box17503_13_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram318_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram318_left : Option (Grid 11) := box17503_13_gram318_leftRows.map Grid.ofRows
private theorem box17503_13_gram318_left_eq : splitChild? row17503Orientation.signs box17503_13_gram318_run0 0 0 1 10 (88835589508000) false = box17503_13_gram318_left := by decide +kernel

private def box17503_13_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram318_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram318_right : Option (Grid 11) := box17503_13_gram318_rightRows.map Grid.ofRows
private theorem box17503_13_gram318_right_eq : splitChild? row17503Orientation.signs box17503_13_gram318_run0 0 0 1 10 (88835589508000) true = box17503_13_gram318_right := by decide +kernel

private def box17503_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram318_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_13_gram319_run0 : Option (Grid 11) := box17503_13_gram319_run0Rows.map Grid.ofRows
private theorem box17503_13_gram319_run0_eq : (box17503_13_gram318_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_13_gram319_run0 := by decide +kernel

private theorem box17503_13_gram319_run : box17503_13_gram318_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_13_gram319_run0 :=
  box17503_13_gram319_run0_eq

private def box17503_13_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram319_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram319_left : Option (Grid 11) := box17503_13_gram319_leftRows.map Grid.ofRows
private theorem box17503_13_gram319_left_eq : splitChild? row17503Orientation.signs box17503_13_gram319_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram319_left := by decide +kernel

private def box17503_13_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram319_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram319_right : Option (Grid 11) := box17503_13_gram319_rightRows.map Grid.ofRows
private theorem box17503_13_gram319_right_eq : splitChild? row17503Orientation.signs box17503_13_gram319_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram319_right := by decide +kernel

private def box17503_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram319_left.bind (run row17503Orientation.signs 5 0xa25151a8512050a8a081))).map Grid.toRows)
private def box17503_13_gram320_run0 : Option (Grid 11) := box17503_13_gram320_run0Rows.map Grid.ofRows
private theorem box17503_13_gram320_run0_eq : (box17503_13_gram319_left.bind (run row17503Orientation.signs 5 0xa25151a8512050a8a081)) = box17503_13_gram320_run0 := by decide +kernel

private theorem box17503_13_gram320_run : box17503_13_gram319_left.bind (run row17503Orientation.signs 5 0xa25151a8512050a8a081) = box17503_13_gram320_run0 :=
  box17503_13_gram320_run0_eq

private def box17503_13_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram320_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram320_left : Option (Grid 11) := box17503_13_gram320_leftRows.map Grid.ofRows
private theorem box17503_13_gram320_left_eq : splitChild? row17503Orientation.signs box17503_13_gram320_run0 0 0 1 8 (140125040652363) false = box17503_13_gram320_left := by decide +kernel

private def box17503_13_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram320_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram320_right : Option (Grid 11) := box17503_13_gram320_rightRows.map Grid.ofRows
private theorem box17503_13_gram320_right_eq : splitChild? row17503Orientation.signs box17503_13_gram320_run0 0 0 1 8 (140125040652363) true = box17503_13_gram320_right := by decide +kernel

private def box17503_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram320_left.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a28597a175a192a1a25182a021a0a98051a89184908384a19381a0818031))).map Grid.toRows)
private def box17503_13_gram321_run0 : Option (Grid 11) := box17503_13_gram321_run0Rows.map Grid.ofRows
private theorem box17503_13_gram321_run0_eq : (box17503_13_gram320_left.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a28597a175a192a1a25182a021a0a98051a89184908384a19381a0818031)) = box17503_13_gram321_run0 := by decide +kernel

private def box17503_13_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram321_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a28597a175a192a1a25182a021a0))).map Grid.toRows)
private def box17503_13_gram321_run8 : Option (Grid 11) := box17503_13_gram321_run8Rows.map Grid.ofRows
private theorem box17503_13_gram321_run8_eq : (box17503_13_gram321_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a28597a175a192a1a25182a021a0)) = box17503_13_gram321_run8 := by decide +kernel

private def box17503_13_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram321_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_13_gram321_run16 : Option (Grid 11) := box17503_13_gram321_run16Rows.map Grid.ofRows
private theorem box17503_13_gram321_run16_eq : (box17503_13_gram321_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_13_gram321_run16 := by decide +kernel

private theorem box17503_13_gram321_run : box17503_13_gram320_left.bind (run row17503Orientation.signs 20 0x21a921a77296927672a5a28597a175a192a1a25182a021a0a98051a89184908384a19381a0818031) = box17503_13_gram321_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a921a77296927672a5a28597a175a192a1a25182a021a0a98051a89184908384a19381a0818031 box17503_13_gram321_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a77296927672a5a28597a175a192a1a25182a021a0 box17503_13_gram321_run8_eq (box17503_13_gram321_run16_eq))

def box17503_13_gram321 : Tree 11 := .close 20 0x21a921a77296927672a5a28597a175a192a1a25182a021a0a98051a89184908384a19381a0818031
private theorem box17503_13_gram321_checked : box17503_13_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram320_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram321_run (by decide +kernel)

private def box17503_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram320_right.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a14081904182a0918484a140a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram322_run0 : Option (Grid 11) := box17503_13_gram322_run0Rows.map Grid.ofRows
private theorem box17503_13_gram322_run0_eq : (box17503_13_gram320_right.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a14081904182a0918484a140a1a981a0818031)) = box17503_13_gram322_run0 := by decide +kernel

private def box17503_13_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram322_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a14081))).map Grid.toRows)
private def box17503_13_gram322_run8 : Option (Grid 11) := box17503_13_gram322_run8Rows.map Grid.ofRows
private theorem box17503_13_gram322_run8_eq : (box17503_13_gram322_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a14081)) = box17503_13_gram322_run8 := by decide +kernel

private def box17503_13_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram322_run8.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_13_gram322_run16 : Option (Grid 11) := box17503_13_gram322_run16Rows.map Grid.ofRows
private theorem box17503_13_gram322_run16_eq : (box17503_13_gram322_run8.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_13_gram322_run16 := by decide +kernel

private theorem box17503_13_gram322_run : box17503_13_gram320_right.bind (run row17503Orientation.signs 18 0x927697a192a172a121a0a980a285908490a14081904182a0918484a140a1a981a0818031) = box17503_13_gram322_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a121a0a980a285908490a14081904182a0918484a140a1a981a0818031 box17503_13_gram322_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a121a0a980a285908490a14081 box17503_13_gram322_run8_eq (box17503_13_gram322_run16_eq))

def box17503_13_gram322 : Tree 11 := .close 18 0x927697a192a172a121a0a980a285908490a14081904182a0918484a140a1a981a0818031
private theorem box17503_13_gram322_checked : box17503_13_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram320_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram322_run (by decide +kernel)

def box17503_13_gram320 : Tree 11 := .split 5 0xa25151a8512050a8a081 1 8 (140125040652363) box17503_13_gram321 box17503_13_gram322
private theorem box17503_13_gram320_checked : box17503_13_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram319_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram320_run box17503_13_gram320_left_eq box17503_13_gram320_right_eq box17503_13_gram321_checked box17503_13_gram322_checked

private def box17503_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram319_right.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251904151a8518353a884a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram323_run0 : Option (Grid 11) := box17503_13_gram323_run0Rows.map Grid.ofRows
private theorem box17503_13_gram323_run0_eq : (box17503_13_gram319_right.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251904151a8518353a884a140a1a381a081)) = box17503_13_gram323_run0 := by decide +kernel

private def box17503_13_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram323_run0.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251))).map Grid.toRows)
private def box17503_13_gram323_run8 : Option (Grid 11) := box17503_13_gram323_run8Rows.map Grid.ofRows
private theorem box17503_13_gram323_run8_eq : (box17503_13_gram323_run0.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251)) = box17503_13_gram323_run8 := by decide +kernel

private def box17503_13_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram323_run8.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a285))).map Grid.toRows)
private def box17503_13_gram323_run16 : Option (Grid 11) := box17503_13_gram323_run16Rows.map Grid.ofRows
private theorem box17503_13_gram323_run16_eq : (box17503_13_gram323_run8.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a285)) = box17503_13_gram323_run16 := by decide +kernel

private def box17503_13_gram323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram323_run16.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a042989276))).map Grid.toRows)
private def box17503_13_gram323_run24 : Option (Grid 11) := box17503_13_gram323_run24Rows.map Grid.ofRows
private theorem box17503_13_gram323_run24_eq : (box17503_13_gram323_run16.bind (run row17503Orientation.signs 8 0x908490a28492a94292a142a190a140a1a94182a021a042989276)) = box17503_13_gram323_run24 := by decide +kernel

private def box17503_13_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram323_run24.bind (run row17503Orientation.signs 5 0x908490a28492a94292a1))).map Grid.toRows)
private def box17503_13_gram323_run32 : Option (Grid 11) := box17503_13_gram323_run32Rows.map Grid.ofRows
private theorem box17503_13_gram323_run32_eq : (box17503_13_gram323_run24.bind (run row17503Orientation.signs 5 0x908490a28492a94292a1)) = box17503_13_gram323_run32 := by decide +kernel

private theorem box17503_13_gram323_run : box17503_13_gram319_right.bind (run row17503Orientation.signs 37 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251904151a8518353a884a140a1a381a081) = box17503_13_gram323_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251904151a8518353a884a140a1a381a081 box17503_13_gram323_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251 box17503_13_gram323_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a285 box17503_13_gram323_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a28492a94292a142a190a140a1a94182a021a042989276 box17503_13_gram323_run24_eq (box17503_13_gram323_run32_eq))))

def box17503_13_gram323 : Tree 11 := .close 37 0x908490a28492a94292a142a190a140a1a94182a021a04298927691a2a082976292a172a121a09276a28572a182a042a021a0a28582a0a980a251904151a8518353a884a140a1a381a081
private theorem box17503_13_gram323_checked : box17503_13_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram319_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram323_run (by decide +kernel)

def box17503_13_gram319 : Tree 11 := .split 2 0xa031a381 8 10 (-138346814106351) box17503_13_gram320 box17503_13_gram323
private theorem box17503_13_gram319_checked : box17503_13_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram318_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram319_run box17503_13_gram319_left_eq box17503_13_gram319_right_eq box17503_13_gram320_checked box17503_13_gram323_checked

private def box17503_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram318_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1))).map Grid.toRows)
private def box17503_13_gram324_run0 : Option (Grid 11) := box17503_13_gram324_run0Rows.map Grid.ofRows
private theorem box17503_13_gram324_run0_eq : (box17503_13_gram318_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1)) = box17503_13_gram324_run0 := by decide +kernel

private theorem box17503_13_gram324_run : box17503_13_gram318_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1) = box17503_13_gram324_run0 :=
  box17503_13_gram324_run0_eq

private def box17503_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram324_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram324_left : Option (Grid 11) := box17503_13_gram324_leftRows.map Grid.ofRows
private theorem box17503_13_gram324_left_eq : splitChild? row17503Orientation.signs box17503_13_gram324_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram324_left := by decide +kernel

private def box17503_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram324_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram324_right : Option (Grid 11) := box17503_13_gram324_rightRows.map Grid.ofRows
private theorem box17503_13_gram324_right_eq : splitChild? row17503Orientation.signs box17503_13_gram324_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram324_right := by decide +kernel

private def box17503_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram324_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285))).map Grid.toRows)
private def box17503_13_gram325_run0 : Option (Grid 11) := box17503_13_gram325_run0Rows.map Grid.ofRows
private theorem box17503_13_gram325_run0_eq : (box17503_13_gram324_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285)) = box17503_13_gram325_run0 := by decide +kernel

private theorem box17503_13_gram325_run : box17503_13_gram324_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285) = box17503_13_gram325_run0 :=
  box17503_13_gram325_run0_eq

private def box17503_13_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram325_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram325_left : Option (Grid 11) := box17503_13_gram325_leftRows.map Grid.ofRows
private theorem box17503_13_gram325_left_eq : splitChild? row17503Orientation.signs box17503_13_gram325_run0 0 0 1 8 (140125040652363) false = box17503_13_gram325_left := by decide +kernel

private def box17503_13_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram325_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram325_right : Option (Grid 11) := box17503_13_gram325_rightRows.map Grid.ofRows
private theorem box17503_13_gram325_right_eq : splitChild? row17503Orientation.signs box17503_13_gram325_run0 0 0 1 8 (140125040652363) true = box17503_13_gram325_right := by decide +kernel

private def box17503_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram325_left.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a050a8918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram326_run0 : Option (Grid 11) := box17503_13_gram326_run0Rows.map Grid.ofRows
private theorem box17503_13_gram326_run0_eq : (box17503_13_gram325_left.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a050a8918484a190a1a981a381a0818031)) = box17503_13_gram326_run0 := by decide +kernel

private def box17503_13_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram326_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a0))).map Grid.toRows)
private def box17503_13_gram326_run8 : Option (Grid 11) := box17503_13_gram326_run8Rows.map Grid.ofRows
private theorem box17503_13_gram326_run8_eq : (box17503_13_gram326_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a0)) = box17503_13_gram326_run8 := by decide +kernel

private def box17503_13_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram326_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0))).map Grid.toRows)
private def box17503_13_gram326_run16 : Option (Grid 11) := box17503_13_gram326_run16Rows.map Grid.ofRows
private theorem box17503_13_gram326_run16_eq : (box17503_13_gram326_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0)) = box17503_13_gram326_run16 := by decide +kernel

private def box17503_13_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram326_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276))).map Grid.toRows)
private def box17503_13_gram326_run24 : Option (Grid 11) := box17503_13_gram326_run24Rows.map Grid.ofRows
private theorem box17503_13_gram326_run24_eq : (box17503_13_gram326_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a14381328163a732a721a7729642969276)) = box17503_13_gram326_run24 := by decide +kernel

private def box17503_13_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram326_run24.bind (run row17503Orientation.signs 4 0x9642643292a142a1))).map Grid.toRows)
private def box17503_13_gram326_run32 : Option (Grid 11) := box17503_13_gram326_run32Rows.map Grid.ofRows
private theorem box17503_13_gram326_run32_eq : (box17503_13_gram326_run24.bind (run row17503Orientation.signs 4 0x9642643292a142a1)) = box17503_13_gram326_run32 := by decide +kernel

private theorem box17503_13_gram326_run : box17503_13_gram325_left.bind (run row17503Orientation.signs 36 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a050a8918484a190a1a981a381a0818031) = box17503_13_gram326_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a050a8918484a190a1a981a381a0818031 box17503_13_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a0 box17503_13_gram326_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0 box17503_13_gram326_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9642643292a142a14381328163a732a721a7729642969276 box17503_13_gram326_run24_eq (box17503_13_gram326_run32_eq))))

def box17503_13_gram326 : Tree 11 := .close 36 0x9642643292a142a14381328163a732a721a7729642969276a285a69297a192a172a182a042a021a0a9806480a285908460529081408182a050a8918484a190a1a981a381a0818031
private theorem box17503_13_gram326_checked : box17503_13_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram326_run (by decide +kernel)

private def box17503_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram325_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3718387a184a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram327_run0 : Option (Grid 11) := box17503_13_gram327_run0Rows.map Grid.ofRows
private theorem box17503_13_gram327_run0_eq : (box17503_13_gram325_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3718387a184a190a1a981a381a0818031)) = box17503_13_gram327_run0 := by decide +kernel

private def box17503_13_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram327_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3))).map Grid.toRows)
private def box17503_13_gram327_run8 : Option (Grid 11) := box17503_13_gram327_run8Rows.map Grid.ofRows
private theorem box17503_13_gram327_run8_eq : (box17503_13_gram327_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3)) = box17503_13_gram327_run8 := by decide +kernel

private def box17503_13_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram327_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a2857183))).map Grid.toRows)
private def box17503_13_gram327_run16 : Option (Grid 11) := box17503_13_gram327_run16Rows.map Grid.ofRows
private theorem box17503_13_gram327_run16_eq : (box17503_13_gram327_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a2857183)) = box17503_13_gram327_run16 := by decide +kernel

private def box17503_13_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram327_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1))).map Grid.toRows)
private def box17503_13_gram327_run24 : Option (Grid 11) := box17503_13_gram327_run24Rows.map Grid.ofRows
private theorem box17503_13_gram327_run24_eq : (box17503_13_gram327_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1)) = box17503_13_gram327_run24 := by decide +kernel

private def box17503_13_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram327_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0))).map Grid.toRows)
private def box17503_13_gram327_run32 : Option (Grid 11) := box17503_13_gram327_run32Rows.map Grid.ofRows
private theorem box17503_13_gram327_run32_eq : (box17503_13_gram327_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a121a0)) = box17503_13_gram327_run32 := by decide +kernel

private def box17503_13_gram327_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram327_run32.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_13_gram327_run40 : Option (Grid 11) := box17503_13_gram327_run40Rows.map Grid.ofRows
private theorem box17503_13_gram327_run40_eq : (box17503_13_gram327_run32.bind (run row17503Orientation.signs 1 0x4296)) = box17503_13_gram327_run40 := by decide +kernel

private theorem box17503_13_gram327_run : box17503_13_gram325_right.bind (run row17503Orientation.signs 41 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3718387a184a190a1a981a381a0818031) = box17503_13_gram327_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3718387a184a190a1a981a381a0818031 box17503_13_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3 box17503_13_gram327_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a2857183 box17503_13_gram327_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1 box17503_13_gram327_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927664536592637292a172a142a121a0 box17503_13_gram327_run32_eq (box17503_13_gram327_run40_eq)))))

def box17503_13_gram327 : Tree 11 := .close 41 0x4296927664536592637292a172a142a121a0321072969276a28597a154a192a172a1a25182a042a021a0a98051a8a285718387a14381908182a0512053a850a887a3718387a184a190a1a981a381a0818031
private theorem box17503_13_gram327_checked : box17503_13_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram325_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram327_run (by decide +kernel)

def box17503_13_gram325 : Tree 11 := .split 4 0x9083938191a8a285 1 8 (140125040652363) box17503_13_gram326 box17503_13_gram327
private theorem box17503_13_gram325_checked : box17503_13_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram324_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram325_run box17503_13_gram325_left_eq box17503_13_gram325_right_eq box17503_13_gram326_checked box17503_13_gram327_checked

private def box17503_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram324_right.bind (run row17503Orientation.signs 3 0x512050a8a081))).map Grid.toRows)
private def box17503_13_gram328_run0 : Option (Grid 11) := box17503_13_gram328_run0Rows.map Grid.ofRows
private theorem box17503_13_gram328_run0_eq : (box17503_13_gram324_right.bind (run row17503Orientation.signs 3 0x512050a8a081)) = box17503_13_gram328_run0 := by decide +kernel

private theorem box17503_13_gram328_run : box17503_13_gram324_right.bind (run row17503Orientation.signs 3 0x512050a8a081) = box17503_13_gram328_run0 :=
  box17503_13_gram328_run0_eq

private def box17503_13_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram328_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram328_left : Option (Grid 11) := box17503_13_gram328_leftRows.map Grid.ofRows
private theorem box17503_13_gram328_left_eq : splitChild? row17503Orientation.signs box17503_13_gram328_run0 0 0 1 8 (140125040652363) false = box17503_13_gram328_left := by decide +kernel

private def box17503_13_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram328_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram328_right : Option (Grid 11) := box17503_13_gram328_rightRows.map Grid.ofRows
private theorem box17503_13_gram328_right_eq : splitChild? row17503Orientation.signs box17503_13_gram328_run0 0 0 1 8 (140125040652363) true = box17503_13_gram328_right := by decide +kernel

private def box17503_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram328_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_13_gram329_run0 : Option (Grid 11) := box17503_13_gram329_run0Rows.map Grid.ofRows
private theorem box17503_13_gram329_run0_eq : (box17503_13_gram328_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a89384918484a14381a0818031)) = box17503_13_gram329_run0 := by decide +kernel

private def box17503_13_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram329_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a25190312150))).map Grid.toRows)
private def box17503_13_gram329_run8 : Option (Grid 11) := box17503_13_gram329_run8Rows.map Grid.ofRows
private theorem box17503_13_gram329_run8_eq : (box17503_13_gram329_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a25190312150)) = box17503_13_gram329_run8 := by decide +kernel

private def box17503_13_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram329_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_13_gram329_run16 : Option (Grid 11) := box17503_13_gram329_run16Rows.map Grid.ofRows
private theorem box17503_13_gram329_run16_eq : (box17503_13_gram329_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_13_gram329_run16 := by decide +kernel

private theorem box17503_13_gram329_run : box17503_13_gram328_left.bind (run row17503Orientation.signs 20 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a89384918484a14381a0818031) = box17503_13_gram329_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a89384918484a14381a0818031 box17503_13_gram329_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a1a25182a021a0a980a25190312150 box17503_13_gram329_run8_eq (box17503_13_gram329_run16_eq))

def box17503_13_gram329 : Tree 11 := .close 20 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a89384918484a14381a0818031
private theorem box17503_13_gram329_checked : box17503_13_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram328_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram329_run (by decide +kernel)

private def box17503_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram328_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a051a89184908384a140a19381a0818031))).map Grid.toRows)
private def box17503_13_gram330_run0 : Option (Grid 11) := box17503_13_gram330_run0Rows.map Grid.ofRows
private theorem box17503_13_gram330_run0_eq : (box17503_13_gram328_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a051a89184908384a140a19381a0818031)) = box17503_13_gram330_run0 := by decide +kernel

private def box17503_13_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram330_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a0))).map Grid.toRows)
private def box17503_13_gram330_run8 : Option (Grid 11) := box17503_13_gram330_run8Rows.map Grid.ofRows
private theorem box17503_13_gram330_run8_eq : (box17503_13_gram330_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a0)) = box17503_13_gram330_run8 := by decide +kernel

private def box17503_13_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram330_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a0))).map Grid.toRows)
private def box17503_13_gram330_run16 : Option (Grid 11) := box17503_13_gram330_run16Rows.map Grid.ofRows
private theorem box17503_13_gram330_run16_eq : (box17503_13_gram330_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a0)) = box17503_13_gram330_run16 := by decide +kernel

private def box17503_13_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram330_run16.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_13_gram330_run24 : Option (Grid 11) := box17503_13_gram330_run24Rows.map Grid.ofRows
private theorem box17503_13_gram330_run24_eq : (box17503_13_gram330_run16.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_13_gram330_run24 := by decide +kernel

private theorem box17503_13_gram330_run : box17503_13_gram328_right.bind (run row17503Orientation.signs 26 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a051a89184908384a140a19381a0818031) = box17503_13_gram330_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a051a89184908384a140a19381a0818031 box17503_13_gram330_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a0 box17503_13_gram330_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a772969276a28597a192a1a251725182a0 box17503_13_gram330_run16_eq (box17503_13_gram330_run24_eq)))

def box17503_13_gram330 : Tree 11 := .close 26 0x21a921a772969276a28597a192a1a251725182a021a0a980a285908475a190a1a98182a051a89184908384a140a19381a0818031
private theorem box17503_13_gram330_checked : box17503_13_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram328_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram330_run (by decide +kernel)

def box17503_13_gram328 : Tree 11 := .split 3 0x512050a8a081 1 8 (140125040652363) box17503_13_gram329 box17503_13_gram330
private theorem box17503_13_gram328_checked : box17503_13_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram324_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram328_run box17503_13_gram328_left_eq box17503_13_gram328_right_eq box17503_13_gram329_checked box17503_13_gram330_checked

def box17503_13_gram324 : Tree 11 := .split 4 0xa041408191a484a1 8 10 (-138346814106351) box17503_13_gram325 box17503_13_gram328
private theorem box17503_13_gram324_checked : box17503_13_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram318_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram324_run box17503_13_gram324_left_eq box17503_13_gram324_right_eq box17503_13_gram325_checked box17503_13_gram328_checked

def box17503_13_gram318 : Tree 11 := .split 1 0x8031 1 10 (88835589508000) box17503_13_gram319 box17503_13_gram324
private theorem box17503_13_gram318_checked : box17503_13_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram310_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram318_run box17503_13_gram318_left_eq box17503_13_gram318_right_eq box17503_13_gram319_checked box17503_13_gram324_checked

def box17503_13_gram310 : Tree 11 := .split 2 0x82a5a285 1 8 (128102879811978) box17503_13_gram311 box17503_13_gram318
private theorem box17503_13_gram310_checked : box17503_13_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram309_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram310_run box17503_13_gram310_left_eq box17503_13_gram310_right_eq box17503_13_gram311_checked box17503_13_gram318_checked

private def box17503_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram309_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_13_gram331_run0 : Option (Grid 11) := box17503_13_gram331_run0Rows.map Grid.ofRows
private theorem box17503_13_gram331_run0_eq : (box17503_13_gram309_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_13_gram331_run0 := by decide +kernel

private theorem box17503_13_gram331_run : box17503_13_gram309_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_13_gram331_run0 :=
  box17503_13_gram331_run0_eq

private def box17503_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram331_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram331_left : Option (Grid 11) := box17503_13_gram331_leftRows.map Grid.ofRows
private theorem box17503_13_gram331_left_eq : splitChild? row17503Orientation.signs box17503_13_gram331_run0 0 0 1 8 (128102879811978) false = box17503_13_gram331_left := by decide +kernel

private def box17503_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram331_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram331_right : Option (Grid 11) := box17503_13_gram331_rightRows.map Grid.ofRows
private theorem box17503_13_gram331_right_eq : splitChild? row17503Orientation.signs box17503_13_gram331_run0 0 0 1 8 (128102879811978) true = box17503_13_gram331_right := by decide +kernel

private def box17503_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram331_left.bind (run row17503Orientation.signs 8 0x51a85183408153a870a8a381a08187318031))).map Grid.toRows)
private def box17503_13_gram332_run0 : Option (Grid 11) := box17503_13_gram332_run0Rows.map Grid.ofRows
private theorem box17503_13_gram332_run0_eq : (box17503_13_gram331_left.bind (run row17503Orientation.signs 8 0x51a85183408153a870a8a381a08187318031)) = box17503_13_gram332_run0 := by decide +kernel

private def box17503_13_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram332_run0.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_13_gram332_run8 : Option (Grid 11) := box17503_13_gram332_run8Rows.map Grid.ofRows
private theorem box17503_13_gram332_run8_eq : (box17503_13_gram332_run0.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_13_gram332_run8 := by decide +kernel

private theorem box17503_13_gram332_run : box17503_13_gram331_left.bind (run row17503Orientation.signs 9 0x51a85183408153a870a8a381a08187318031) = box17503_13_gram332_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a85183408153a870a8a381a08187318031 box17503_13_gram332_run0_eq (box17503_13_gram332_run8_eq)

private def box17503_13_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram332_run8 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram332_left : Option (Grid 11) := box17503_13_gram332_leftRows.map Grid.ofRows
private theorem box17503_13_gram332_left_eq : splitChild? row17503Orientation.signs box17503_13_gram332_run8 0 0 1 10 (88835589508000) false = box17503_13_gram332_left := by decide +kernel

private def box17503_13_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram332_run8 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram332_right : Option (Grid 11) := box17503_13_gram332_rightRows.map Grid.ofRows
private theorem box17503_13_gram332_right_eq : splitChild? row17503Orientation.signs box17503_13_gram332_run8 0 0 1 10 (88835589508000) true = box17503_13_gram332_right := by decide +kernel

private def box17503_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram332_left.bind (run row17503Orientation.signs 8 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a285918487a3a07384a182a1a381a081a371a251))).map Grid.toRows)
private def box17503_13_gram333_run0 : Option (Grid 11) := box17503_13_gram333_run0Rows.map Grid.ofRows
private theorem box17503_13_gram333_run0_eq : (box17503_13_gram332_left.bind (run row17503Orientation.signs 8 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a285918487a3a07384a182a1a381a081a371a251)) = box17503_13_gram333_run0 := by decide +kernel

private def box17503_13_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram333_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a2859184))).map Grid.toRows)
private def box17503_13_gram333_run8 : Option (Grid 11) := box17503_13_gram333_run8Rows.map Grid.ofRows
private theorem box17503_13_gram333_run8_eq : (box17503_13_gram333_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a2859184)) = box17503_13_gram333_run8 := by decide +kernel

private def box17503_13_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram333_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a1978182a021a0a980))).map Grid.toRows)
private def box17503_13_gram333_run16 : Option (Grid 11) := box17503_13_gram333_run16Rows.map Grid.ofRows
private theorem box17503_13_gram333_run16_eq : (box17503_13_gram333_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a1978182a021a0a980)) = box17503_13_gram333_run16 := by decide +kernel

private theorem box17503_13_gram333_run : box17503_13_gram332_left.bind (run row17503Orientation.signs 24 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a285918487a3a07384a182a1a381a081a371a251) = box17503_13_gram333_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a285918487a3a07384a182a1a381a081a371a251 box17503_13_gram333_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a2859184 box17503_13_gram333_run8_eq (box17503_13_gram333_run16_eq))

def box17503_13_gram333 : Tree 11 := .close 24 0x9276728575a192a1978182a021a0a980a087a28587a182a075a870a8a285918487a3a07384a182a1a381a081a371a251
private theorem box17503_13_gram333_checked : box17503_13_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram332_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram333_run (by decide +kernel)

private def box17503_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram332_right.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1408184a075a851a887a384a1a081a371))).map Grid.toRows)
private def box17503_13_gram334_run0 : Option (Grid 11) := box17503_13_gram334_run0Rows.map Grid.ofRows
private theorem box17503_13_gram334_run0_eq : (box17503_13_gram332_right.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1408184a075a851a887a384a1a081a371)) = box17503_13_gram334_run0 := by decide +kernel

private def box17503_13_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram334_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1))).map Grid.toRows)
private def box17503_13_gram334_run8 : Option (Grid 11) := box17503_13_gram334_run8Rows.map Grid.ofRows
private theorem box17503_13_gram334_run8_eq : (box17503_13_gram334_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1)) = box17503_13_gram334_run8 := by decide +kernel

private def box17503_13_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram334_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a251904187317031))).map Grid.toRows)
private def box17503_13_gram334_run16 : Option (Grid 11) := box17503_13_gram334_run16Rows.map Grid.ofRows
private theorem box17503_13_gram334_run16_eq : (box17503_13_gram334_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a251904187317031)) = box17503_13_gram334_run16 := by decide +kernel

private def box17503_13_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram334_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a285918490849043))).map Grid.toRows)
private def box17503_13_gram334_run24 : Option (Grid 11) := box17503_13_gram334_run24Rows.map Grid.ofRows
private theorem box17503_13_gram334_run24_eq : (box17503_13_gram334_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a285918490849043)) = box17503_13_gram334_run24 := by decide +kernel

private def box17503_13_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram334_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0))).map Grid.toRows)
private def box17503_13_gram334_run32 : Option (Grid 11) := box17503_13_gram334_run32Rows.map Grid.ofRows
private theorem box17503_13_gram334_run32_eq : (box17503_13_gram334_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0)) = box17503_13_gram334_run32 := by decide +kernel

private def box17503_13_gram334_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram334_run32.bind (run row17503Orientation.signs 6 0xa52121a0a1205120a21021a9))).map Grid.toRows)
private def box17503_13_gram334_run40 : Option (Grid 11) := box17503_13_gram334_run40Rows.map Grid.ofRows
private theorem box17503_13_gram334_run40_eq : (box17503_13_gram334_run32.bind (run row17503Orientation.signs 6 0xa52121a0a1205120a21021a9)) = box17503_13_gram334_run40 := by decide +kernel

private theorem box17503_13_gram334_run : box17503_13_gram332_right.bind (run row17503Orientation.signs 46 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1408184a075a851a887a384a1a081a371) = box17503_13_gram334_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1408184a075a851a887a384a1a081a371 box17503_13_gram334_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1 box17503_13_gram334_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a251904187317031 box17503_13_gram334_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a285918490849043 box17503_13_gram334_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0 box17503_13_gram334_run32_eq (box17503_13_gram334_run40_eq)))))

def box17503_13_gram334 : Tree 11 := .close 46 0xa52121a0a1205120a21021a99276a2857285918475a1978184a082a0a98050a85187a087a28591849084904375a182a143814081a25190418731703184a05187a08791847183708387a175a1408184a075a851a887a384a1a081a371
private theorem box17503_13_gram334_checked : box17503_13_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram332_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram334_run (by decide +kernel)

def box17503_13_gram332 : Tree 11 := .split 9 0x51a85183408153a870a8a381a08187318031 1 10 (88835589508000) box17503_13_gram333 box17503_13_gram334
private theorem box17503_13_gram332_checked : box17503_13_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram331_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram332_run box17503_13_gram332_left_eq box17503_13_gram332_right_eq box17503_13_gram333_checked box17503_13_gram334_checked

private def box17503_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram331_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram335_run0 : Option (Grid 11) := box17503_13_gram335_run0Rows.map Grid.ofRows
private theorem box17503_13_gram335_run0_eq : (box17503_13_gram331_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram335_run0 := by decide +kernel

private theorem box17503_13_gram335_run : box17503_13_gram331_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram335_run0 :=
  box17503_13_gram335_run0_eq

private def box17503_13_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram335_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram335_left : Option (Grid 11) := box17503_13_gram335_leftRows.map Grid.ofRows
private theorem box17503_13_gram335_left_eq : splitChild? row17503Orientation.signs box17503_13_gram335_run0 0 0 1 10 (88835589508000) false = box17503_13_gram335_left := by decide +kernel

private def box17503_13_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram335_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram335_right : Option (Grid 11) := box17503_13_gram335_rightRows.map Grid.ofRows
private theorem box17503_13_gram335_right_eq : splitChild? row17503Orientation.signs box17503_13_gram335_run0 0 0 1 10 (88835589508000) true = box17503_13_gram335_right := by decide +kernel

private def box17503_13_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram335_left.bind (run row17503Orientation.signs 8 0xa251518775a175a851a8a0875183708387a1408153a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_13_gram336_run0 : Option (Grid 11) := box17503_13_gram336_run0Rows.map Grid.ofRows
private theorem box17503_13_gram336_run0_eq : (box17503_13_gram335_left.bind (run row17503Orientation.signs 8 0xa251518775a175a851a8a0875183708387a1408153a887a384a1a381a081a371)) = box17503_13_gram336_run0 := by decide +kernel

private def box17503_13_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram336_run0.bind (run row17503Orientation.signs 8 0xa251518775a175a851a8a08751837083))).map Grid.toRows)
private def box17503_13_gram336_run8 : Option (Grid 11) := box17503_13_gram336_run8Rows.map Grid.ofRows
private theorem box17503_13_gram336_run8_eq : (box17503_13_gram336_run0.bind (run row17503Orientation.signs 8 0xa251518775a175a851a8a08751837083)) = box17503_13_gram336_run8 := by decide +kernel

private theorem box17503_13_gram336_run : box17503_13_gram335_left.bind (run row17503Orientation.signs 16 0xa251518775a175a851a8a0875183708387a1408153a887a384a1a381a081a371) = box17503_13_gram336_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251518775a175a851a8a0875183708387a1408153a887a384a1a381a081a371 box17503_13_gram336_run0_eq (box17503_13_gram336_run8_eq)

private def box17503_13_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram336_run8 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram336_left : Option (Grid 11) := box17503_13_gram336_leftRows.map Grid.ofRows
private theorem box17503_13_gram336_left_eq : splitChild? row17503Orientation.signs box17503_13_gram336_run8 0 0 8 10 (-113591201807177) false = box17503_13_gram336_left := by decide +kernel

private def box17503_13_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram336_run8 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram336_right : Option (Grid 11) := box17503_13_gram336_rightRows.map Grid.ofRows
private theorem box17503_13_gram336_right_eq : splitChild? row17503Orientation.signs box17503_13_gram336_run8 0 0 8 10 (-113591201807177) true = box17503_13_gram336_right := by decide +kernel

private def box17503_13_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram336_left.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728592a1a981978182a021a0a28582a082a59184a08184a0))).map Grid.toRows)
private def box17503_13_gram337_run0 : Option (Grid 11) := box17503_13_gram337_run0Rows.map Grid.ofRows
private theorem box17503_13_gram337_run0_eq : (box17503_13_gram336_left.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728592a1a981978182a021a0a28582a082a59184a08184a0)) = box17503_13_gram337_run0 := by decide +kernel

private def box17503_13_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram337_run0.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728592a1a9819781))).map Grid.toRows)
private def box17503_13_gram337_run8 : Option (Grid 11) := box17503_13_gram337_run8Rows.map Grid.ofRows
private theorem box17503_13_gram337_run8_eq : (box17503_13_gram337_run0.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728592a1a9819781)) = box17503_13_gram337_run8 := by decide +kernel

private def box17503_13_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram337_run8.bind (run row17503Orientation.signs 3 0xa42142a021a0))).map Grid.toRows)
private def box17503_13_gram337_run16 : Option (Grid 11) := box17503_13_gram337_run16Rows.map Grid.ofRows
private theorem box17503_13_gram337_run16_eq : (box17503_13_gram337_run8.bind (run row17503Orientation.signs 3 0xa42142a021a0)) = box17503_13_gram337_run16 := by decide +kernel

private theorem box17503_13_gram337_run : box17503_13_gram336_left.bind (run row17503Orientation.signs 19 0xa42142a021a021a942989276a285728592a1a981978182a021a0a28582a082a59184a08184a0) = box17503_13_gram337_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa42142a021a021a942989276a285728592a1a981978182a021a0a28582a082a59184a08184a0 box17503_13_gram337_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa42142a021a021a942989276a285728592a1a9819781 box17503_13_gram337_run8_eq (box17503_13_gram337_run16_eq))

def box17503_13_gram337 : Tree 11 := .close 19 0xa42142a021a021a942989276a285728592a1a981978182a021a0a28582a082a59184a08184a0
private theorem box17503_13_gram337_checked : box17503_13_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram336_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram337_run (by decide +kernel)

private def box17503_13_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram336_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a981978182a051a8a087a285918487a184a182a0))).map Grid.toRows)
private def box17503_13_gram338_run0 : Option (Grid 11) := box17503_13_gram338_run0Rows.map Grid.ofRows
private theorem box17503_13_gram338_run0_eq : (box17503_13_gram336_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a981978182a051a8a087a285918487a184a182a0)) = box17503_13_gram338_run0 := by decide +kernel

private def box17503_13_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram338_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a9819781))).map Grid.toRows)
private def box17503_13_gram338_run8 : Option (Grid 11) := box17503_13_gram338_run8Rows.map Grid.ofRows
private theorem box17503_13_gram338_run8_eq : (box17503_13_gram338_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a9819781)) = box17503_13_gram338_run8 := by decide +kernel

private theorem box17503_13_gram338_run : box17503_13_gram336_right.bind (run row17503Orientation.signs 16 0xa21021a99276a285728575a1a981978182a051a8a087a285918487a184a182a0) = box17503_13_gram338_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a285728575a1a981978182a051a8a087a285918487a184a182a0 box17503_13_gram338_run0_eq (box17503_13_gram338_run8_eq)

def box17503_13_gram338 : Tree 11 := .close 16 0xa21021a99276a285728575a1a981978182a051a8a087a285918487a184a182a0
private theorem box17503_13_gram338_checked : box17503_13_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram336_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram338_run (by decide +kernel)

def box17503_13_gram336 : Tree 11 := .split 16 0xa251518775a175a851a8a0875183708387a1408153a887a384a1a381a081a371 8 10 (-113591201807177) box17503_13_gram337 box17503_13_gram338
private theorem box17503_13_gram336_checked : box17503_13_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram335_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram336_run box17503_13_gram336_left_eq box17503_13_gram336_right_eq box17503_13_gram337_checked box17503_13_gram338_checked

private def box17503_13_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram335_right.bind (run row17503Orientation.signs 3 0x408151a484a1))).map Grid.toRows)
private def box17503_13_gram339_run0 : Option (Grid 11) := box17503_13_gram339_run0Rows.map Grid.ofRows
private theorem box17503_13_gram339_run0_eq : (box17503_13_gram335_right.bind (run row17503Orientation.signs 3 0x408151a484a1)) = box17503_13_gram339_run0 := by decide +kernel

private theorem box17503_13_gram339_run : box17503_13_gram335_right.bind (run row17503Orientation.signs 3 0x408151a484a1) = box17503_13_gram339_run0 :=
  box17503_13_gram339_run0_eq

private def box17503_13_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram339_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram339_left : Option (Grid 11) := box17503_13_gram339_leftRows.map Grid.ofRows
private theorem box17503_13_gram339_left_eq : splitChild? row17503Orientation.signs box17503_13_gram339_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram339_left := by decide +kernel

private def box17503_13_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram339_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram339_right : Option (Grid 11) := box17503_13_gram339_rightRows.map Grid.ofRows
private theorem box17503_13_gram339_right_eq : splitChild? row17503Orientation.signs box17503_13_gram339_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram339_right := by decide +kernel

private def box17503_13_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram339_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a850a8a381a081))).map Grid.toRows)
private def box17503_13_gram340_run0 : Option (Grid 11) := box17503_13_gram340_run0Rows.map Grid.ofRows
private theorem box17503_13_gram340_run0_eq : (box17503_13_gram339_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a850a8a381a081)) = box17503_13_gram340_run0 := by decide +kernel

private def box17503_13_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram340_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251))).map Grid.toRows)
private def box17503_13_gram340_run8 : Option (Grid 11) := box17503_13_gram340_run8Rows.map Grid.ofRows
private theorem box17503_13_gram340_run8_eq : (box17503_13_gram340_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251)) = box17503_13_gram340_run8 := by decide +kernel

private def box17503_13_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram340_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a19276a285))).map Grid.toRows)
private def box17503_13_gram340_run16 : Option (Grid 11) := box17503_13_gram340_run16Rows.map Grid.ofRows
private theorem box17503_13_gram340_run16_eq : (box17503_13_gram340_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a19276a285)) = box17503_13_gram340_run16 := by decide +kernel

private def box17503_13_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram340_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_13_gram340_run24 : Option (Grid 11) := box17503_13_gram340_run24Rows.map Grid.ofRows
private theorem box17503_13_gram340_run24_eq : (box17503_13_gram340_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_13_gram340_run24 := by decide +kernel

private theorem box17503_13_gram340_run : box17503_13_gram339_left.bind (run row17503Orientation.signs 27 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a850a8a381a081) = box17503_13_gram340_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a850a8a381a081 box17503_13_gram340_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251 box17503_13_gram340_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a190a1a941927691a272a19276a285 box17503_13_gram340_run16_eq (box17503_13_gram340_run24_eq)))

def box17503_13_gram340 : Tree 11 := .close 27 0x809490a2905292a190a1a941927691a272a19276a28572a182a021a0a28582a0a28582a0a251a98051a85183904153a850a8a381a081
private theorem box17503_13_gram340_checked : box17503_13_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram339_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram340_run (by decide +kernel)

private def box17503_13_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram339_right.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a14081a25184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram341_run0 : Option (Grid 11) := box17503_13_gram341_run0Rows.map Grid.ofRows
private theorem box17503_13_gram341_run0_eq : (box17503_13_gram339_right.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a14081a25184a051a887a384a1a381a081)) = box17503_13_gram341_run0 := by decide +kernel

private def box17503_13_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram341_run0.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a1))).map Grid.toRows)
private def box17503_13_gram341_run8 : Option (Grid 11) := box17503_13_gram341_run8Rows.map Grid.ofRows
private theorem box17503_13_gram341_run8_eq : (box17503_13_gram341_run0.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a1)) = box17503_13_gram341_run8 := by decide +kernel

private def box17503_13_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram341_run8.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a285728592a1a9819781))).map Grid.toRows)
private def box17503_13_gram341_run16 : Option (Grid 11) := box17503_13_gram341_run16Rows.map Grid.ofRows
private theorem box17503_13_gram341_run16_eq : (box17503_13_gram341_run8.bind (run row17503Orientation.signs 8 0xa14242a021a042989276a285728592a1a9819781)) = box17503_13_gram341_run16 := by decide +kernel

private def box17503_13_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram341_run16.bind (run row17503Orientation.signs 2 0xa14242a0))).map Grid.toRows)
private def box17503_13_gram341_run24 : Option (Grid 11) := box17503_13_gram341_run24Rows.map Grid.ofRows
private theorem box17503_13_gram341_run24_eq : (box17503_13_gram341_run16.bind (run row17503Orientation.signs 2 0xa14242a0)) = box17503_13_gram341_run24 := by decide +kernel

private theorem box17503_13_gram341_run : box17503_13_gram339_right.bind (run row17503Orientation.signs 26 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a14081a25184a051a887a384a1a381a081) = box17503_13_gram341_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a14081a25184a051a887a384a1a381a081 box17503_13_gram341_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a1 box17503_13_gram341_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa14242a021a042989276a285728592a1a9819781 box17503_13_gram341_run16_eq (box17503_13_gram341_run24_eq)))

def box17503_13_gram341 : Tree 11 := .close 26 0xa14242a021a042989276a285728592a1a981978182a021a0a285918484a082a087a175a14081a25184a051a887a384a1a381a081
private theorem box17503_13_gram341_checked : box17503_13_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram339_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram341_run (by decide +kernel)

def box17503_13_gram339 : Tree 11 := .split 3 0x408151a484a1 8 10 (-113591201807177) box17503_13_gram340 box17503_13_gram341
private theorem box17503_13_gram339_checked : box17503_13_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram335_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram339_run box17503_13_gram339_left_eq box17503_13_gram339_right_eq box17503_13_gram340_checked box17503_13_gram341_checked

def box17503_13_gram335 : Tree 11 := .split 1 0x8031 1 10 (88835589508000) box17503_13_gram336 box17503_13_gram339
private theorem box17503_13_gram335_checked : box17503_13_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram331_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram335_run box17503_13_gram335_left_eq box17503_13_gram335_right_eq box17503_13_gram336_checked box17503_13_gram339_checked

def box17503_13_gram331 : Tree 11 := .split 3 0xa041408184a1 1 8 (128102879811978) box17503_13_gram332 box17503_13_gram335
private theorem box17503_13_gram331_checked : box17503_13_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram309_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram331_run box17503_13_gram331_left_eq box17503_13_gram331_right_eq box17503_13_gram332_checked box17503_13_gram335_checked

def box17503_13_gram309 : Tree 11 := .split 0 0x0 8 10 (-125969007956764) box17503_13_gram310 box17503_13_gram331
theorem box17503_13_gram309_checked : box17503_13_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram293_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram309_run box17503_13_gram309_left_eq box17503_13_gram309_right_eq box17503_13_gram310_checked box17503_13_gram331_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
