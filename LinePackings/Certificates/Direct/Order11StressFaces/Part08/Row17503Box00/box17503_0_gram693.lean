module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_0_gram693_run : box17503_0_gram692_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram692_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram692_left

private def box17503_0_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram692_left 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram693_left : Option (Grid 11) := box17503_0_gram693_leftRows.map Grid.ofRows
private theorem box17503_0_gram693_left_eq : splitChild? row17503Orientation.signs box17503_0_gram692_left 0 0 8 10 (-64583784694398) false = box17503_0_gram693_left := by decide +kernel

private def box17503_0_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram692_left 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram693_right : Option (Grid 11) := box17503_0_gram693_rightRows.map Grid.ofRows
private theorem box17503_0_gram693_right_eq : splitChild? row17503Orientation.signs box17503_0_gram692_left 0 0 8 10 (-64583784694398) true = box17503_0_gram693_right := by decide +kernel

private theorem box17503_0_gram694_run : box17503_0_gram693_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram693_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram693_left

private def box17503_0_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram693_left 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram694_left : Option (Grid 11) := box17503_0_gram694_leftRows.map Grid.ofRows
private theorem box17503_0_gram694_left_eq : splitChild? row17503Orientation.signs box17503_0_gram693_left 0 0 1 8 (119229662738392) false = box17503_0_gram694_left := by decide +kernel

private def box17503_0_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram693_left 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram694_right : Option (Grid 11) := box17503_0_gram694_rightRows.map Grid.ofRows
private theorem box17503_0_gram694_right_eq : splitChild? row17503Orientation.signs box17503_0_gram693_left 0 0 1 8 (119229662738392) true = box17503_0_gram694_right := by decide +kernel

private def box17503_0_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram694_left.bind (run row17503Orientation.signs 5 0x904191a440a1a0818031))).map Grid.toRows)
private def box17503_0_gram695_run0 : Option (Grid 11) := box17503_0_gram695_run0Rows.map Grid.ofRows
private theorem box17503_0_gram695_run0_eq : (box17503_0_gram694_left.bind (run row17503Orientation.signs 5 0x904191a440a1a0818031)) = box17503_0_gram695_run0 := by decide +kernel

private theorem box17503_0_gram695_run : box17503_0_gram694_left.bind (run row17503Orientation.signs 5 0x904191a440a1a0818031) = box17503_0_gram695_run0 :=
  box17503_0_gram695_run0_eq

private def box17503_0_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram695_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram695_left : Option (Grid 11) := box17503_0_gram695_leftRows.map Grid.ofRows
private theorem box17503_0_gram695_left_eq : splitChild? row17503Orientation.signs box17503_0_gram695_run0 0 0 1 10 (155628454705762) false = box17503_0_gram695_left := by decide +kernel

private def box17503_0_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram695_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram695_right : Option (Grid 11) := box17503_0_gram695_rightRows.map Grid.ofRows
private theorem box17503_0_gram695_right_eq : splitChild? row17503Orientation.signs box17503_0_gram695_run0 0 0 1 10 (155628454705762) true = box17503_0_gram695_right := by decide +kernel

private def box17503_0_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram695_left.bind (run row17503Orientation.signs 5 0xa25050a851a440a1a081))).map Grid.toRows)
private def box17503_0_gram696_run0 : Option (Grid 11) := box17503_0_gram696_run0Rows.map Grid.ofRows
private theorem box17503_0_gram696_run0_eq : (box17503_0_gram695_left.bind (run row17503Orientation.signs 5 0xa25050a851a440a1a081)) = box17503_0_gram696_run0 := by decide +kernel

private theorem box17503_0_gram696_run : box17503_0_gram695_left.bind (run row17503Orientation.signs 5 0xa25050a851a440a1a081) = box17503_0_gram696_run0 :=
  box17503_0_gram696_run0_eq

private def box17503_0_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram696_run0 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram696_left : Option (Grid 11) := box17503_0_gram696_leftRows.map Grid.ofRows
private theorem box17503_0_gram696_left_eq : splitChild? row17503Orientation.signs box17503_0_gram696_run0 0 0 8 10 (-77590166124593) false = box17503_0_gram696_left := by decide +kernel

private def box17503_0_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram696_run0 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram696_right : Option (Grid 11) := box17503_0_gram696_rightRows.map Grid.ofRows
private theorem box17503_0_gram696_right_eq : splitChild? row17503Orientation.signs box17503_0_gram696_run0 0 0 8 10 (-77590166124593) true = box17503_0_gram696_right := by decide +kernel

private def box17503_0_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram696_left.bind (run row17503Orientation.signs 8 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a250215053a851a850a882a591849084a38184a0))).map Grid.toRows)
private def box17503_0_gram697_run0 : Option (Grid 11) := box17503_0_gram697_run0Rows.map Grid.ofRows
private theorem box17503_0_gram697_run0_eq : (box17503_0_gram696_left.bind (run row17503Orientation.signs 8 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a250215053a851a850a882a591849084a38184a0)) = box17503_0_gram697_run0 := by decide +kernel

private def box17503_0_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram697_run0.bind (run row17503Orientation.signs 8 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a2502150))).map Grid.toRows)
private def box17503_0_gram697_run8 : Option (Grid 11) := box17503_0_gram697_run8Rows.map Grid.ofRows
private theorem box17503_0_gram697_run8_eq : (box17503_0_gram697_run0.bind (run row17503Orientation.signs 8 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a2502150)) = box17503_0_gram697_run8 := by decide +kernel

private def box17503_0_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram697_run8.bind (run row17503Orientation.signs 8 0x953292a13291938121a09180321021a9a985a28595439062605254a1))).map Grid.toRows)
private def box17503_0_gram697_run16 : Option (Grid 11) := box17503_0_gram697_run16Rows.map Grid.ofRows
private theorem box17503_0_gram697_run16_eq : (box17503_0_gram697_run8.bind (run row17503Orientation.signs 8 0x953292a13291938121a09180321021a9a985a28595439062605254a1)) = box17503_0_gram697_run16 := by decide +kernel

private def box17503_0_gram697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram697_run16.bind (run row17503Orientation.signs 6 0x953292a13291938121a09180))).map Grid.toRows)
private def box17503_0_gram697_run24 : Option (Grid 11) := box17503_0_gram697_run24Rows.map Grid.ofRows
private theorem box17503_0_gram697_run24_eq : (box17503_0_gram697_run16.bind (run row17503Orientation.signs 6 0x953292a13291938121a09180)) = box17503_0_gram697_run24 := by decide +kernel

private theorem box17503_0_gram697_run : box17503_0_gram696_left.bind (run row17503Orientation.signs 30 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a250215053a851a850a882a591849084a38184a0) = box17503_0_gram697_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a250215053a851a850a882a591849084a38184a0 box17503_0_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a2502150 box17503_0_gram697_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x953292a13291938121a09180321021a9a985a28595439062605254a1 box17503_0_gram697_run16_eq (box17503_0_gram697_run24_eq)))

def box17503_0_gram697 : Tree 11 := .close 30 0x953292a13291938121a09180321021a9a985a28595439062605254a192a1a98193814381a25182a0a250215053a851a850a882a591849084a38184a0
private theorem box17503_0_gram697_checked : box17503_0_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram696_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram697_run (by decide +kernel)

private def box17503_0_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram696_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859184908484a082a0))).map Grid.toRows)
private def box17503_0_gram698_run0 : Option (Grid 11) := box17503_0_gram698_run0Rows.map Grid.ofRows
private theorem box17503_0_gram698_run0_eq : (box17503_0_gram696_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859184908484a082a0)) = box17503_0_gram698_run0 := by decide +kernel

private def box17503_0_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram698_run0.bind (run row17503Orientation.signs 3 0x8094905292a1))).map Grid.toRows)
private def box17503_0_gram698_run8 : Option (Grid 11) := box17503_0_gram698_run8Rows.map Grid.ofRows
private theorem box17503_0_gram698_run8_eq : (box17503_0_gram698_run0.bind (run row17503Orientation.signs 3 0x8094905292a1)) = box17503_0_gram698_run8 := by decide +kernel

private theorem box17503_0_gram698_run : box17503_0_gram696_right.bind (run row17503Orientation.signs 11 0x8094905292a1a98121a09580a2859184908484a082a0) = box17503_0_gram698_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8094905292a1a98121a09580a2859184908484a082a0 box17503_0_gram698_run0_eq (box17503_0_gram698_run8_eq)

def box17503_0_gram698 : Tree 11 := .close 11 0x8094905292a1a98121a09580a2859184908484a082a0
private theorem box17503_0_gram698_checked : box17503_0_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram696_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram698_run (by decide +kernel)

def box17503_0_gram696 : Tree 11 := .split 5 0xa25050a851a440a1a081 8 10 (-77590166124593) box17503_0_gram697 box17503_0_gram698
private theorem box17503_0_gram696_checked : box17503_0_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram695_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram696_run box17503_0_gram696_left_eq box17503_0_gram696_right_eq box17503_0_gram697_checked box17503_0_gram698_checked

private def box17503_0_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram695_right.bind (run row17503Orientation.signs 8 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a1438184a082a0a250a31051a850a851a4a041))).map Grid.toRows)
private def box17503_0_gram699_run0 : Option (Grid 11) := box17503_0_gram699_run0Rows.map Grid.ofRows
private theorem box17503_0_gram699_run0_eq : (box17503_0_gram695_right.bind (run row17503Orientation.signs 8 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a1438184a082a0a250a31051a850a851a4a041)) = box17503_0_gram699_run0 := by decide +kernel

private def box17503_0_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram699_run0.bind (run row17503Orientation.signs 8 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a14381))).map Grid.toRows)
private def box17503_0_gram699_run8 : Option (Grid 11) := box17503_0_gram699_run8Rows.map Grid.ofRows
private theorem box17503_0_gram699_run8_eq : (box17503_0_gram699_run0.bind (run row17503Orientation.signs 8 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a14381)) = box17503_0_gram699_run8 := by decide +kernel

private def box17503_0_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram699_run8.bind (run row17503Orientation.signs 8 0x80949062603240a1a021321021a421a04298a2859285954342a19381))).map Grid.toRows)
private def box17503_0_gram699_run16 : Option (Grid 11) := box17503_0_gram699_run16Rows.map Grid.ofRows
private theorem box17503_0_gram699_run16_eq : (box17503_0_gram699_run8.bind (run row17503Orientation.signs 8 0x80949062603240a1a021321021a421a04298a2859285954342a19381)) = box17503_0_gram699_run16 := by decide +kernel

private def box17503_0_gram699_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram699_run16.bind (run row17503Orientation.signs 6 0x80949062603240a1a0213210))).map Grid.toRows)
private def box17503_0_gram699_run24 : Option (Grid 11) := box17503_0_gram699_run24Rows.map Grid.ofRows
private theorem box17503_0_gram699_run24_eq : (box17503_0_gram699_run16.bind (run row17503Orientation.signs 6 0x80949062603240a1a0213210)) = box17503_0_gram699_run24 := by decide +kernel

private theorem box17503_0_gram699_run : box17503_0_gram695_right.bind (run row17503Orientation.signs 30 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a1438184a082a0a250a31051a850a851a4a041) = box17503_0_gram699_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a1438184a082a0a250a31051a850a851a4a041 box17503_0_gram699_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a14381 box17503_0_gram699_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80949062603240a1a021321021a421a04298a2859285954342a19381 box17503_0_gram699_run16_eq (box17503_0_gram699_run24_eq)))

def box17503_0_gram699 : Tree 11 := .close 30 0x80949062603240a1a021321021a421a04298a2859285954342a1938182a042a021a053a8a285605254a1438184a082a0a250a31051a850a851a4a041
private theorem box17503_0_gram699_checked : box17503_0_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram695_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram699_run (by decide +kernel)

def box17503_0_gram695 : Tree 11 := .split 5 0x904191a440a1a0818031 1 10 (155628454705762) box17503_0_gram696 box17503_0_gram699
private theorem box17503_0_gram695_checked : box17503_0_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram694_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram695_run box17503_0_gram695_left_eq box17503_0_gram695_right_eq box17503_0_gram696_checked box17503_0_gram699_checked

private def box17503_0_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram694_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram700_run0 : Option (Grid 11) := box17503_0_gram700_run0Rows.map Grid.ofRows
private theorem box17503_0_gram700_run0_eq : (box17503_0_gram694_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram700_run0 := by decide +kernel

private theorem box17503_0_gram700_run : box17503_0_gram694_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram700_run0 :=
  box17503_0_gram700_run0_eq

private def box17503_0_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram700_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram700_left : Option (Grid 11) := box17503_0_gram700_leftRows.map Grid.ofRows
private theorem box17503_0_gram700_left_eq : splitChild? row17503Orientation.signs box17503_0_gram700_run0 0 0 1 10 (155628454705762) false = box17503_0_gram700_left := by decide +kernel

private def box17503_0_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram700_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram700_right : Option (Grid 11) := box17503_0_gram700_rightRows.map Grid.ofRows
private theorem box17503_0_gram700_right_eq : splitChild? row17503Orientation.signs box17503_0_gram700_run0 0 0 1 10 (155628454705762) true = box17503_0_gram700_right := by decide +kernel

private def box17503_0_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram700_left.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_0_gram701_run0 : Option (Grid 11) := box17503_0_gram701_run0Rows.map Grid.ofRows
private theorem box17503_0_gram701_run0_eq : (box17503_0_gram700_left.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_0_gram701_run0 := by decide +kernel

private theorem box17503_0_gram701_run : box17503_0_gram700_left.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_0_gram701_run0 :=
  box17503_0_gram701_run0_eq

private def box17503_0_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram701_run0 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram701_left : Option (Grid 11) := box17503_0_gram701_leftRows.map Grid.ofRows
private theorem box17503_0_gram701_left_eq : splitChild? row17503Orientation.signs box17503_0_gram701_run0 0 0 8 10 (-77590166124593) false = box17503_0_gram701_left := by decide +kernel

private def box17503_0_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram701_run0 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram701_right : Option (Grid 11) := box17503_0_gram701_rightRows.map Grid.ofRows
private theorem box17503_0_gram701_right_eq : splitChild? row17503Orientation.signs box17503_0_gram701_run0 0 0 8 10 (-77590166124593) true = box17503_0_gram701_right := by decide +kernel

private def box17503_0_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram701_left.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a251215053a851a850a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_0_gram702_run0 : Option (Grid 11) := box17503_0_gram702_run0Rows.map Grid.ofRows
private theorem box17503_0_gram702_run0_eq : (box17503_0_gram701_left.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a251215053a851a850a891a484a1a981a381a081)) = box17503_0_gram702_run0 := by decide +kernel

private def box17503_0_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram702_run0.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a2512150))).map Grid.toRows)
private def box17503_0_gram702_run8 : Option (Grid 11) := box17503_0_gram702_run8Rows.map Grid.ofRows
private theorem box17503_0_gram702_run8_eq : (box17503_0_gram702_run0.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a2512150)) = box17503_0_gram702_run8 := by decide +kernel

private def box17503_0_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram702_run8.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0))).map Grid.toRows)
private def box17503_0_gram702_run16 : Option (Grid 11) := box17503_0_gram702_run16Rows.map Grid.ofRows
private theorem box17503_0_gram702_run16_eq : (box17503_0_gram702_run8.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0)) = box17503_0_gram702_run16 := by decide +kernel

private def box17503_0_gram702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram702_run16.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a981))).map Grid.toRows)
private def box17503_0_gram702_run24 : Option (Grid 11) := box17503_0_gram702_run24Rows.map Grid.ofRows
private theorem box17503_0_gram702_run24_eq : (box17503_0_gram702_run16.bind (run row17503Orientation.signs 8 0x421021a94098a985a2859543905292a142a1a981)) = box17503_0_gram702_run24 := by decide +kernel

private def box17503_0_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram702_run24.bind (run row17503Orientation.signs 2 0x421021a9))).map Grid.toRows)
private def box17503_0_gram702_run32 : Option (Grid 11) := box17503_0_gram702_run32Rows.map Grid.ofRows
private theorem box17503_0_gram702_run32_eq : (box17503_0_gram702_run24.bind (run row17503Orientation.signs 2 0x421021a9)) = box17503_0_gram702_run32 := by decide +kernel

private theorem box17503_0_gram702_run : box17503_0_gram701_left.bind (run row17503Orientation.signs 34 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a251215053a851a850a891a484a1a981a381a081) = box17503_0_gram702_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a251215053a851a850a891a484a1a981a381a081 box17503_0_gram702_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a2512150 box17503_0_gram702_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0 box17503_0_gram702_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x421021a94098a985a2859543905292a142a1a981 box17503_0_gram702_run24_eq (box17503_0_gram702_run32_eq))))

def box17503_0_gram702 : Tree 11 := .close 34 0x421021a94098a985a2859543905292a142a1a9819381903182a042a021a0a28591a482a0a985954354a1938143814081a251215053a851a850a891a484a1a981a381a081
private theorem box17503_0_gram702_checked : box17503_0_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram701_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram702_run (by decide +kernel)

private def box17503_0_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram701_right.bind (run row17503Orientation.signs 8 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381a25153a851a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_0_gram703_run0 : Option (Grid 11) := box17503_0_gram703_run0Rows.map Grid.ofRows
private theorem box17503_0_gram703_run0_eq : (box17503_0_gram701_right.bind (run row17503Orientation.signs 8 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381a25153a851a850a8918484a140a1a081)) = box17503_0_gram703_run0 := by decide +kernel

private def box17503_0_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram703_run0.bind (run row17503Orientation.signs 8 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381))).map Grid.toRows)
private def box17503_0_gram703_run8 : Option (Grid 11) := box17503_0_gram703_run8Rows.map Grid.ofRows
private theorem box17503_0_gram703_run8_eq : (box17503_0_gram703_run0.bind (run row17503Orientation.signs 8 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381)) = box17503_0_gram703_run8 := by decide +kernel

private def box17503_0_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram703_run8.bind (run row17503Orientation.signs 8 0x841040989052928595439381903182a0))).map Grid.toRows)
private def box17503_0_gram703_run16 : Option (Grid 11) := box17503_0_gram703_run16Rows.map Grid.ofRows
private theorem box17503_0_gram703_run16_eq : (box17503_0_gram703_run8.bind (run row17503Orientation.signs 8 0x841040989052928595439381903182a0)) = box17503_0_gram703_run16 := by decide +kernel

private theorem box17503_0_gram703_run : box17503_0_gram701_right.bind (run row17503Orientation.signs 24 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381a25153a851a850a8918484a140a1a081) = box17503_0_gram703_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381a25153a851a850a8918484a140a1a081 box17503_0_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381 box17503_0_gram703_run8_eq (box17503_0_gram703_run16_eq))

def box17503_0_gram703 : Tree 11 := .close 24 0x841040989052928595439381903182a0a28591a482a0a985954354a193814381a25153a851a850a8918484a140a1a081
private theorem box17503_0_gram703_checked : box17503_0_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram701_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram703_run (by decide +kernel)

def box17503_0_gram701 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-77590166124593) box17503_0_gram702 box17503_0_gram703
private theorem box17503_0_gram701_checked : box17503_0_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram700_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram701_run box17503_0_gram701_left_eq box17503_0_gram701_right_eq box17503_0_gram702_checked box17503_0_gram703_checked

private def box17503_0_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram700_right.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a98151a891a4a981438153a891a451a440a1a371a041))).map Grid.toRows)
private def box17503_0_gram704_run0 : Option (Grid 11) := box17503_0_gram704_run0Rows.map Grid.ofRows
private theorem box17503_0_gram704_run0_eq : (box17503_0_gram700_right.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a98151a891a4a981438153a891a451a440a1a371a041)) = box17503_0_gram704_run0 := by decide +kernel

private def box17503_0_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram704_run0.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a98151a891a4))).map Grid.toRows)
private def box17503_0_gram704_run8 : Option (Grid 11) := box17503_0_gram704_run8Rows.map Grid.ofRows
private theorem box17503_0_gram704_run8_eq : (box17503_0_gram704_run0.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a98151a891a4)) = box17503_0_gram704_run8 := by decide +kernel

private theorem box17503_0_gram704_run : box17503_0_gram700_right.bind (run row17503Orientation.signs 16 0xa981938191a4504354a1a98151a891a4a981438153a891a451a440a1a371a041) = box17503_0_gram704_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa981938191a4504354a1a98151a891a4a981438153a891a451a440a1a371a041 box17503_0_gram704_run0_eq (box17503_0_gram704_run8_eq)

private def box17503_0_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram704_run8 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram704_left : Option (Grid 11) := box17503_0_gram704_leftRows.map Grid.ofRows
private theorem box17503_0_gram704_left_eq : splitChild? row17503Orientation.signs box17503_0_gram704_run8 0 0 8 10 (-77590166124593) false = box17503_0_gram704_left := by decide +kernel

private def box17503_0_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram704_run8 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram704_right : Option (Grid 11) := box17503_0_gram704_rightRows.map Grid.ofRows
private theorem box17503_0_gram704_right_eq : splitChild? row17503Orientation.signs box17503_0_gram704_run8 0 0 8 10 (-77590166124593) true = box17503_0_gram704_right := by decide +kernel

private def box17503_0_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram704_left.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a891a851a850a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_0_gram705_run0 : Option (Grid 11) := box17503_0_gram705_run0Rows.map Grid.ofRows
private theorem box17503_0_gram705_run0_eq : (box17503_0_gram704_left.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a891a851a850a891a484a1a981a381a081)) = box17503_0_gram705_run0 := by decide +kernel

private def box17503_0_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram705_run0.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a8))).map Grid.toRows)
private def box17503_0_gram705_run8 : Option (Grid 11) := box17503_0_gram705_run8Rows.map Grid.ofRows
private theorem box17503_0_gram705_run8_eq : (box17503_0_gram705_run0.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a8)) = box17503_0_gram705_run8 := by decide +kernel

private def box17503_0_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram705_run8.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985))).map Grid.toRows)
private def box17503_0_gram705_run16 : Option (Grid 11) := box17503_0_gram705_run16Rows.map Grid.ofRows
private theorem box17503_0_gram705_run16_eq : (box17503_0_gram705_run8.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985)) = box17503_0_gram705_run16 := by decide +kernel

private def box17503_0_gram705_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram705_run16.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a985))).map Grid.toRows)
private def box17503_0_gram705_run24 : Option (Grid 11) := box17503_0_gram705_run24Rows.map Grid.ofRows
private theorem box17503_0_gram705_run24_eq : (box17503_0_gram705_run16.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a985)) = box17503_0_gram705_run24 := by decide +kernel

private def box17503_0_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram705_run24.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a8))).map Grid.toRows)
private def box17503_0_gram705_run32 : Option (Grid 11) := box17503_0_gram705_run32Rows.map Grid.ofRows
private theorem box17503_0_gram705_run32_eq : (box17503_0_gram705_run24.bind (run row17503Orientation.signs 8 0x931091a49052a98193819231903195a8)) = box17503_0_gram705_run32 := by decide +kernel

private theorem box17503_0_gram705_run : box17503_0_gram704_left.bind (run row17503Orientation.signs 40 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a891a851a850a891a484a1a981a381a081) = box17503_0_gram705_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a891a851a850a891a484a1a981a381a081 box17503_0_gram705_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a8 box17503_0_gram705_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985 box17503_0_gram705_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a985 box17503_0_gram705_run24_eq (box17503_0_gram705_run32_eq))))

def box17503_0_gram705 : Tree 11 := .close 40 0x931091a49052a98193819231903195a891a8a98591a49543a981938191a8a98591a49543a98193814381321091a8a985954384a154a19381438184a0215053a891a851a850a891a484a1a981a381a081
private theorem box17503_0_gram705_checked : box17503_0_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram704_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram705_run (by decide +kernel)

private def box17503_0_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram704_right.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a14381a25153a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_0_gram706_run0 : Option (Grid 11) := box17503_0_gram706_run0Rows.map Grid.ofRows
private theorem box17503_0_gram706_run0_eq : (box17503_0_gram704_right.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a14381a25153a851a850a884a1a381a081)) = box17503_0_gram706_run0 := by decide +kernel

private def box17503_0_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram706_run0.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a1))).map Grid.toRows)
private def box17503_0_gram706_run8 : Option (Grid 11) := box17503_0_gram706_run8Rows.map Grid.ofRows
private theorem box17503_0_gram706_run8_eq : (box17503_0_gram706_run0.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a1)) = box17503_0_gram706_run8 := by decide +kernel

private def box17503_0_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram706_run8.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a9819381))).map Grid.toRows)
private def box17503_0_gram706_run16 : Option (Grid 11) := box17503_0_gram706_run16Rows.map Grid.ofRows
private theorem box17503_0_gram706_run16_eq : (box17503_0_gram706_run8.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a9819381)) = box17503_0_gram706_run16 := by decide +kernel

private def box17503_0_gram706_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram706_run16.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981))).map Grid.toRows)
private def box17503_0_gram706_run24 : Option (Grid 11) := box17503_0_gram706_run24Rows.map Grid.ofRows
private theorem box17503_0_gram706_run24_eq : (box17503_0_gram706_run16.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981)) = box17503_0_gram706_run24 := by decide +kernel

private def box17503_0_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram706_run24.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a981))).map Grid.toRows)
private def box17503_0_gram706_run32 : Option (Grid 11) := box17503_0_gram706_run32Rows.map Grid.ofRows
private theorem box17503_0_gram706_run32_eq : (box17503_0_gram706_run24.bind (run row17503Orientation.signs 8 0x421021a991a84098a98591a49543905292a1a981)) = box17503_0_gram706_run32 := by decide +kernel

private def box17503_0_gram706_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram706_run32.bind (run row17503Orientation.signs 2 0x421021a9))).map Grid.toRows)
private def box17503_0_gram706_run40 : Option (Grid 11) := box17503_0_gram706_run40Rows.map Grid.ofRows
private theorem box17503_0_gram706_run40_eq : (box17503_0_gram706_run32.bind (run row17503Orientation.signs 2 0x421021a9)) = box17503_0_gram706_run40 := by decide +kernel

private theorem box17503_0_gram706_run : box17503_0_gram704_right.bind (run row17503Orientation.signs 42 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a14381a25153a851a850a884a1a381a081) = box17503_0_gram706_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a14381a25153a851a850a884a1a381a081 box17503_0_gram706_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a1 box17503_0_gram706_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a9819381 box17503_0_gram706_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981 box17503_0_gram706_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x421021a991a84098a98591a49543905292a1a981 box17503_0_gram706_run32_eq (box17503_0_gram706_run40_eq)))))

def box17503_0_gram706 : Tree 11 := .close 42 0x421021a991a84098a98591a49543905292a1a9819381903191a8a98591a4954342a1a981938121a0a985a28591a49543a981938182a0a28591a4425182a0a985954354a14381a25153a851a850a884a1a381a081
private theorem box17503_0_gram706_checked : box17503_0_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram704_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram706_run (by decide +kernel)

def box17503_0_gram704 : Tree 11 := .split 16 0xa981938191a4504354a1a98151a891a4a981438153a891a451a440a1a371a041 8 10 (-77590166124593) box17503_0_gram705 box17503_0_gram706
private theorem box17503_0_gram704_checked : box17503_0_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram700_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram704_run box17503_0_gram704_left_eq box17503_0_gram704_right_eq box17503_0_gram705_checked box17503_0_gram706_checked

def box17503_0_gram700 : Tree 11 := .split 1 0x8031 1 10 (155628454705762) box17503_0_gram701 box17503_0_gram704
private theorem box17503_0_gram700_checked : box17503_0_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram694_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram700_run box17503_0_gram700_left_eq box17503_0_gram700_right_eq box17503_0_gram701_checked box17503_0_gram704_checked

def box17503_0_gram694 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram695 box17503_0_gram700
private theorem box17503_0_gram694_checked : box17503_0_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram693_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram694_run box17503_0_gram694_left_eq box17503_0_gram694_right_eq box17503_0_gram695_checked box17503_0_gram700_checked

private theorem box17503_0_gram707_run : box17503_0_gram693_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram693_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram693_right

private def box17503_0_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram693_right 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram707_left : Option (Grid 11) := box17503_0_gram707_leftRows.map Grid.ofRows
private theorem box17503_0_gram707_left_eq : splitChild? row17503Orientation.signs box17503_0_gram693_right 0 0 1 8 (119229662738392) false = box17503_0_gram707_left := by decide +kernel

private def box17503_0_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram693_right 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram707_right : Option (Grid 11) := box17503_0_gram707_rightRows.map Grid.ofRows
private theorem box17503_0_gram707_right_eq : splitChild? row17503Orientation.signs box17503_0_gram693_right 0 0 1 8 (119229662738392) true = box17503_0_gram707_right := by decide +kernel

private def box17503_0_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram707_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031))).map Grid.toRows)
private def box17503_0_gram708_run0 : Option (Grid 11) := box17503_0_gram708_run0Rows.map Grid.ofRows
private theorem box17503_0_gram708_run0_eq : (box17503_0_gram707_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031)) = box17503_0_gram708_run0 := by decide +kernel

private theorem box17503_0_gram708_run : box17503_0_gram707_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031) = box17503_0_gram708_run0 :=
  box17503_0_gram708_run0_eq

private def box17503_0_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram708_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram708_left : Option (Grid 11) := box17503_0_gram708_leftRows.map Grid.ofRows
private theorem box17503_0_gram708_left_eq : splitChild? row17503Orientation.signs box17503_0_gram708_run0 0 0 1 10 (155628454705762) false = box17503_0_gram708_left := by decide +kernel

private def box17503_0_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram708_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram708_right : Option (Grid 11) := box17503_0_gram708_rightRows.map Grid.ofRows
private theorem box17503_0_gram708_right_eq : splitChild? row17503Orientation.signs box17503_0_gram708_run0 0 0 1 10 (155628454705762) true = box17503_0_gram708_right := by decide +kernel

private def box17503_0_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram708_left.bind (run row17503Orientation.signs 8 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a081a34184a0))).map Grid.toRows)
private def box17503_0_gram709_run0 : Option (Grid 11) := box17503_0_gram709_run0Rows.map Grid.ofRows
private theorem box17503_0_gram709_run0_eq : (box17503_0_gram708_left.bind (run row17503Orientation.signs 8 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a081a34184a0)) = box17503_0_gram709_run0 := by decide +kernel

private def box17503_0_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram709_run0.bind (run row17503Orientation.signs 8 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a8))).map Grid.toRows)
private def box17503_0_gram709_run8 : Option (Grid 11) := box17503_0_gram709_run8Rows.map Grid.ofRows
private theorem box17503_0_gram709_run8_eq : (box17503_0_gram709_run0.bind (run row17503Orientation.signs 8 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a8)) = box17503_0_gram709_run8 := by decide +kernel

private def box17503_0_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram709_run8.bind (run row17503Orientation.signs 8 0x90529042923142a032a021a04298a285928591849084954354a1))).map Grid.toRows)
private def box17503_0_gram709_run16 : Option (Grid 11) := box17503_0_gram709_run16Rows.map Grid.ofRows
private theorem box17503_0_gram709_run16_eq : (box17503_0_gram709_run8.bind (run row17503Orientation.signs 8 0x90529042923142a032a021a04298a285928591849084954354a1)) = box17503_0_gram709_run16 := by decide +kernel

private def box17503_0_gram709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram709_run16.bind (run row17503Orientation.signs 5 0x90529042923142a032a0))).map Grid.toRows)
private def box17503_0_gram709_run24 : Option (Grid 11) := box17503_0_gram709_run24Rows.map Grid.ofRows
private theorem box17503_0_gram709_run24_eq : (box17503_0_gram709_run16.bind (run row17503Orientation.signs 5 0x90529042923142a032a0)) = box17503_0_gram709_run24 := by decide +kernel

private theorem box17503_0_gram709_run : box17503_0_gram708_left.bind (run row17503Orientation.signs 29 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a081a34184a0) = box17503_0_gram709_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a081a34184a0 box17503_0_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a8 box17503_0_gram709_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90529042923142a032a021a04298a285928591849084954354a1 box17503_0_gram709_run16_eq (box17503_0_gram709_run24_eq)))

def box17503_0_gram709 : Tree 11 := .close 29 0x90529042923142a032a021a04298a285928591849084954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a081a34184a0
private theorem box17503_0_gram709_checked : box17503_0_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram709_run (by decide +kernel)

private def box17503_0_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram708_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a49184a04184a0a310))).map Grid.toRows)
private def box17503_0_gram710_run0 : Option (Grid 11) := box17503_0_gram710_run0Rows.map Grid.ofRows
private theorem box17503_0_gram710_run0_eq : (box17503_0_gram708_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a49184a04184a0a310)) = box17503_0_gram710_run0 := by decide +kernel

private def box17503_0_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram710_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a3104310))).map Grid.toRows)
private def box17503_0_gram710_run8 : Option (Grid 11) := box17503_0_gram710_run8Rows.map Grid.ofRows
private theorem box17503_0_gram710_run8_eq : (box17503_0_gram710_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a3104310)) = box17503_0_gram710_run8 := by decide +kernel

private def box17503_0_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram710_run8.bind (run row17503Orientation.signs 5 0x80949052923132a021a0))).map Grid.toRows)
private def box17503_0_gram710_run16 : Option (Grid 11) := box17503_0_gram710_run16Rows.map Grid.ofRows
private theorem box17503_0_gram710_run16_eq : (box17503_0_gram710_run8.bind (run row17503Orientation.signs 5 0x80949052923132a021a0)) = box17503_0_gram710_run16 := by decide +kernel

private theorem box17503_0_gram710_run : box17503_0_gram708_right.bind (run row17503Orientation.signs 21 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a49184a04184a0a310) = box17503_0_gram710_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a49184a04184a0a310 box17503_0_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80949052923132a021a0a285954354a1938182a0a250a3104310 box17503_0_gram710_run8_eq (box17503_0_gram710_run16_eq))

def box17503_0_gram710 : Tree 11 := .close 21 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a49184a04184a0a310
private theorem box17503_0_gram710_checked : box17503_0_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram708_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram710_run (by decide +kernel)

def box17503_0_gram708 : Tree 11 := .split 4 0x904140a1a0818031 1 10 (155628454705762) box17503_0_gram709 box17503_0_gram710
private theorem box17503_0_gram708_checked : box17503_0_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram707_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram708_run box17503_0_gram708_left_eq box17503_0_gram708_right_eq box17503_0_gram709_checked box17503_0_gram710_checked

private def box17503_0_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram707_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_0_gram711_run0 : Option (Grid 11) := box17503_0_gram711_run0Rows.map Grid.ofRows
private theorem box17503_0_gram711_run0_eq : (box17503_0_gram707_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_0_gram711_run0 := by decide +kernel

private theorem box17503_0_gram711_run : box17503_0_gram707_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_0_gram711_run0 :=
  box17503_0_gram711_run0_eq

private def box17503_0_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram711_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram711_left : Option (Grid 11) := box17503_0_gram711_leftRows.map Grid.ofRows
private theorem box17503_0_gram711_left_eq : splitChild? row17503Orientation.signs box17503_0_gram711_run0 0 0 1 10 (155628454705762) false = box17503_0_gram711_left := by decide +kernel

private def box17503_0_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram711_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram711_right : Option (Grid 11) := box17503_0_gram711_rightRows.map Grid.ofRows
private theorem box17503_0_gram711_right_eq : splitChild? row17503Orientation.signs box17503_0_gram711_run0 0 0 1 10 (155628454705762) true = box17503_0_gram711_right := by decide +kernel

private def box17503_0_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram711_left.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a25153a851a851a4918484a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram712_run0 : Option (Grid 11) := box17503_0_gram712_run0Rows.map Grid.ofRows
private theorem box17503_0_gram712_run0_eq : (box17503_0_gram711_left.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a25153a851a851a4918484a140a1a381a081)) = box17503_0_gram712_run0 := by decide +kernel

private def box17503_0_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram712_run0.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a251))).map Grid.toRows)
private def box17503_0_gram712_run8 : Option (Grid 11) := box17503_0_gram712_run8Rows.map Grid.ofRows
private theorem box17503_0_gram712_run8_eq : (box17503_0_gram712_run0.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a251)) = box17503_0_gram712_run8 := by decide +kernel

private def box17503_0_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram712_run8.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a0))).map Grid.toRows)
private def box17503_0_gram712_run16 : Option (Grid 11) := box17503_0_gram712_run16Rows.map Grid.ofRows
private theorem box17503_0_gram712_run16_eq : (box17503_0_gram712_run8.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a0)) = box17503_0_gram712_run16 := by decide +kernel

private def box17503_0_gram712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram712_run16.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a982))).map Grid.toRows)
private def box17503_0_gram712_run24 : Option (Grid 11) := box17503_0_gram712_run24Rows.map Grid.ofRows
private theorem box17503_0_gram712_run24_eq : (box17503_0_gram712_run16.bind (run row17503Orientation.signs 8 0x934242a193813210429891a421a482949243a982)) = box17503_0_gram712_run24 := by decide +kernel

private def box17503_0_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram712_run24.bind (run row17503Orientation.signs 2 0x934242a1))).map Grid.toRows)
private def box17503_0_gram712_run32 : Option (Grid 11) := box17503_0_gram712_run32Rows.map Grid.ofRows
private theorem box17503_0_gram712_run32_eq : (box17503_0_gram712_run24.bind (run row17503Orientation.signs 2 0x934242a1)) = box17503_0_gram712_run32 := by decide +kernel

private theorem box17503_0_gram712_run : box17503_0_gram711_left.bind (run row17503Orientation.signs 34 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a25153a851a851a4918484a140a1a381a081) = box17503_0_gram712_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a25153a851a851a4918484a140a1a381a081 box17503_0_gram712_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a251 box17503_0_gram712_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a0 box17503_0_gram712_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x934242a193813210429891a421a482949243a982 box17503_0_gram712_run24_eq (box17503_0_gram712_run32_eq))))

def box17503_0_gram712 : Tree 11 := .close 34 0x934242a193813210429891a421a482949243a98242a121a0324032a84298a285928582a042a0a28582a0954354a193814381a25153a851a851a4918484a140a1a381a081
private theorem box17503_0_gram712_checked : box17503_0_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram711_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram712_run (by decide +kernel)

private def box17503_0_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram711_right.bind (run row17503Orientation.signs 8 0x82a0a285903182a093814381a25151a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_0_gram713_run0 : Option (Grid 11) := box17503_0_gram713_run0Rows.map Grid.ofRows
private theorem box17503_0_gram713_run0_eq : (box17503_0_gram711_right.bind (run row17503Orientation.signs 8 0x82a0a285903182a093814381a25151a851a4918484a140a1a041)) = box17503_0_gram713_run0 := by decide +kernel

private def box17503_0_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram713_run0.bind (run row17503Orientation.signs 5 0x82a0a285903182a09381))).map Grid.toRows)
private def box17503_0_gram713_run8 : Option (Grid 11) := box17503_0_gram713_run8Rows.map Grid.ofRows
private theorem box17503_0_gram713_run8_eq : (box17503_0_gram713_run0.bind (run row17503Orientation.signs 5 0x82a0a285903182a09381)) = box17503_0_gram713_run8 := by decide +kernel

private theorem box17503_0_gram713_run : box17503_0_gram711_right.bind (run row17503Orientation.signs 13 0x82a0a285903182a093814381a25151a851a4918484a140a1a041) = box17503_0_gram713_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0a285903182a093814381a25151a851a4918484a140a1a041 box17503_0_gram713_run0_eq (box17503_0_gram713_run8_eq)

private def box17503_0_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram713_run8 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram713_left : Option (Grid 11) := box17503_0_gram713_leftRows.map Grid.ofRows
private theorem box17503_0_gram713_left_eq : splitChild? row17503Orientation.signs box17503_0_gram713_run8 0 0 8 10 (-51577403264203) false = box17503_0_gram713_left := by decide +kernel

private def box17503_0_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram713_run8 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram713_right : Option (Grid 11) := box17503_0_gram713_rightRows.map Grid.ofRows
private theorem box17503_0_gram713_right_eq : splitChild? row17503Orientation.signs box17503_0_gram713_run8 0 0 8 10 (-51577403264203) true = box17503_0_gram713_right := by decide +kernel

private def box17503_0_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram713_left.bind (run row17503Orientation.signs 8 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543605254a153a851a850a8a285a981a381))).map Grid.toRows)
private def box17503_0_gram714_run0 : Option (Grid 11) := box17503_0_gram714_run0Rows.map Grid.ofRows
private theorem box17503_0_gram714_run0_eq : (box17503_0_gram713_left.bind (run row17503Orientation.signs 8 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543605254a153a851a850a8a285a981a381)) = box17503_0_gram714_run0 := by decide +kernel

private def box17503_0_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram714_run0.bind (run row17503Orientation.signs 8 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543))).map Grid.toRows)
private def box17503_0_gram714_run8 : Option (Grid 11) := box17503_0_gram714_run8Rows.map Grid.ofRows
private theorem box17503_0_gram714_run8_eq : (box17503_0_gram714_run0.bind (run row17503Orientation.signs 8 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543)) = box17503_0_gram714_run8 := by decide +kernel

private def box17503_0_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram714_run8.bind (run row17503Orientation.signs 8 0x976197319721932121a03210619821987296928591a49543))).map Grid.toRows)
private def box17503_0_gram714_run16 : Option (Grid 11) := box17503_0_gram714_run16Rows.map Grid.ofRows
private theorem box17503_0_gram714_run16_eq : (box17503_0_gram714_run8.bind (run row17503Orientation.signs 8 0x976197319721932121a03210619821987296928591a49543)) = box17503_0_gram714_run16 := by decide +kernel

private def box17503_0_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram714_run16.bind (run row17503Orientation.signs 4 0x9761973197219321))).map Grid.toRows)
private def box17503_0_gram714_run24 : Option (Grid 11) := box17503_0_gram714_run24Rows.map Grid.ofRows
private theorem box17503_0_gram714_run24_eq : (box17503_0_gram714_run16.bind (run row17503Orientation.signs 4 0x9761973197219321)) = box17503_0_gram714_run24 := by decide +kernel

private theorem box17503_0_gram714_run : box17503_0_gram713_left.bind (run row17503Orientation.signs 28 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543605254a153a851a850a8a285a981a381) = box17503_0_gram714_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543605254a153a851a850a8a285a981a381 box17503_0_gram714_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543 box17503_0_gram714_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x976197319721932121a03210619821987296928591a49543 box17503_0_gram714_run16_eq (box17503_0_gram714_run24_eq)))

def box17503_0_gram714 : Tree 11 := .close 28 0x976197319721932121a03210619821987296928591a49543a041a980431040989052612092859543605254a153a851a850a8a285a981a381
private theorem box17503_0_gram714_checked : box17503_0_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram713_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram714_run (by decide +kernel)

private def box17503_0_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram713_right.bind (run row17503Orientation.signs 8 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_0_gram715_run0 : Option (Grid 11) := box17503_0_gram715_run0Rows.map Grid.ofRows
private theorem box17503_0_gram715_run0_eq : (box17503_0_gram713_right.bind (run row17503Orientation.signs 8 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_0_gram715_run0 := by decide +kernel

private def box17503_0_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram715_run0.bind (run row17503Orientation.signs 8 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8))).map Grid.toRows)
private def box17503_0_gram715_run8 : Option (Grid 11) := box17503_0_gram715_run8Rows.map Grid.ofRows
private theorem box17503_0_gram715_run8_eq : (box17503_0_gram715_run0.bind (run row17503Orientation.signs 8 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8)) = box17503_0_gram715_run8 := by decide +kernel

private def box17503_0_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram715_run8.bind (run row17503Orientation.signs 8 0x9052504290814298928591a49543a98254a192a1))).map Grid.toRows)
private def box17503_0_gram715_run16 : Option (Grid 11) := box17503_0_gram715_run16Rows.map Grid.ofRows
private theorem box17503_0_gram715_run16_eq : (box17503_0_gram715_run8.bind (run row17503Orientation.signs 8 0x9052504290814298928591a49543a98254a192a1)) = box17503_0_gram715_run16 := by decide +kernel

private def box17503_0_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram715_run16.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_0_gram715_run24 : Option (Grid 11) := box17503_0_gram715_run24Rows.map Grid.ofRows
private theorem box17503_0_gram715_run24_eq : (box17503_0_gram715_run16.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_0_gram715_run24 := by decide +kernel

private theorem box17503_0_gram715_run : box17503_0_gram713_right.bind (run row17503Orientation.signs 26 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_0_gram715_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_0_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8 box17503_0_gram715_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504290814298928591a49543a98254a192a1 box17503_0_gram715_run16_eq (box17503_0_gram715_run24_eq)))

def box17503_0_gram715 : Tree 11 := .close 26 0x9052504290814298928591a49543a98254a192a1a981938182a042a021a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_0_gram715_checked : box17503_0_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram713_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram715_run (by decide +kernel)

def box17503_0_gram713 : Tree 11 := .split 13 0x82a0a285903182a093814381a25151a851a4918484a140a1a041 8 10 (-51577403264203) box17503_0_gram714 box17503_0_gram715
private theorem box17503_0_gram713_checked : box17503_0_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram711_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram713_run box17503_0_gram713_left_eq box17503_0_gram713_right_eq box17503_0_gram714_checked box17503_0_gram715_checked

def box17503_0_gram711 : Tree 11 := .split 2 0xa0818031 1 10 (155628454705762) box17503_0_gram712 box17503_0_gram713
private theorem box17503_0_gram711_checked : box17503_0_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram707_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram711_run box17503_0_gram711_left_eq box17503_0_gram711_right_eq box17503_0_gram712_checked box17503_0_gram713_checked

def box17503_0_gram707 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram708 box17503_0_gram711
private theorem box17503_0_gram707_checked : box17503_0_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram693_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram707_run box17503_0_gram707_left_eq box17503_0_gram707_right_eq box17503_0_gram708_checked box17503_0_gram711_checked

def box17503_0_gram693 : Tree 11 := .split 0 0x0 8 10 (-64583784694398) box17503_0_gram694 box17503_0_gram707
theorem box17503_0_gram693_checked : box17503_0_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram692_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram693_run box17503_0_gram693_left_eq box17503_0_gram693_right_eq box17503_0_gram694_checked box17503_0_gram707_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
