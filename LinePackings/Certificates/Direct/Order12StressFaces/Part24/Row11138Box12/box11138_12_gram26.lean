module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12.Bounds

/-! # Gram checks for row 11138 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11138_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram0_right.bind (run row11138Orientation.signs 1 0x5476))).map Grid.toRows)
private def box11138_12_gram26_run0 : Option (Grid 12) := box11138_12_gram26_run0Rows.map Grid.ofRows
private theorem box11138_12_gram26_run0_eq : (box11138_12_gram0_right.bind (run row11138Orientation.signs 1 0x5476)) = box11138_12_gram26_run0 := by decide +kernel

private theorem box11138_12_gram26_run : box11138_12_gram0_right.bind (run row11138Orientation.signs 1 0x5476) = box11138_12_gram26_run0 :=
  box11138_12_gram26_run0_eq

private def box11138_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram26_run0 0 0 3 4 (104622441789191) false).map Grid.toRows)
private def box11138_12_gram26_left : Option (Grid 12) := box11138_12_gram26_leftRows.map Grid.ofRows
private theorem box11138_12_gram26_left_eq : splitChild? row11138Orientation.signs box11138_12_gram26_run0 0 0 3 4 (104622441789191) false = box11138_12_gram26_left := by decide +kernel

private def box11138_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram26_run0 0 0 3 4 (104622441789191) true).map Grid.toRows)
private def box11138_12_gram26_right : Option (Grid 12) := box11138_12_gram26_rightRows.map Grid.ofRows
private theorem box11138_12_gram26_right_eq : splitChild? row11138Orientation.signs box11138_12_gram26_run0 0 0 3 4 (104622441789191) true = box11138_12_gram26_right := by decide +kernel

private def box11138_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram26_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_12_gram27_run0 : Option (Grid 12) := box11138_12_gram27_run0Rows.map Grid.ofRows
private theorem box11138_12_gram27_run0_eq : (box11138_12_gram26_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_12_gram27_run0 := by decide +kernel

private theorem box11138_12_gram27_run : box11138_12_gram26_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_12_gram27_run0 :=
  box11138_12_gram27_run0_eq

private def box11138_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram27_run0 0 0 4 7 (-89529301071551) false).map Grid.toRows)
private def box11138_12_gram27_left : Option (Grid 12) := box11138_12_gram27_leftRows.map Grid.ofRows
private theorem box11138_12_gram27_left_eq : splitChild? row11138Orientation.signs box11138_12_gram27_run0 0 0 4 7 (-89529301071551) false = box11138_12_gram27_left := by decide +kernel

private def box11138_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram27_run0 0 0 4 7 (-89529301071551) true).map Grid.toRows)
private def box11138_12_gram27_right : Option (Grid 12) := box11138_12_gram27_rightRows.map Grid.ofRows
private theorem box11138_12_gram27_right_eq : splitChild? row11138Orientation.signs box11138_12_gram27_run0 0 0 4 7 (-89529301071551) true = box11138_12_gram27_right := by decide +kernel

private theorem box11138_12_gram28_run : box11138_12_gram27_left.bind (run row11138Orientation.signs 0 0x0) = box11138_12_gram27_left :=
  run_from_zero row11138Orientation.signs 0 box11138_12_gram27_left

private def box11138_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram27_left 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11138_12_gram28_left : Option (Grid 12) := box11138_12_gram28_leftRows.map Grid.ofRows
private theorem box11138_12_gram28_left_eq : splitChild? row11138Orientation.signs box11138_12_gram27_left 0 0 3 4 (65605301636824) false = box11138_12_gram28_left := by decide +kernel

private def box11138_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram27_left 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11138_12_gram28_right : Option (Grid 12) := box11138_12_gram28_rightRows.map Grid.ofRows
private theorem box11138_12_gram28_right_eq : splitChild? row11138Orientation.signs box11138_12_gram27_left 0 0 3 4 (65605301636824) true = box11138_12_gram28_right := by decide +kernel

private theorem box11138_12_gram29_run : box11138_12_gram28_left.bind (run row11138Orientation.signs 0 0x0) = box11138_12_gram28_left :=
  run_from_zero row11138Orientation.signs 0 box11138_12_gram28_left

private def box11138_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram28_left 0 0 4 7 (-109372842547733) false).map Grid.toRows)
private def box11138_12_gram29_left : Option (Grid 12) := box11138_12_gram29_leftRows.map Grid.ofRows
private theorem box11138_12_gram29_left_eq : splitChild? row11138Orientation.signs box11138_12_gram28_left 0 0 4 7 (-109372842547733) false = box11138_12_gram29_left := by decide +kernel

private def box11138_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram28_left 0 0 4 7 (-109372842547733) true).map Grid.toRows)
private def box11138_12_gram29_right : Option (Grid 12) := box11138_12_gram29_rightRows.map Grid.ofRows
private theorem box11138_12_gram29_right_eq : splitChild? row11138Orientation.signs box11138_12_gram28_left 0 0 4 7 (-109372842547733) true = box11138_12_gram29_right := by decide +kernel

private def box11138_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram29_left.bind (run row11138Orientation.signs 5 0xa296a964a67497647264))).map Grid.toRows)
private def box11138_12_gram30_run0 : Option (Grid 12) := box11138_12_gram30_run0Rows.map Grid.ofRows
private theorem box11138_12_gram30_run0_eq : (box11138_12_gram29_left.bind (run row11138Orientation.signs 5 0xa296a964a67497647264)) = box11138_12_gram30_run0 := by decide +kernel

private theorem box11138_12_gram30_run : box11138_12_gram29_left.bind (run row11138Orientation.signs 5 0xa296a964a67497647264) = box11138_12_gram30_run0 :=
  box11138_12_gram30_run0_eq

private def box11138_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram30_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11138_12_gram30_left : Option (Grid 12) := box11138_12_gram30_leftRows.map Grid.ofRows
private theorem box11138_12_gram30_left_eq : splitChild? row11138Orientation.signs box11138_12_gram30_run0 0 0 3 4 (46096731560641) false = box11138_12_gram30_left := by decide +kernel

private def box11138_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram30_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11138_12_gram30_right : Option (Grid 12) := box11138_12_gram30_rightRows.map Grid.ofRows
private theorem box11138_12_gram30_right_eq : splitChild? row11138Orientation.signs box11138_12_gram30_run0 0 0 3 4 (46096731560641) true = box11138_12_gram30_right := by decide +kernel

private def box11138_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram30_left.bind (run row11138Orientation.signs 26 0x71427132213032104276327472644273724321303210327472a3a2432130321032a9a39793749364213032766374324063a44031))).map Grid.toRows)
private def box11138_12_gram31_run0 : Option (Grid 12) := box11138_12_gram31_run0Rows.map Grid.ofRows
private theorem box11138_12_gram31_run0_eq : (box11138_12_gram30_left.bind (run row11138Orientation.signs 26 0x71427132213032104276327472644273724321303210327472a3a2432130321032a9a39793749364213032766374324063a44031)) = box11138_12_gram31_run0 := by decide +kernel

private theorem box11138_12_gram31_run : box11138_12_gram30_left.bind (run row11138Orientation.signs 26 0x71427132213032104276327472644273724321303210327472a3a2432130321032a9a39793749364213032766374324063a44031) = box11138_12_gram31_run0 :=
  box11138_12_gram31_run0_eq

def box11138_12_gram31 : Tree 12 := .close 26 0x71427132213032104276327472644273724321303210327472a3a2432130321032a9a39793749364213032766374324063a44031
private theorem box11138_12_gram31_checked : box11138_12_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram31_run (by decide +kernel)

private def box11138_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram30_right.bind (run row11138Orientation.signs 29 0x8642824084b998a7428682438043b482a87284628240826484738043846284a7a8638243634284a7427672a38273a863a2436342324063a44031))).map Grid.toRows)
private def box11138_12_gram32_run0 : Option (Grid 12) := box11138_12_gram32_run0Rows.map Grid.ofRows
private theorem box11138_12_gram32_run0_eq : (box11138_12_gram30_right.bind (run row11138Orientation.signs 29 0x8642824084b998a7428682438043b482a87284628240826484738043846284a7a8638243634284a7427672a38273a863a2436342324063a44031)) = box11138_12_gram32_run0 := by decide +kernel

private theorem box11138_12_gram32_run : box11138_12_gram30_right.bind (run row11138Orientation.signs 29 0x8642824084b998a7428682438043b482a87284628240826484738043846284a7a8638243634284a7427672a38273a863a2436342324063a44031) = box11138_12_gram32_run0 :=
  box11138_12_gram32_run0_eq

def box11138_12_gram32 : Tree 12 := .close 29 0x8642824084b998a7428682438043b482a87284628240826484738043846284a7a8638243634284a7427672a38273a863a2436342324063a44031
private theorem box11138_12_gram32_checked : box11138_12_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram32_run (by decide +kernel)

def box11138_12_gram30 : Tree 12 := .split 5 0xa296a964a67497647264 3 4 (46096731560641) box11138_12_gram31 box11138_12_gram32
private theorem box11138_12_gram30_checked : box11138_12_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram30_run box11138_12_gram30_left_eq box11138_12_gram30_right_eq box11138_12_gram31_checked box11138_12_gram32_checked

private def box11138_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram29_right.bind (run row11138Orientation.signs 20 0x4273321021964276327672a461a49274a17472642130a1974276327663a472a4a674917497647264))).map Grid.toRows)
private def box11138_12_gram33_run0 : Option (Grid 12) := box11138_12_gram33_run0Rows.map Grid.ofRows
private theorem box11138_12_gram33_run0_eq : (box11138_12_gram29_right.bind (run row11138Orientation.signs 20 0x4273321021964276327672a461a49274a17472642130a1974276327663a472a4a674917497647264)) = box11138_12_gram33_run0 := by decide +kernel

private theorem box11138_12_gram33_run : box11138_12_gram29_right.bind (run row11138Orientation.signs 20 0x4273321021964276327672a461a49274a17472642130a1974276327663a472a4a674917497647264) = box11138_12_gram33_run0 :=
  box11138_12_gram33_run0_eq

def box11138_12_gram33 : Tree 12 := .close 20 0x4273321021964276327672a461a49274a17472642130a1974276327663a472a4a674917497647264
private theorem box11138_12_gram33_checked : box11138_12_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram33_run (by decide +kernel)

def box11138_12_gram29 : Tree 12 := .split 0 0x0 4 7 (-109372842547733) box11138_12_gram30 box11138_12_gram33
private theorem box11138_12_gram29_checked : box11138_12_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram29_run box11138_12_gram29_left_eq box11138_12_gram29_right_eq box11138_12_gram30_checked box11138_12_gram33_checked

private def box11138_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram28_right.bind (run row11138Orientation.signs 5 0x427672a33240a0434031))).map Grid.toRows)
private def box11138_12_gram34_run0 : Option (Grid 12) := box11138_12_gram34_run0Rows.map Grid.ofRows
private theorem box11138_12_gram34_run0_eq : (box11138_12_gram28_right.bind (run row11138Orientation.signs 5 0x427672a33240a0434031)) = box11138_12_gram34_run0 := by decide +kernel

private theorem box11138_12_gram34_run : box11138_12_gram28_right.bind (run row11138Orientation.signs 5 0x427672a33240a0434031) = box11138_12_gram34_run0 :=
  box11138_12_gram34_run0_eq

private def box11138_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram34_run0 0 0 4 7 (-109372842547733) false).map Grid.toRows)
private def box11138_12_gram34_left : Option (Grid 12) := box11138_12_gram34_leftRows.map Grid.ofRows
private theorem box11138_12_gram34_left_eq : splitChild? row11138Orientation.signs box11138_12_gram34_run0 0 0 4 7 (-109372842547733) false = box11138_12_gram34_left := by decide +kernel

private def box11138_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram34_run0 0 0 4 7 (-109372842547733) true).map Grid.toRows)
private def box11138_12_gram34_right : Option (Grid 12) := box11138_12_gram34_rightRows.map Grid.ofRows
private theorem box11138_12_gram34_right_eq : splitChild? row11138Orientation.signs box11138_12_gram34_run0 0 0 4 7 (-109372842547733) true = box11138_12_gram34_right := by decide +kernel

private def box11138_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram34_left.bind (run row11138Orientation.signs 10 0xb4a993a7a964906263a760a4a674937492749764))).map Grid.toRows)
private def box11138_12_gram35_run0 : Option (Grid 12) := box11138_12_gram35_run0Rows.map Grid.ofRows
private theorem box11138_12_gram35_run0_eq : (box11138_12_gram34_left.bind (run row11138Orientation.signs 10 0xb4a993a7a964906263a760a4a674937492749764)) = box11138_12_gram35_run0 := by decide +kernel

private theorem box11138_12_gram35_run : box11138_12_gram34_left.bind (run row11138Orientation.signs 10 0xb4a993a7a964906263a760a4a674937492749764) = box11138_12_gram35_run0 :=
  box11138_12_gram35_run0_eq

private def box11138_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram35_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11138_12_gram35_left : Option (Grid 12) := box11138_12_gram35_leftRows.map Grid.ofRows
private theorem box11138_12_gram35_left_eq : splitChild? row11138Orientation.signs box11138_12_gram35_run0 0 0 3 4 (85113871713007) false = box11138_12_gram35_left := by decide +kernel

private def box11138_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram35_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11138_12_gram35_right : Option (Grid 12) := box11138_12_gram35_rightRows.map Grid.ofRows
private theorem box11138_12_gram35_right_eq : splitChild? row11138Orientation.signs box11138_12_gram35_run0 0 0 3 4 (85113871713007) true = box11138_12_gram35_right := by decide +kernel

private def box11138_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram35_left.bind (run row11138Orientation.signs 32 0x42b8b4974286b7838462b3428240b4938273b2438462b34293408240b39886a74276726472a3b493b2438043846290629340824084b9b39898a78273a86392439043906263429340324060a490748473a04370424031))).map Grid.toRows)
private def box11138_12_gram36_run0 : Option (Grid 12) := box11138_12_gram36_run0Rows.map Grid.ofRows
private theorem box11138_12_gram36_run0_eq : (box11138_12_gram35_left.bind (run row11138Orientation.signs 32 0x42b8b4974286b7838462b3428240b4938273b2438462b34293408240b39886a74276726472a3b493b2438043846290629340824084b9b39898a78273a86392439043906263429340324060a490748473a04370424031)) = box11138_12_gram36_run0 := by decide +kernel

private def box11138_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram36_run0.bind (run row11138Orientation.signs 11 0x42b8b4974286b7838462b3428240b4938273b2438462))).map Grid.toRows)
private def box11138_12_gram36_run32 : Option (Grid 12) := box11138_12_gram36_run32Rows.map Grid.ofRows
private theorem box11138_12_gram36_run32_eq : (box11138_12_gram36_run0.bind (run row11138Orientation.signs 11 0x42b8b4974286b7838462b3428240b4938273b2438462)) = box11138_12_gram36_run32 := by decide +kernel

private theorem box11138_12_gram36_run : box11138_12_gram35_left.bind (run row11138Orientation.signs 43 0x42b8b4974286b7838462b3428240b4938273b2438462b34293408240b39886a74276726472a3b493b2438043846290629340824084b9b39898a78273a86392439043906263429340324060a490748473a04370424031) = box11138_12_gram36_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0x42b8b4974286b7838462b3428240b4938273b2438462b34293408240b39886a74276726472a3b493b2438043846290629340824084b9b39898a78273a86392439043906263429340324060a490748473a04370424031 box11138_12_gram36_run0_eq (box11138_12_gram36_run32_eq)

def box11138_12_gram36 : Tree 12 := .close 43 0x42b8b4974286b7838462b3428240b4938273b2438462b34293408240b39886a74276726472a3b493b2438043846290629340824084b9b39898a78273a86392439043906263429340324060a490748473a04370424031
private theorem box11138_12_gram36_checked : box11138_12_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram36_run (by decide +kernel)

private def box11138_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram35_right.bind (run row11138Orientation.signs 32 0x42b3b493b483b243b48293624362b34263428240324042b8b497428682b5b493b783b2439243b342854093403240b39898a74286b4938273a863b2439062506263425042726193408240324084b9b39898a786a7427660a49374907472a3847382738073a8632143a0437043634240313240))).map Grid.toRows)
private def box11138_12_gram37_run0 : Option (Grid 12) := box11138_12_gram37_run0Rows.map Grid.ofRows
private theorem box11138_12_gram37_run0_eq : (box11138_12_gram35_right.bind (run row11138Orientation.signs 32 0x42b3b493b483b243b48293624362b34263428240324042b8b497428682b5b493b783b2439243b342854093403240b39898a74286b4938273a863b2439062506263425042726193408240324084b9b39898a786a7427660a49374907472a3847382738073a8632143a0437043634240313240)) = box11138_12_gram37_run0 := by decide +kernel

private def box11138_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram37_run0.bind (run row11138Orientation.signs 25 0x42b3b493b483b243b48293624362b34263428240324042b8b497428682b5b493b783b2439243b342854093403240b39898a7))).map Grid.toRows)
private def box11138_12_gram37_run32 : Option (Grid 12) := box11138_12_gram37_run32Rows.map Grid.ofRows
private theorem box11138_12_gram37_run32_eq : (box11138_12_gram37_run0.bind (run row11138Orientation.signs 25 0x42b3b493b483b243b48293624362b34263428240324042b8b497428682b5b493b783b2439243b342854093403240b39898a7)) = box11138_12_gram37_run32 := by decide +kernel

private theorem box11138_12_gram37_run : box11138_12_gram35_right.bind (run row11138Orientation.signs 57 0x42b3b493b483b243b48293624362b34263428240324042b8b497428682b5b493b783b2439243b342854093403240b39898a74286b4938273a863b2439062506263425042726193408240324084b9b39898a786a7427660a49374907472a3847382738073a8632143a0437043634240313240) = box11138_12_gram37_run32 :=
  run_from_eq row11138Orientation.signs 32 25 0x42b3b493b483b243b48293624362b34263428240324042b8b497428682b5b493b783b2439243b342854093403240b39898a74286b4938273a863b2439062506263425042726193408240324084b9b39898a786a7427660a49374907472a3847382738073a8632143a0437043634240313240 box11138_12_gram37_run0_eq (box11138_12_gram37_run32_eq)

def box11138_12_gram37 : Tree 12 := .close 57 0x42b3b493b483b243b48293624362b34263428240324042b8b497428682b5b493b783b2439243b342854093403240b39898a74286b4938273a863b2439062506263425042726193408240324084b9b39898a786a7427660a49374907472a3847382738073a8632143a0437043634240313240
private theorem box11138_12_gram37_checked : box11138_12_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram37_run (by decide +kernel)

def box11138_12_gram35 : Tree 12 := .split 10 0xb4a993a7a964906263a760a4a674937492749764 3 4 (85113871713007) box11138_12_gram36 box11138_12_gram37
private theorem box11138_12_gram35_checked : box11138_12_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram35_run box11138_12_gram35_left_eq box11138_12_gram35_right_eq box11138_12_gram36_checked box11138_12_gram37_checked

private def box11138_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram34_right.bind (run row11138Orientation.signs 5 0x93626342a67492747264))).map Grid.toRows)
private def box11138_12_gram38_run0 : Option (Grid 12) := box11138_12_gram38_run0Rows.map Grid.ofRows
private theorem box11138_12_gram38_run0_eq : (box11138_12_gram34_right.bind (run row11138Orientation.signs 5 0x93626342a67492747264)) = box11138_12_gram38_run0 := by decide +kernel

private theorem box11138_12_gram38_run : box11138_12_gram34_right.bind (run row11138Orientation.signs 5 0x93626342a67492747264) = box11138_12_gram38_run0 :=
  box11138_12_gram38_run0_eq

private def box11138_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram38_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11138_12_gram38_left : Option (Grid 12) := box11138_12_gram38_leftRows.map Grid.ofRows
private theorem box11138_12_gram38_left_eq : splitChild? row11138Orientation.signs box11138_12_gram38_run0 0 0 3 4 (85113871713007) false = box11138_12_gram38_left := by decide +kernel

private def box11138_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram38_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11138_12_gram38_right : Option (Grid 12) := box11138_12_gram38_rightRows.map Grid.ofRows
private theorem box11138_12_gram38_right_eq : splitChild? row11138Orientation.signs box11138_12_gram38_run0 0 0 3 4 (85113871713007) true = box11138_12_gram38_right := by decide +kernel

private def box11138_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram38_left.bind (run row11138Orientation.signs 10 0x8743843084a780737043a8727042827372434031))).map Grid.toRows)
private def box11138_12_gram39_run0 : Option (Grid 12) := box11138_12_gram39_run0Rows.map Grid.ofRows
private theorem box11138_12_gram39_run0_eq : (box11138_12_gram38_left.bind (run row11138Orientation.signs 10 0x8743843084a780737043a8727042827372434031)) = box11138_12_gram39_run0 := by decide +kernel

private theorem box11138_12_gram39_run : box11138_12_gram38_left.bind (run row11138Orientation.signs 10 0x8743843084a780737043a8727042827372434031) = box11138_12_gram39_run0 :=
  box11138_12_gram39_run0_eq

def box11138_12_gram39 : Tree 12 := .close 10 0x8743843084a780737043a8727042827372434031
private theorem box11138_12_gram39_checked : box11138_12_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram39_run (by decide +kernel)

private def box11138_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram38_right.bind (run row11138Orientation.signs 32 0x65a254a250a2a8729062a0429340824086a760a49274a964a264a8729062a6328432324084a7427660a4927472648273a8726342a042724032404276a26472a38273704240313240))).map Grid.toRows)
private def box11138_12_gram40_run0 : Option (Grid 12) := box11138_12_gram40_run0Rows.map Grid.ofRows
private theorem box11138_12_gram40_run0_eq : (box11138_12_gram38_right.bind (run row11138Orientation.signs 32 0x65a254a250a2a8729062a0429340824086a760a49274a964a264a8729062a6328432324084a7427660a4927472648273a8726342a042724032404276a26472a38273704240313240)) = box11138_12_gram40_run0 := by decide +kernel

private def box11138_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram40_run0.bind (run row11138Orientation.signs 4 0x65a254a250a2a872))).map Grid.toRows)
private def box11138_12_gram40_run32 : Option (Grid 12) := box11138_12_gram40_run32Rows.map Grid.ofRows
private theorem box11138_12_gram40_run32_eq : (box11138_12_gram40_run0.bind (run row11138Orientation.signs 4 0x65a254a250a2a872)) = box11138_12_gram40_run32 := by decide +kernel

private theorem box11138_12_gram40_run : box11138_12_gram38_right.bind (run row11138Orientation.signs 36 0x65a254a250a2a8729062a0429340824086a760a49274a964a264a8729062a6328432324084a7427660a4927472648273a8726342a042724032404276a26472a38273704240313240) = box11138_12_gram40_run32 :=
  run_from_eq row11138Orientation.signs 32 4 0x65a254a250a2a8729062a0429340824086a760a49274a964a264a8729062a6328432324084a7427660a4927472648273a8726342a042724032404276a26472a38273704240313240 box11138_12_gram40_run0_eq (box11138_12_gram40_run32_eq)

private def box11138_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram40_run32 0 0 4 7 (-99451071809642) false).map Grid.toRows)
private def box11138_12_gram40_left : Option (Grid 12) := box11138_12_gram40_leftRows.map Grid.ofRows
private theorem box11138_12_gram40_left_eq : splitChild? row11138Orientation.signs box11138_12_gram40_run32 0 0 4 7 (-99451071809642) false = box11138_12_gram40_left := by decide +kernel

private def box11138_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram40_run32 0 0 4 7 (-99451071809642) true).map Grid.toRows)
private def box11138_12_gram40_right : Option (Grid 12) := box11138_12_gram40_rightRows.map Grid.ofRows
private theorem box11138_12_gram40_right_eq : splitChild? row11138Orientation.signs box11138_12_gram40_run32 0 0 4 7 (-99451071809642) true = box11138_12_gram40_right := by decide +kernel

private def box11138_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram40_left.bind (run row11138Orientation.signs 32 0xb386b694b394b493b482b3429340824084b9b39898a793a782b5a964b493b243a872a3728462906285409340824084b9b4a9b39898a786a793a7508660a4a974a674927490749764726480737042))).map Grid.toRows)
private def box11138_12_gram41_run0 : Option (Grid 12) := box11138_12_gram41_run0Rows.map Grid.ofRows
private theorem box11138_12_gram41_run0_eq : (box11138_12_gram40_left.bind (run row11138Orientation.signs 32 0xb386b694b394b493b482b3429340824084b9b39898a793a782b5a964b493b243a872a3728462906285409340824084b9b4a9b39898a786a793a7508660a4a974a674927490749764726480737042)) = box11138_12_gram41_run0 := by decide +kernel

private def box11138_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram41_run0.bind (run row11138Orientation.signs 7 0xb386b694b394b493b482b3429340))).map Grid.toRows)
private def box11138_12_gram41_run32 : Option (Grid 12) := box11138_12_gram41_run32Rows.map Grid.ofRows
private theorem box11138_12_gram41_run32_eq : (box11138_12_gram41_run0.bind (run row11138Orientation.signs 7 0xb386b694b394b493b482b3429340)) = box11138_12_gram41_run32 := by decide +kernel

private theorem box11138_12_gram41_run : box11138_12_gram40_left.bind (run row11138Orientation.signs 39 0xb386b694b394b493b482b3429340824084b9b39898a793a782b5a964b493b243a872a3728462906285409340824084b9b4a9b39898a786a793a7508660a4a974a674927490749764726480737042) = box11138_12_gram41_run32 :=
  run_from_eq row11138Orientation.signs 32 7 0xb386b694b394b493b482b3429340824084b9b39898a793a782b5a964b493b243a872a3728462906285409340824084b9b4a9b39898a786a793a7508660a4a974a674927490749764726480737042 box11138_12_gram41_run0_eq (box11138_12_gram41_run32_eq)

def box11138_12_gram41 : Tree 12 := .close 39 0xb386b694b394b493b482b3429340824084b9b39898a793a782b5a964b493b243a872a3728462906285409340824084b9b4a9b39898a786a793a7508660a4a974a674927490749764726480737042
private theorem box11138_12_gram41_checked : box11138_12_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram41_run (by decide +kernel)

private def box11138_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram40_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_12_gram42_run0 : Option (Grid 12) := box11138_12_gram42_run0Rows.map Grid.ofRows
private theorem box11138_12_gram42_run0_eq : (box11138_12_gram40_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_12_gram42_run0 := by decide +kernel

private theorem box11138_12_gram42_run : box11138_12_gram40_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_12_gram42_run0 :=
  box11138_12_gram42_run0_eq

def box11138_12_gram42 : Tree 12 := .close 2 0xa065a674
private theorem box11138_12_gram42_checked : box11138_12_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram42_run (by decide +kernel)

def box11138_12_gram40 : Tree 12 := .split 36 0x65a254a250a2a8729062a0429340824086a760a49274a964a264a8729062a6328432324084a7427660a4927472648273a8726342a042724032404276a26472a38273704240313240 4 7 (-99451071809642) box11138_12_gram41 box11138_12_gram42
private theorem box11138_12_gram40_checked : box11138_12_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram40_run box11138_12_gram40_left_eq box11138_12_gram40_right_eq box11138_12_gram41_checked box11138_12_gram42_checked

def box11138_12_gram38 : Tree 12 := .split 5 0x93626342a67492747264 3 4 (85113871713007) box11138_12_gram39 box11138_12_gram40
private theorem box11138_12_gram38_checked : box11138_12_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram38_run box11138_12_gram38_left_eq box11138_12_gram38_right_eq box11138_12_gram39_checked box11138_12_gram40_checked

def box11138_12_gram34 : Tree 12 := .split 5 0x427672a33240a0434031 4 7 (-109372842547733) box11138_12_gram35 box11138_12_gram38
private theorem box11138_12_gram34_checked : box11138_12_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram34_run box11138_12_gram34_left_eq box11138_12_gram34_right_eq box11138_12_gram35_checked box11138_12_gram38_checked

def box11138_12_gram28 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11138_12_gram29 box11138_12_gram34
private theorem box11138_12_gram28_checked : box11138_12_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram28_run box11138_12_gram28_left_eq box11138_12_gram28_right_eq box11138_12_gram29_checked box11138_12_gram34_checked

private def box11138_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_12_gram43_run0 : Option (Grid 12) := box11138_12_gram43_run0Rows.map Grid.ofRows
private theorem box11138_12_gram43_run0_eq : (box11138_12_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_12_gram43_run0 := by decide +kernel

private theorem box11138_12_gram43_run : box11138_12_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_12_gram43_run0 :=
  box11138_12_gram43_run0_eq

def box11138_12_gram43 : Tree 12 := .close 2 0xa065a674
private theorem box11138_12_gram43_checked : box11138_12_gram43.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram43_run (by decide +kernel)

def box11138_12_gram27 : Tree 12 := .split 1 0x3210 4 7 (-89529301071551) box11138_12_gram28 box11138_12_gram43
private theorem box11138_12_gram27_checked : box11138_12_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram27_run box11138_12_gram27_left_eq box11138_12_gram27_right_eq box11138_12_gram28_checked box11138_12_gram43_checked

private def box11138_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram26_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_12_gram44_run0 : Option (Grid 12) := box11138_12_gram44_run0Rows.map Grid.ofRows
private theorem box11138_12_gram44_run0_eq : (box11138_12_gram26_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_12_gram44_run0 := by decide +kernel

private theorem box11138_12_gram44_run : box11138_12_gram26_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_12_gram44_run0 :=
  box11138_12_gram44_run0_eq

def box11138_12_gram44 : Tree 12 := .close 1 0x3041
private theorem box11138_12_gram44_checked : box11138_12_gram44.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram44_run (by decide +kernel)

def box11138_12_gram26 : Tree 12 := .split 1 0x5476 3 4 (104622441789191) box11138_12_gram27 box11138_12_gram44
theorem box11138_12_gram26_checked : box11138_12_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram26_run box11138_12_gram26_left_eq box11138_12_gram26_right_eq box11138_12_gram27_checked box11138_12_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
