module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram257_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_16_gram265_run0 : Option (Grid 12) := box30328_16_gram265_run0Rows.map Grid.ofRows
private theorem box30328_16_gram265_run0_eq : (box30328_16_gram257_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_16_gram265_run0 := by decide +kernel

private theorem box30328_16_gram265_run : box30328_16_gram257_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_16_gram265_run0 :=
  box30328_16_gram265_run0_eq

private def box30328_16_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram265_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram265_left : Option (Grid 12) := box30328_16_gram265_leftRows.map Grid.ofRows
private theorem box30328_16_gram265_left_eq : splitChild? row30328Orientation.signs box30328_16_gram265_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram265_left := by decide +kernel

private def box30328_16_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram265_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram265_right : Option (Grid 12) := box30328_16_gram265_rightRows.map Grid.ofRows
private theorem box30328_16_gram265_right_eq : splitChild? row30328Orientation.signs box30328_16_gram265_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram265_right := by decide +kernel

private def box30328_16_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram265_left.bind (run row30328Orientation.signs 12 0xa0b56372b052327072b5b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_16_gram266_run0 : Option (Grid 12) := box30328_16_gram266_run0Rows.map Grid.ofRows
private theorem box30328_16_gram266_run0_eq : (box30328_16_gram265_left.bind (run row30328Orientation.signs 12 0xa0b56372b052327072b5b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_16_gram266_run0 := by decide +kernel

private theorem box30328_16_gram266_run : box30328_16_gram265_left.bind (run row30328Orientation.signs 12 0xa0b56372b052327072b5b2a072a0a0b5b052b2a5b0a5ba75) = box30328_16_gram266_run0 :=
  box30328_16_gram266_run0_eq

private def box30328_16_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram266_run0 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram266_left : Option (Grid 12) := box30328_16_gram266_leftRows.map Grid.ofRows
private theorem box30328_16_gram266_left_eq : splitChild? row30328Orientation.signs box30328_16_gram266_run0 0 0 0 5 (172297390731938) false = box30328_16_gram266_left := by decide +kernel

private def box30328_16_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram266_run0 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram266_right : Option (Grid 12) := box30328_16_gram266_rightRows.map Grid.ofRows
private theorem box30328_16_gram266_right_eq : splitChild? row30328Orientation.signs box30328_16_gram266_run0 0 0 0 5 (172297390731938) true = box30328_16_gram266_right := by decide +kernel

private def box30328_16_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram266_left.bind (run row30328Orientation.signs 32 0x71b0b0a53172b052b2a072a032a0a372b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_16_gram267_run0 : Option (Grid 12) := box30328_16_gram267_run0Rows.map Grid.ofRows
private theorem box30328_16_gram267_run0_eq : (box30328_16_gram266_left.bind (run row30328Orientation.signs 32 0x71b0b0a53172b052b2a072a032a0a372b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150)) = box30328_16_gram267_run0 := by decide +kernel

private theorem box30328_16_gram267_run : box30328_16_gram266_left.bind (run row30328Orientation.signs 32 0x71b0b0a53172b052b2a072a032a0a372b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150) = box30328_16_gram267_run0 :=
  box30328_16_gram267_run0_eq

private def box30328_16_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram267_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram267_left : Option (Grid 12) := box30328_16_gram267_leftRows.map Grid.ofRows
private theorem box30328_16_gram267_left_eq : splitChild? row30328Orientation.signs box30328_16_gram267_run0 0 0 0 7 (103035995500932) false = box30328_16_gram267_left := by decide +kernel

private def box30328_16_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram267_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram267_right : Option (Grid 12) := box30328_16_gram267_rightRows.map Grid.ofRows
private theorem box30328_16_gram267_right_eq : splitChild? row30328Orientation.signs box30328_16_gram267_run0 0 0 0 7 (103035995500932) true = box30328_16_gram267_right := by decide +kernel

private def box30328_16_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram267_left.bind (run row30328Orientation.signs 32 0x856386535382653263b882b686538253657272a08670b370652063b8a2b5b3a58673827380738753a0516370b31053103210b1a5a172a0726072b052b271b07171b072a031707120))).map Grid.toRows)
private def box30328_16_gram268_run0 : Option (Grid 12) := box30328_16_gram268_run0Rows.map Grid.ofRows
private theorem box30328_16_gram268_run0_eq : (box30328_16_gram267_left.bind (run row30328Orientation.signs 32 0x856386535382653263b882b686538253657272a08670b370652063b8a2b5b3a58673827380738753a0516370b31053103210b1a5a172a0726072b052b271b07171b072a031707120)) = box30328_16_gram268_run0 := by decide +kernel

private def box30328_16_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram268_run0.bind (run row30328Orientation.signs 4 0x8563865353826532))).map Grid.toRows)
private def box30328_16_gram268_run32 : Option (Grid 12) := box30328_16_gram268_run32Rows.map Grid.ofRows
private theorem box30328_16_gram268_run32_eq : (box30328_16_gram268_run0.bind (run row30328Orientation.signs 4 0x8563865353826532)) = box30328_16_gram268_run32 := by decide +kernel

private theorem box30328_16_gram268_run : box30328_16_gram267_left.bind (run row30328Orientation.signs 36 0x856386535382653263b882b686538253657272a08670b370652063b8a2b5b3a58673827380738753a0516370b31053103210b1a5a172a0726072b052b271b07171b072a031707120) = box30328_16_gram268_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x856386535382653263b882b686538253657272a08670b370652063b8a2b5b3a58673827380738753a0516370b31053103210b1a5a172a0726072b052b271b07171b072a031707120 box30328_16_gram268_run0_eq (box30328_16_gram268_run32_eq)

def box30328_16_gram268 : Tree 12 := .close 36 0x856386535382653263b882b686538253657272a08670b370652063b8a2b5b3a58673827380738753a0516370b31053103210b1a5a172a0726072b052b271b07171b072a031707120
private theorem box30328_16_gram268_checked : box30328_16_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram268_run (by decide +kernel)

private def box30328_16_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram267_right.bind (run row30328Orientation.signs 21 0x652060b865838073538287628052637063b882b68253867082738073875365726072b352531032103170))).map Grid.toRows)
private def box30328_16_gram269_run0 : Option (Grid 12) := box30328_16_gram269_run0Rows.map Grid.ofRows
private theorem box30328_16_gram269_run0_eq : (box30328_16_gram267_right.bind (run row30328Orientation.signs 21 0x652060b865838073538287628052637063b882b68253867082738073875365726072b352531032103170)) = box30328_16_gram269_run0 := by decide +kernel

private theorem box30328_16_gram269_run : box30328_16_gram267_right.bind (run row30328Orientation.signs 21 0x652060b865838073538287628052637063b882b68253867082738073875365726072b352531032103170) = box30328_16_gram269_run0 :=
  box30328_16_gram269_run0_eq

def box30328_16_gram269 : Tree 12 := .close 21 0x652060b865838073538287628052637063b882b68253867082738073875365726072b352531032103170
private theorem box30328_16_gram269_checked : box30328_16_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram269_run (by decide +kernel)

def box30328_16_gram267 : Tree 12 := .split 32 0x71b0b0a53172b052b2a072a032a0a372b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150 0 7 (103035995500932) box30328_16_gram268 box30328_16_gram269
private theorem box30328_16_gram267_checked : box30328_16_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram267_run box30328_16_gram267_left_eq box30328_16_gram267_right_eq box30328_16_gram268_checked box30328_16_gram269_checked

private def box30328_16_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram266_right.bind (run row30328Orientation.signs 17 0xa8b772b5a0b571a5b0a5b052a051a1b0b2a08230a0b58073b05287b0b2a0b0a52150))).map Grid.toRows)
private def box30328_16_gram270_run0 : Option (Grid 12) := box30328_16_gram270_run0Rows.map Grid.ofRows
private theorem box30328_16_gram270_run0_eq : (box30328_16_gram266_right.bind (run row30328Orientation.signs 17 0xa8b772b5a0b571a5b0a5b052a051a1b0b2a08230a0b58073b05287b0b2a0b0a52150)) = box30328_16_gram270_run0 := by decide +kernel

private theorem box30328_16_gram270_run : box30328_16_gram266_right.bind (run row30328Orientation.signs 17 0xa8b772b5a0b571a5b0a5b052a051a1b0b2a08230a0b58073b05287b0b2a0b0a52150) = box30328_16_gram270_run0 :=
  box30328_16_gram270_run0_eq

private def box30328_16_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram270_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram270_left : Option (Grid 12) := box30328_16_gram270_leftRows.map Grid.ofRows
private theorem box30328_16_gram270_left_eq : splitChild? row30328Orientation.signs box30328_16_gram270_run0 0 0 0 7 (103035995500932) false = box30328_16_gram270_left := by decide +kernel

private def box30328_16_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram270_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram270_right : Option (Grid 12) := box30328_16_gram270_rightRows.map Grid.ofRows
private theorem box30328_16_gram270_right_eq : splitChild? row30328Orientation.signs box30328_16_gram270_run0 0 0 0 7 (103035995500932) true = box30328_16_gram270_right := by decide +kernel

private def box30328_16_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram270_left.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653263b882b6b3a586738753825382a072a0b3105310321063b8a8b7a2b5a0b58073a853b052a05187b0a1b0b2a08670637031706520b3105310b0a5807331726072b052a05187b0a1b071b0b2a072a0a370537032707210))).map Grid.toRows)
private def box30328_16_gram271_run0 : Option (Grid 12) := box30328_16_gram271_run0Rows.map Grid.ofRows
private theorem box30328_16_gram271_run0_eq : (box30328_16_gram270_left.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653263b882b6b3a586738753825382a072a0b3105310321063b8a8b7a2b5a0b58073a853b052a05187b0a1b0b2a08670637031706520b3105310b0a5807331726072b052a05187b0a1b071b0b2a072a0a370537032707210)) = box30328_16_gram271_run0 := by decide +kernel

private def box30328_16_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram271_run0.bind (run row30328Orientation.signs 18 0x852082b68073865387628052653263b882b6b3a586738753825382a072a0b31053103210))).map Grid.toRows)
private def box30328_16_gram271_run32 : Option (Grid 12) := box30328_16_gram271_run32Rows.map Grid.ofRows
private theorem box30328_16_gram271_run32_eq : (box30328_16_gram271_run0.bind (run row30328Orientation.signs 18 0x852082b68073865387628052653263b882b6b3a586738753825382a072a0b31053103210)) = box30328_16_gram271_run32 := by decide +kernel

private theorem box30328_16_gram271_run : box30328_16_gram270_left.bind (run row30328Orientation.signs 50 0x852082b68073865387628052653263b882b6b3a586738753825382a072a0b3105310321063b8a8b7a2b5a0b58073a853b052a05187b0a1b0b2a08670637031706520b3105310b0a5807331726072b052a05187b0a1b071b0b2a072a0a370537032707210) = box30328_16_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x852082b68073865387628052653263b882b6b3a586738753825382a072a0b3105310321063b8a8b7a2b5a0b58073a853b052a05187b0a1b0b2a08670637031706520b3105310b0a5807331726072b052a05187b0a1b071b0b2a072a0a370537032707210 box30328_16_gram271_run0_eq (box30328_16_gram271_run32_eq)

def box30328_16_gram271 : Tree 12 := .close 50 0x852082b68073865387628052653263b882b6b3a586738753825382a072a0b3105310321063b8a8b7a2b5a0b58073a853b052a05187b0a1b0b2a08670637031706520b3105310b0a5807331726072b052a05187b0a1b071b0b2a072a0a370537032707210
private theorem box30328_16_gram271_checked : box30328_16_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram270_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram271_run (by decide +kernel)

private def box30328_16_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram270_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653232a0531063b882b6a2b5a0b58253a372b05286a0b2a082a032a0637031706520b310a2b5b3a5b1a5b0a5a0738073a8538753a672a372a17231726072b2715370327072507150))).map Grid.toRows)
private def box30328_16_gram272_run0 : Option (Grid 12) := box30328_16_gram272_run0Rows.map Grid.ofRows
private theorem box30328_16_gram272_run0_eq : (box30328_16_gram270_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653232a0531063b882b6a2b5a0b58253a372b05286a0b2a082a032a0637031706520b310a2b5b3a5b1a5b0a5a0738073a8538753a672a372a17231726072b2715370327072507150)) = box30328_16_gram272_run0 := by decide +kernel

private def box30328_16_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram272_run0.bind (run row30328Orientation.signs 13 0x327676b572b56385b2656583865353828532653232a0531063b8))).map Grid.toRows)
private def box30328_16_gram272_run32 : Option (Grid 12) := box30328_16_gram272_run32Rows.map Grid.ofRows
private theorem box30328_16_gram272_run32_eq : (box30328_16_gram272_run0.bind (run row30328Orientation.signs 13 0x327676b572b56385b2656583865353828532653232a0531063b8)) = box30328_16_gram272_run32 := by decide +kernel

private theorem box30328_16_gram272_run : box30328_16_gram270_right.bind (run row30328Orientation.signs 45 0x327676b572b56385b2656583865353828532653232a0531063b882b6a2b5a0b58253a372b05286a0b2a082a032a0637031706520b310a2b5b3a5b1a5b0a5a0738073a8538753a672a372a17231726072b2715370327072507150) = box30328_16_gram272_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x327676b572b56385b2656583865353828532653232a0531063b882b6a2b5a0b58253a372b05286a0b2a082a032a0637031706520b310a2b5b3a5b1a5b0a5a0738073a8538753a672a372a17231726072b2715370327072507150 box30328_16_gram272_run0_eq (box30328_16_gram272_run32_eq)

def box30328_16_gram272 : Tree 12 := .close 45 0x327676b572b56385b2656583865353828532653232a0531063b882b6a2b5a0b58253a372b05286a0b2a082a032a0637031706520b310a2b5b3a5b1a5b0a5a0738073a8538753a672a372a17231726072b2715370327072507150
private theorem box30328_16_gram272_checked : box30328_16_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram270_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram272_run (by decide +kernel)

def box30328_16_gram270 : Tree 12 := .split 17 0xa8b772b5a0b571a5b0a5b052a051a1b0b2a08230a0b58073b05287b0b2a0b0a52150 0 7 (103035995500932) box30328_16_gram271 box30328_16_gram272
private theorem box30328_16_gram270_checked : box30328_16_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram270_run box30328_16_gram270_left_eq box30328_16_gram270_right_eq box30328_16_gram271_checked box30328_16_gram272_checked

def box30328_16_gram266 : Tree 12 := .split 12 0xa0b56372b052327072b5b2a072a0a0b5b052b2a5b0a5ba75 0 5 (172297390731938) box30328_16_gram267 box30328_16_gram270
private theorem box30328_16_gram266_checked : box30328_16_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram265_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram266_run box30328_16_gram266_left_eq box30328_16_gram266_right_eq box30328_16_gram267_checked box30328_16_gram270_checked

private def box30328_16_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram265_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75))).map Grid.toRows)
private def box30328_16_gram273_run0 : Option (Grid 12) := box30328_16_gram273_run0Rows.map Grid.ofRows
private theorem box30328_16_gram273_run0_eq : (box30328_16_gram265_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75)) = box30328_16_gram273_run0 := by decide +kernel

private theorem box30328_16_gram273_run : box30328_16_gram265_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75) = box30328_16_gram273_run0 :=
  box30328_16_gram273_run0_eq

private def box30328_16_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram273_run0 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram273_left : Option (Grid 12) := box30328_16_gram273_leftRows.map Grid.ofRows
private theorem box30328_16_gram273_left_eq : splitChild? row30328Orientation.signs box30328_16_gram273_run0 0 0 0 5 (172297390731938) false = box30328_16_gram273_left := by decide +kernel

private def box30328_16_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram273_run0 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram273_right : Option (Grid 12) := box30328_16_gram273_rightRows.map Grid.ofRows
private theorem box30328_16_gram273_right_eq : splitChild? row30328Orientation.signs box30328_16_gram273_run0 0 0 0 5 (172297390731938) true = box30328_16_gram273_right := by decide +kernel

private def box30328_16_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram273_left.bind (run row30328Orientation.signs 29 0x72b5b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_16_gram274_run0 : Option (Grid 12) := box30328_16_gram274_run0Rows.map Grid.ofRows
private theorem box30328_16_gram274_run0_eq : (box30328_16_gram273_left.bind (run row30328Orientation.signs 29 0x72b5b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0b571a5a152b052b2512150)) = box30328_16_gram274_run0 := by decide +kernel

private theorem box30328_16_gram274_run : box30328_16_gram273_left.bind (run row30328Orientation.signs 29 0x72b5b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0b571a5a152b052b2512150) = box30328_16_gram274_run0 :=
  box30328_16_gram274_run0_eq

private def box30328_16_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram274_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram274_left : Option (Grid 12) := box30328_16_gram274_leftRows.map Grid.ofRows
private theorem box30328_16_gram274_left_eq : splitChild? row30328Orientation.signs box30328_16_gram274_run0 0 0 0 7 (103035995500932) false = box30328_16_gram274_left := by decide +kernel

private def box30328_16_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram274_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram274_right : Option (Grid 12) := box30328_16_gram274_rightRows.map Grid.ofRows
private theorem box30328_16_gram274_right_eq : splitChild? row30328Orientation.signs box30328_16_gram274_run0 0 0 0 7 (103035995500932) true = box30328_16_gram274_right := by decide +kernel

private def box30328_16_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram274_left.bind (run row30328Orientation.signs 32 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765a6726572a17231726072b052b271b071a051a1b06370327071207210a0b772b571a5a1726072b052b27171207210b0a772b571a56372a172b27172a032707120))).map Grid.toRows)
private def box30328_16_gram275_run0 : Option (Grid 12) := box30328_16_gram275_run0Rows.map Grid.ofRows
private theorem box30328_16_gram275_run0_eq : (box30328_16_gram274_left.bind (run row30328Orientation.signs 32 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765a6726572a17231726072b052b271b071a051a1b06370327071207210a0b772b571a5a1726072b052b27171207210b0a772b571a56372a172b27172a032707120)) = box30328_16_gram275_run0 := by decide +kernel

private def box30328_16_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram275_run0.bind (run row30328Orientation.signs 32 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765))).map Grid.toRows)
private def box30328_16_gram275_run32 : Option (Grid 12) := box30328_16_gram275_run32Rows.map Grid.ofRows
private theorem box30328_16_gram275_run32_eq : (box30328_16_gram275_run0.bind (run row30328Orientation.signs 32 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765)) = box30328_16_gram275_run32 := by decide +kernel

private def box30328_16_gram275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram275_run32.bind (run row30328Orientation.signs 11 0x8194987291728172873271b082a072a03210a8b782b6))).map Grid.toRows)
private def box30328_16_gram275_run64 : Option (Grid 12) := box30328_16_gram275_run64Rows.map Grid.ofRows
private theorem box30328_16_gram275_run64_eq : (box30328_16_gram275_run32.bind (run row30328Orientation.signs 11 0x8194987291728172873271b082a072a03210a8b782b6)) = box30328_16_gram275_run64 := by decide +kernel

private theorem box30328_16_gram275_run : box30328_16_gram274_left.bind (run row30328Orientation.signs 75 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765a6726572a17231726072b052b271b071a051a1b06370327071207210a0b772b571a5a1726072b052b27171207210b0a772b571a56372a172b27172a032707120) = box30328_16_gram275_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765a6726572a17231726072b052b271b071a051a1b06370327071207210a0b772b571a5a1726072b052b27171207210b0a772b571a56372a172b27172a032707120 box30328_16_gram275_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765 box30328_16_gram275_run32_eq (box30328_16_gram275_run64_eq))

def box30328_16_gram275 : Tree 12 := .close 75 0x8194987291728172873271b082a072a03210a8b782b692a6a2b5b1a5b275a17587658673807397a26572a072b052b271b071a051a6b071b063703170721063b8a0b792a6b376a2b572b5b1a571a58675b275a1758765a6726572a17231726072b052b271b071a051a1b06370327071207210a0b772b571a5a1726072b052b27171207210b0a772b571a56372a172b27172a032707120
private theorem box30328_16_gram275_checked : box30328_16_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram275_run (by decide +kernel)

private def box30328_16_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram274_right.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052b27172a032707130a2b572b5a0b571a5b0a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120a0b5b0a5a0736372b05232707230))).map Grid.toRows)
private def box30328_16_gram276_run0 : Option (Grid 12) := box30328_16_gram276_run0Rows.map Grid.ofRows
private theorem box30328_16_gram276_run0_eq : (box30328_16_gram274_right.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052b27172a032707130a2b572b5a0b571a5b0a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120a0b5b0a5a0736372b05232707230)) = box30328_16_gram276_run0 := by decide +kernel

private def box30328_16_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram276_run0.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052))).map Grid.toRows)
private def box30328_16_gram276_run32 : Option (Grid 12) := box30328_16_gram276_run32Rows.map Grid.ofRows
private theorem box30328_16_gram276_run32_eq : (box30328_16_gram276_run0.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052)) = box30328_16_gram276_run32 := by decide +kernel

private def box30328_16_gram276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram276_run32.bind (run row30328Orientation.signs 20 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a072))).map Grid.toRows)
private def box30328_16_gram276_run64 : Option (Grid 12) := box30328_16_gram276_run64Rows.map Grid.ofRows
private theorem box30328_16_gram276_run64_eq : (box30328_16_gram276_run32.bind (run row30328Orientation.signs 20 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a072)) = box30328_16_gram276_run64 := by decide +kernel

private theorem box30328_16_gram276_run : box30328_16_gram274_right.bind (run row30328Orientation.signs 84 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052b27172a032707130a2b572b5a0b571a5b0a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120a0b5b0a5a0736372b05232707230) = box30328_16_gram276_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052b27172a032707130a2b572b5a0b571a5b0a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120a0b5b0a5a0736372b05232707230 box30328_16_gram276_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052 box30328_16_gram276_run32_eq (box30328_16_gram276_run64_eq))

def box30328_16_gram276 : Tree 12 := .close 84 0x763063b8607386536072653272a06370b3105310321063b8a2b5b1a5b275a175867387536572a0726072b052b07172a0637031707130b310531063b8a2b572b5b1a571a58675b275a1756572b07172a031707130b310a2b572b5b1a571a5a1723172a0726072b052b27172a032707130a2b572b5a0b571a5b0a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120a0b5b0a5a0736372b05232707230
private theorem box30328_16_gram276_checked : box30328_16_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram274_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram276_run (by decide +kernel)

def box30328_16_gram274 : Tree 12 := .split 29 0x72b5b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5a0b571a5a152b052b2512150 0 7 (103035995500932) box30328_16_gram275 box30328_16_gram276
private theorem box30328_16_gram274_checked : box30328_16_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram274_run box30328_16_gram274_left_eq box30328_16_gram274_right_eq box30328_16_gram275_checked box30328_16_gram276_checked

private def box30328_16_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram273_right.bind (run row30328Orientation.signs 21 0x72b5a0b571a5b052a1b0b2a0b0526372b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_16_gram277_run0 : Option (Grid 12) := box30328_16_gram277_run0Rows.map Grid.ofRows
private theorem box30328_16_gram277_run0_eq : (box30328_16_gram273_right.bind (run row30328Orientation.signs 21 0x72b5a0b571a5b052a1b0b2a0b0526372b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150)) = box30328_16_gram277_run0 := by decide +kernel

private theorem box30328_16_gram277_run : box30328_16_gram273_right.bind (run row30328Orientation.signs 21 0x72b5a0b571a5b052a1b0b2a0b0526372b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150) = box30328_16_gram277_run0 :=
  box30328_16_gram277_run0_eq

private def box30328_16_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram277_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram277_left : Option (Grid 12) := box30328_16_gram277_leftRows.map Grid.ofRows
private theorem box30328_16_gram277_left_eq : splitChild? row30328Orientation.signs box30328_16_gram277_run0 0 0 0 7 (103035995500932) false = box30328_16_gram277_left := by decide +kernel

private def box30328_16_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram277_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram277_right : Option (Grid 12) := box30328_16_gram277_rightRows.map Grid.ofRows
private theorem box30328_16_gram277_right_eq : splitChild? row30328Orientation.signs box30328_16_gram277_run0 0 0 0 7 (103035995500932) true = box30328_16_gram277_right := by decide +kernel

private def box30328_16_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram277_left.bind (run row30328Orientation.signs 32 0xb0656583607385638653653263b8867387536370b3105310321063b8b1a58675a17565726072b052b271b07131707130b310721072b5b1a571a5a175a1723172b052b271b07132707120a2b572b571a5a172b27172a07120))).map Grid.toRows)
private def box30328_16_gram278_run0 : Option (Grid 12) := box30328_16_gram278_run0Rows.map Grid.ofRows
private theorem box30328_16_gram278_run0_eq : (box30328_16_gram277_left.bind (run row30328Orientation.signs 32 0xb0656583607385638653653263b8867387536370b3105310321063b8b1a58675a17565726072b052b271b07131707130b310721072b5b1a571a5a175a1723172b052b271b07132707120a2b572b571a5a172b27172a07120)) = box30328_16_gram278_run0 := by decide +kernel

private def box30328_16_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram278_run0.bind (run row30328Orientation.signs 12 0xb0656583607385638653653263b8867387536370b3105310))).map Grid.toRows)
private def box30328_16_gram278_run32 : Option (Grid 12) := box30328_16_gram278_run32Rows.map Grid.ofRows
private theorem box30328_16_gram278_run32_eq : (box30328_16_gram278_run0.bind (run row30328Orientation.signs 12 0xb0656583607385638653653263b8867387536370b3105310)) = box30328_16_gram278_run32 := by decide +kernel

private theorem box30328_16_gram278_run : box30328_16_gram277_left.bind (run row30328Orientation.signs 44 0xb0656583607385638653653263b8867387536370b3105310321063b8b1a58675a17565726072b052b271b07131707130b310721072b5b1a571a5a175a1723172b052b271b07132707120a2b572b571a5a172b27172a07120) = box30328_16_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0xb0656583607385638653653263b8867387536370b3105310321063b8b1a58675a17565726072b052b271b07131707130b310721072b5b1a571a5a175a1723172b052b271b07132707120a2b572b571a5a172b27172a07120 box30328_16_gram278_run0_eq (box30328_16_gram278_run32_eq)

def box30328_16_gram278 : Tree 12 := .close 44 0xb0656583607385638653653263b8867387536370b3105310321063b8b1a58675a17565726072b052b271b07131707130b310721072b5b1a571a5a175a1723172b052b271b07132707120a2b572b571a5a172b27172a07120
private theorem box30328_16_gram278_checked : box30328_16_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram277_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram278_run (by decide +kernel)

private def box30328_16_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram277_right.bind (run row30328Orientation.signs 32 0x8563865353828532653232a063b882b6a2b586738253a37282a06370b3105310321063b8a0b5b1a5a8758675b275876580736572a1726072b05272a0317082307130b310a8b7a2b572b5a0b5b1a571a5b275a1723172b05287b0b2a072a032a0a3707130312072b5a0b571a5b0a5a0738073b052a1b0b2a03270))).map Grid.toRows)
private def box30328_16_gram279_run0 : Option (Grid 12) := box30328_16_gram279_run0Rows.map Grid.ofRows
private theorem box30328_16_gram279_run0_eq : (box30328_16_gram277_right.bind (run row30328Orientation.signs 32 0x8563865353828532653232a063b882b6a2b586738253a37282a06370b3105310321063b8a0b5b1a5a8758675b275876580736572a1726072b05272a0317082307130b310a8b7a2b572b5a0b5b1a571a5b275a1723172b05287b0b2a072a032a0a3707130312072b5a0b571a5b0a5a0738073b052a1b0b2a03270)) = box30328_16_gram279_run0 := by decide +kernel

private def box30328_16_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram279_run0.bind (run row30328Orientation.signs 29 0x8563865353828532653232a063b882b6a2b586738253a37282a06370b3105310321063b8a0b5b1a5a8758675b275876580736572a1726072b052))).map Grid.toRows)
private def box30328_16_gram279_run32 : Option (Grid 12) := box30328_16_gram279_run32Rows.map Grid.ofRows
private theorem box30328_16_gram279_run32_eq : (box30328_16_gram279_run0.bind (run row30328Orientation.signs 29 0x8563865353828532653232a063b882b6a2b586738253a37282a06370b3105310321063b8a0b5b1a5a8758675b275876580736572a1726072b052)) = box30328_16_gram279_run32 := by decide +kernel

private theorem box30328_16_gram279_run : box30328_16_gram277_right.bind (run row30328Orientation.signs 61 0x8563865353828532653232a063b882b6a2b586738253a37282a06370b3105310321063b8a0b5b1a5a8758675b275876580736572a1726072b05272a0317082307130b310a8b7a2b572b5a0b5b1a571a5b275a1723172b05287b0b2a072a032a0a3707130312072b5a0b571a5b0a5a0738073b052a1b0b2a03270) = box30328_16_gram279_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x8563865353828532653232a063b882b6a2b586738253a37282a06370b3105310321063b8a0b5b1a5a8758675b275876580736572a1726072b05272a0317082307130b310a8b7a2b572b5a0b5b1a571a5b275a1723172b05287b0b2a072a032a0a3707130312072b5a0b571a5b0a5a0738073b052a1b0b2a03270 box30328_16_gram279_run0_eq (box30328_16_gram279_run32_eq)

def box30328_16_gram279 : Tree 12 := .close 61 0x8563865353828532653232a063b882b6a2b586738253a37282a06370b3105310321063b8a0b5b1a5a8758675b275876580736572a1726072b05272a0317082307130b310a8b7a2b572b5a0b5b1a571a5b275a1723172b05287b0b2a072a032a0a3707130312072b5a0b571a5b0a5a0738073b052a1b0b2a03270
private theorem box30328_16_gram279_checked : box30328_16_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram277_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram279_run (by decide +kernel)

def box30328_16_gram277 : Tree 12 := .split 21 0x72b5a0b571a5b052a1b0b2a0b0526372b2a0327072b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150 0 7 (103035995500932) box30328_16_gram278 box30328_16_gram279
private theorem box30328_16_gram277_checked : box30328_16_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram273_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram277_run box30328_16_gram277_left_eq box30328_16_gram277_right_eq box30328_16_gram278_checked box30328_16_gram279_checked

def box30328_16_gram273 : Tree 12 := .split 3 0x65a7b3a7ba75 0 5 (172297390731938) box30328_16_gram274 box30328_16_gram277
private theorem box30328_16_gram273_checked : box30328_16_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram265_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram273_run box30328_16_gram273_left_eq box30328_16_gram273_right_eq box30328_16_gram274_checked box30328_16_gram277_checked

def box30328_16_gram265 : Tree 12 := .split 1 0xa073 5 7 (-142113432226200) box30328_16_gram266 box30328_16_gram273
theorem box30328_16_gram265_checked : box30328_16_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram257_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram265_run box30328_16_gram265_left_eq box30328_16_gram265_right_eq box30328_16_gram266_checked box30328_16_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
