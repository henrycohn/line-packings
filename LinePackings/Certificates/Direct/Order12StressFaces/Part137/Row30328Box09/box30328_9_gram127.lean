module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_9_gram127_run0 : Option (Grid 12) := box30328_9_gram127_run0Rows.map Grid.ofRows
private theorem box30328_9_gram127_run0_eq : (box30328_9_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_9_gram127_run0 := by decide +kernel

private theorem box30328_9_gram127_run : box30328_9_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_9_gram127_run0 :=
  box30328_9_gram127_run0_eq

private def box30328_9_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram127_run0 0 0 0 5 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram127_left : Option (Grid 12) := box30328_9_gram127_leftRows.map Grid.ofRows
private theorem box30328_9_gram127_left_eq : splitChild? row30328Orientation.signs box30328_9_gram127_run0 0 0 0 5 (135438415910916) false = box30328_9_gram127_left := by decide +kernel

private def box30328_9_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram127_run0 0 0 0 5 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram127_right : Option (Grid 12) := box30328_9_gram127_rightRows.map Grid.ofRows
private theorem box30328_9_gram127_right_eq : splitChild? row30328Orientation.signs box30328_9_gram127_run0 0 0 0 5 (135438415910916) true = box30328_9_gram127_right := by decide +kernel

private def box30328_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram127_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_9_gram128_run0 : Option (Grid 12) := box30328_9_gram128_run0Rows.map Grid.ofRows
private theorem box30328_9_gram128_run0_eq : (box30328_9_gram127_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_9_gram128_run0 := by decide +kernel

private theorem box30328_9_gram128_run : box30328_9_gram127_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_9_gram128_run0 :=
  box30328_9_gram128_run0_eq

private def box30328_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram128_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram128_left : Option (Grid 12) := box30328_9_gram128_leftRows.map Grid.ofRows
private theorem box30328_9_gram128_left_eq : splitChild? row30328Orientation.signs box30328_9_gram128_run0 0 0 0 7 (88640651402743) false = box30328_9_gram128_left := by decide +kernel

private def box30328_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram128_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram128_right : Option (Grid 12) := box30328_9_gram128_rightRows.map Grid.ofRows
private theorem box30328_9_gram128_right_eq : splitChild? row30328Orientation.signs box30328_9_gram128_run0 0 0 0 7 (88640651402743) true = box30328_9_gram128_right := by decide +kernel

private theorem box30328_9_gram129_run : box30328_9_gram128_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram128_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram128_left

private def box30328_9_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram128_left 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram129_left : Option (Grid 12) := box30328_9_gram129_leftRows.map Grid.ofRows
private theorem box30328_9_gram129_left_eq : splitChild? row30328Orientation.signs box30328_9_gram128_left 0 0 5 7 (-138566248743382) false = box30328_9_gram129_left := by decide +kernel

private def box30328_9_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram128_left 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram129_right : Option (Grid 12) := box30328_9_gram129_rightRows.map Grid.ofRows
private theorem box30328_9_gram129_right_eq : splitChild? row30328Orientation.signs box30328_9_gram128_left 0 0 5 7 (-138566248743382) true = box30328_9_gram129_right := by decide +kernel

private def box30328_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram129_left.bind (run row30328Orientation.signs 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram130_run0 : Option (Grid 12) := box30328_9_gram130_run0Rows.map Grid.ofRows
private theorem box30328_9_gram130_run0_eq : (box30328_9_gram129_left.bind (run row30328Orientation.signs 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_9_gram130_run0 := by decide +kernel

private theorem box30328_9_gram130_run : box30328_9_gram129_left.bind (run row30328Orientation.signs 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_9_gram130_run0 :=
  box30328_9_gram130_run0_eq

def box30328_9_gram130 : Tree 12 := .close 13 0x10a5a175a075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_9_gram130_checked : box30328_9_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram130_run (by decide +kernel)

private def box30328_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram129_right.bind (run row30328Orientation.signs 12 0xa075a07250717251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram131_run0 : Option (Grid 12) := box30328_9_gram131_run0Rows.map Grid.ofRows
private theorem box30328_9_gram131_run0_eq : (box30328_9_gram129_right.bind (run row30328Orientation.signs 12 0xa075a07250717251a0517150712072b5a1b5b2a571a5ba75)) = box30328_9_gram131_run0 := by decide +kernel

private theorem box30328_9_gram131_run : box30328_9_gram129_right.bind (run row30328Orientation.signs 12 0xa075a07250717251a0517150712072b5a1b5b2a571a5ba75) = box30328_9_gram131_run0 :=
  box30328_9_gram131_run0_eq

def box30328_9_gram131 : Tree 12 := .close 12 0xa075a07250717251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_9_gram131_checked : box30328_9_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram131_run (by decide +kernel)

def box30328_9_gram129 : Tree 12 := .split 0 0x0 5 7 (-138566248743382) box30328_9_gram130 box30328_9_gram131
private theorem box30328_9_gram129_checked : box30328_9_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram128_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram129_run box30328_9_gram129_left_eq box30328_9_gram129_right_eq box30328_9_gram130_checked box30328_9_gram131_checked

private def box30328_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram128_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_9_gram132_run0 : Option (Grid 12) := box30328_9_gram132_run0Rows.map Grid.ofRows
private theorem box30328_9_gram132_run0_eq : (box30328_9_gram128_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_9_gram132_run0 := by decide +kernel

private theorem box30328_9_gram132_run : box30328_9_gram128_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_9_gram132_run0 :=
  box30328_9_gram132_run0_eq

private def box30328_9_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram132_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram132_left : Option (Grid 12) := box30328_9_gram132_leftRows.map Grid.ofRows
private theorem box30328_9_gram132_left_eq : splitChild? row30328Orientation.signs box30328_9_gram132_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram132_left := by decide +kernel

private def box30328_9_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram132_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram132_right : Option (Grid 12) := box30328_9_gram132_rightRows.map Grid.ofRows
private theorem box30328_9_gram132_right_eq : splitChild? row30328Orientation.signs box30328_9_gram132_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram132_right := by decide +kernel

private def box30328_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram132_left.bind (run row30328Orientation.signs 32 0x6583865365726372537272a032a0532053103210a2b58675b2756572a372a07272a031707120321031b7a0b7a2b572b571a5b275b052a051a1b071b0b3a0b2a07210a0b7b0a771a5a372b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram133_run0 : Option (Grid 12) := box30328_9_gram133_run0Rows.map Grid.ofRows
private theorem box30328_9_gram133_run0_eq : (box30328_9_gram132_left.bind (run row30328Orientation.signs 32 0x6583865365726372537272a032a0532053103210a2b58675b2756572a372a07272a031707120321031b7a0b7a2b572b571a5b275b052a051a1b071b0b3a0b2a07210a0b7b0a771a5a372b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75)) = box30328_9_gram133_run0 := by decide +kernel

private def box30328_9_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram133_run0.bind (run row30328Orientation.signs 20 0x6583865365726372537272a032a0532053103210a2b58675b2756572a372a07272a0317071203210))).map Grid.toRows)
private def box30328_9_gram133_run32 : Option (Grid 12) := box30328_9_gram133_run32Rows.map Grid.ofRows
private theorem box30328_9_gram133_run32_eq : (box30328_9_gram133_run0.bind (run row30328Orientation.signs 20 0x6583865365726372537272a032a0532053103210a2b58675b2756572a372a07272a0317071203210)) = box30328_9_gram133_run32 := by decide +kernel

private theorem box30328_9_gram133_run : box30328_9_gram132_left.bind (run row30328Orientation.signs 52 0x6583865365726372537272a032a0532053103210a2b58675b2756572a372a07272a031707120321031b7a0b7a2b572b571a5b275b052a051a1b071b0b3a0b2a07210a0b7b0a771a5a372b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75) = box30328_9_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x6583865365726372537272a032a0532053103210a2b58675b2756572a372a07272a031707120321031b7a0b7a2b572b571a5b275b052a051a1b071b0b3a0b2a07210a0b7b0a771a5a372b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75 box30328_9_gram133_run0_eq (box30328_9_gram133_run32_eq)

def box30328_9_gram133 : Tree 12 := .close 52 0x6583865365726372537272a032a0532053103210a2b58675b2756572a372a07272a031707120321031b7a0b7a2b572b571a5b275b052a051a1b071b0b3a0b2a07210a0b7b0a771a5a372b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75
private theorem box30328_9_gram133_checked : box30328_9_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram132_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram133_run (by decide +kernel)

private def box30328_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram132_right.bind (run row30328Orientation.signs 9 0xb0a7a075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_9_gram134_run0 : Option (Grid 12) := box30328_9_gram134_run0Rows.map Grid.ofRows
private theorem box30328_9_gram134_run0_eq : (box30328_9_gram132_right.bind (run row30328Orientation.signs 9 0xb0a7a075b052a051b210a1b7b0a771a5ba75)) = box30328_9_gram134_run0 := by decide +kernel

private theorem box30328_9_gram134_run : box30328_9_gram132_right.bind (run row30328Orientation.signs 9 0xb0a7a075b052a051b210a1b7b0a771a5ba75) = box30328_9_gram134_run0 :=
  box30328_9_gram134_run0_eq

def box30328_9_gram134 : Tree 12 := .close 9 0xb0a7a075b052a051b210a1b7b0a771a5ba75
private theorem box30328_9_gram134_checked : box30328_9_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram132_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram134_run (by decide +kernel)

def box30328_9_gram132 : Tree 12 := .split 3 0x7120a0737230 5 7 (-138566248743382) box30328_9_gram133 box30328_9_gram134
private theorem box30328_9_gram132_checked : box30328_9_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram128_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram132_run box30328_9_gram132_left_eq box30328_9_gram132_right_eq box30328_9_gram133_checked box30328_9_gram134_checked

def box30328_9_gram128 : Tree 12 := .split 2 0xb0522150 0 7 (88640651402743) box30328_9_gram129 box30328_9_gram132
private theorem box30328_9_gram128_checked : box30328_9_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram128_run box30328_9_gram128_left_eq box30328_9_gram128_right_eq box30328_9_gram129_checked box30328_9_gram132_checked

private def box30328_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram127_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_9_gram135_run0 : Option (Grid 12) := box30328_9_gram135_run0Rows.map Grid.ofRows
private theorem box30328_9_gram135_run0_eq : (box30328_9_gram127_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_9_gram135_run0 := by decide +kernel

private theorem box30328_9_gram135_run : box30328_9_gram127_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_9_gram135_run0 :=
  box30328_9_gram135_run0_eq

private def box30328_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram135_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram135_left : Option (Grid 12) := box30328_9_gram135_leftRows.map Grid.ofRows
private theorem box30328_9_gram135_left_eq : splitChild? row30328Orientation.signs box30328_9_gram135_run0 0 0 0 7 (88640651402743) false = box30328_9_gram135_left := by decide +kernel

private def box30328_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram135_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram135_right : Option (Grid 12) := box30328_9_gram135_rightRows.map Grid.ofRows
private theorem box30328_9_gram135_right_eq : splitChild? row30328Orientation.signs box30328_9_gram135_run0 0 0 0 7 (88640651402743) true = box30328_9_gram135_right := by decide +kernel

private theorem box30328_9_gram136_run : box30328_9_gram135_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram135_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram135_left

private def box30328_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram135_left 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram136_left : Option (Grid 12) := box30328_9_gram136_leftRows.map Grid.ofRows
private theorem box30328_9_gram136_left_eq : splitChild? row30328Orientation.signs box30328_9_gram135_left 0 0 5 7 (-138566248743382) false = box30328_9_gram136_left := by decide +kernel

private def box30328_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram135_left 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram136_right : Option (Grid 12) := box30328_9_gram136_rightRows.map Grid.ofRows
private theorem box30328_9_gram136_right_eq : splitChild? row30328Orientation.signs box30328_9_gram135_left 0 0 5 7 (-138566248743382) true = box30328_9_gram136_right := by decide +kernel

private def box30328_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram136_left.bind (run row30328Orientation.signs 30 0x65838673875365726372537275a053a072a032a0a370a2705320a0b772b5b052a051a1b0b2a032707210a0b7b0a771a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram137_run0 : Option (Grid 12) := box30328_9_gram137_run0Rows.map Grid.ofRows
private theorem box30328_9_gram137_run0_eq : (box30328_9_gram136_left.bind (run row30328Orientation.signs 30 0x65838673875365726372537275a053a072a032a0a370a2705320a0b772b5b052a051a1b0b2a032707210a0b7b0a771a5b052a05172b5a1b5b2a5ba75)) = box30328_9_gram137_run0 := by decide +kernel

private theorem box30328_9_gram137_run : box30328_9_gram136_left.bind (run row30328Orientation.signs 30 0x65838673875365726372537275a053a072a032a0a370a2705320a0b772b5b052a051a1b0b2a032707210a0b7b0a771a5b052a05172b5a1b5b2a5ba75) = box30328_9_gram137_run0 :=
  box30328_9_gram137_run0_eq

def box30328_9_gram137 : Tree 12 := .close 30 0x65838673875365726372537275a053a072a032a0a370a2705320a0b772b5b052a051a1b0b2a032707210a0b7b0a771a5b052a05172b5a1b5b2a5ba75
private theorem box30328_9_gram137_checked : box30328_9_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram136_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram137_run (by decide +kernel)

private def box30328_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram136_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051b210a1b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram138_run0 : Option (Grid 12) := box30328_9_gram138_run0Rows.map Grid.ofRows
private theorem box30328_9_gram138_run0_eq : (box30328_9_gram136_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051b210a1b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_9_gram138_run0 := by decide +kernel

private theorem box30328_9_gram138_run : box30328_9_gram136_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051b210a1b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_9_gram138_run0 :=
  box30328_9_gram138_run0_eq

def box30328_9_gram138 : Tree 12 := .close 15 0xb0a7b075b052a051b210a1b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_9_gram138_checked : box30328_9_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram136_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram138_run (by decide +kernel)

def box30328_9_gram136 : Tree 12 := .split 0 0x0 5 7 (-138566248743382) box30328_9_gram137 box30328_9_gram138
private theorem box30328_9_gram136_checked : box30328_9_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram135_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram136_run box30328_9_gram136_left_eq box30328_9_gram136_right_eq box30328_9_gram137_checked box30328_9_gram138_checked

private def box30328_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram135_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_9_gram139_run0 : Option (Grid 12) := box30328_9_gram139_run0Rows.map Grid.ofRows
private theorem box30328_9_gram139_run0_eq : (box30328_9_gram135_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_9_gram139_run0 := by decide +kernel

private theorem box30328_9_gram139_run : box30328_9_gram135_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_9_gram139_run0 :=
  box30328_9_gram139_run0_eq

private def box30328_9_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram139_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram139_left : Option (Grid 12) := box30328_9_gram139_leftRows.map Grid.ofRows
private theorem box30328_9_gram139_left_eq : splitChild? row30328Orientation.signs box30328_9_gram139_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram139_left := by decide +kernel

private def box30328_9_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram139_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram139_right : Option (Grid 12) := box30328_9_gram139_rightRows.map Grid.ofRows
private theorem box30328_9_gram139_right_eq : splitChild? row30328Orientation.signs box30328_9_gram139_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram139_right := by decide +kernel

private def box30328_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram139_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram140_run0 : Option (Grid 12) := box30328_9_gram140_run0Rows.map Grid.ofRows
private theorem box30328_9_gram140_run0_eq : (box30328_9_gram139_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_9_gram140_run0 := by decide +kernel

private theorem box30328_9_gram140_run : box30328_9_gram139_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_9_gram140_run0 :=
  box30328_9_gram140_run0_eq

private def box30328_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram140_run0 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram140_left : Option (Grid 12) := box30328_9_gram140_leftRows.map Grid.ofRows
private theorem box30328_9_gram140_left_eq : splitChild? row30328Orientation.signs box30328_9_gram140_run0 0 0 0 5 (147137857037959) false = box30328_9_gram140_left := by decide +kernel

private def box30328_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram140_run0 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram140_right : Option (Grid 12) := box30328_9_gram140_rightRows.map Grid.ofRows
private theorem box30328_9_gram140_right_eq : splitChild? row30328Orientation.signs box30328_9_gram140_run0 0 0 0 5 (147137857037959) true = box30328_9_gram140_right := by decide +kernel

private def box30328_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram140_left.bind (run row30328Orientation.signs 32 0x8065658386738073637260726052653272a032a0531063b853b7a2b58675b27587656572a37265b065a072a032a0b37031707120b31031b7a0b7b0a772b5b1a571a5a1756072b052a051a1b071b0b3a0b2a0a3703120a0b7b0a772b5b052b271a051a1b072a07120b0a7a0b5b052a0512150))).map Grid.toRows)
private def box30328_9_gram141_run0 : Option (Grid 12) := box30328_9_gram141_run0Rows.map Grid.ofRows
private theorem box30328_9_gram141_run0_eq : (box30328_9_gram140_left.bind (run row30328Orientation.signs 32 0x8065658386738073637260726052653272a032a0531063b853b7a2b58675b27587656572a37265b065a072a032a0b37031707120b31031b7a0b7b0a772b5b1a571a5a1756072b052a051a1b071b0b3a0b2a0a3703120a0b7b0a772b5b052b271a051a1b072a07120b0a7a0b5b052a0512150)) = box30328_9_gram141_run0 := by decide +kernel

private def box30328_9_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram141_run0.bind (run row30328Orientation.signs 25 0x8065658386738073637260726052653272a032a0531063b853b7a2b58675b27587656572a37265b065a072a032a0b3703170))).map Grid.toRows)
private def box30328_9_gram141_run32 : Option (Grid 12) := box30328_9_gram141_run32Rows.map Grid.ofRows
private theorem box30328_9_gram141_run32_eq : (box30328_9_gram141_run0.bind (run row30328Orientation.signs 25 0x8065658386738073637260726052653272a032a0531063b853b7a2b58675b27587656572a37265b065a072a032a0b3703170)) = box30328_9_gram141_run32 := by decide +kernel

private theorem box30328_9_gram141_run : box30328_9_gram140_left.bind (run row30328Orientation.signs 57 0x8065658386738073637260726052653272a032a0531063b853b7a2b58675b27587656572a37265b065a072a032a0b37031707120b31031b7a0b7b0a772b5b1a571a5a1756072b052a051a1b071b0b3a0b2a0a3703120a0b7b0a772b5b052b271a051a1b072a07120b0a7a0b5b052a0512150) = box30328_9_gram141_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x8065658386738073637260726052653272a032a0531063b853b7a2b58675b27587656572a37265b065a072a032a0b37031707120b31031b7a0b7b0a772b5b1a571a5a1756072b052a051a1b071b0b3a0b2a0a3703120a0b7b0a772b5b052b271a051a1b072a07120b0a7a0b5b052a0512150 box30328_9_gram141_run0_eq (box30328_9_gram141_run32_eq)

def box30328_9_gram141 : Tree 12 := .close 57 0x8065658386738073637260726052653272a032a0531063b853b7a2b58675b27587656572a37265b065a072a032a0b37031707120b31031b7a0b7b0a772b5b1a571a5a1756072b052a051a1b071b0b3a0b2a0a3703120a0b7b0a772b5b052b271a051a1b072a07120b0a7a0b5b052a0512150
private theorem box30328_9_gram141_checked : box30328_9_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram140_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram141_run (by decide +kernel)

private def box30328_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram140_right.bind (run row30328Orientation.signs 32 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150))).map Grid.toRows)
private def box30328_9_gram142_run0 : Option (Grid 12) := box30328_9_gram142_run0Rows.map Grid.ofRows
private theorem box30328_9_gram142_run0_eq : (box30328_9_gram140_right.bind (run row30328Orientation.signs 32 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150)) = box30328_9_gram142_run0 := by decide +kernel

private def box30328_9_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram142_run0.bind (run row30328Orientation.signs 32 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271))).map Grid.toRows)
private def box30328_9_gram142_run32 : Option (Grid 12) := box30328_9_gram142_run32Rows.map Grid.ofRows
private theorem box30328_9_gram142_run32_eq : (box30328_9_gram142_run0.bind (run row30328Orientation.signs 32 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271)) = box30328_9_gram142_run32 := by decide +kernel

private def box30328_9_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram142_run32.bind (run row30328Orientation.signs 13 0x632060b880b6327672b563856085b26565838073865365726372))).map Grid.toRows)
private def box30328_9_gram142_run64 : Option (Grid 12) := box30328_9_gram142_run64Rows.map Grid.ofRows
private theorem box30328_9_gram142_run64_eq : (box30328_9_gram142_run32.bind (run row30328Orientation.signs 13 0x632060b880b6327672b563856085b26565838073865365726372)) = box30328_9_gram142_run64 := by decide +kernel

private theorem box30328_9_gram142_run : box30328_9_gram140_right.bind (run row30328Orientation.signs 77 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150) = box30328_9_gram142_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150 box30328_9_gram142_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271 box30328_9_gram142_run32_eq (box30328_9_gram142_run64_eq))

def box30328_9_gram142 : Tree 12 := .close 77 0x632060b880b6327672b563856085b26565838073865365726372607272a032a0531063b8a2b5867587656572a372a072b271b071a05165b0a1b071b072a032a031706510b310a2b5b1a5a372a17261723172a0726072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150
private theorem box30328_9_gram142_checked : box30328_9_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram140_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram142_run (by decide +kernel)

def box30328_9_gram140 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (147137857037959) box30328_9_gram141 box30328_9_gram142
private theorem box30328_9_gram140_checked : box30328_9_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram139_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram140_run box30328_9_gram140_left_eq box30328_9_gram140_right_eq box30328_9_gram141_checked box30328_9_gram142_checked

private def box30328_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram139_right.bind (run row30328Orientation.signs 4 0x87b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram143_run0 : Option (Grid 12) := box30328_9_gram143_run0Rows.map Grid.ofRows
private theorem box30328_9_gram143_run0_eq : (box30328_9_gram139_right.bind (run row30328Orientation.signs 4 0x87b5a1b5b2a5ba75)) = box30328_9_gram143_run0 := by decide +kernel

private theorem box30328_9_gram143_run : box30328_9_gram139_right.bind (run row30328Orientation.signs 4 0x87b5a1b5b2a5ba75) = box30328_9_gram143_run0 :=
  box30328_9_gram143_run0_eq

private def box30328_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram143_run0 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram143_left : Option (Grid 12) := box30328_9_gram143_leftRows.map Grid.ofRows
private theorem box30328_9_gram143_left_eq : splitChild? row30328Orientation.signs box30328_9_gram143_run0 0 0 0 5 (147137857037959) false = box30328_9_gram143_left := by decide +kernel

private def box30328_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram143_run0 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram143_right : Option (Grid 12) := box30328_9_gram143_rightRows.map Grid.ofRows
private theorem box30328_9_gram143_right_eq : splitChild? row30328Orientation.signs box30328_9_gram143_run0 0 0 0 5 (147137857037959) true = box30328_9_gram143_right := by decide +kernel

private def box30328_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram143_left.bind (run row30328Orientation.signs 12 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_9_gram144_run0 : Option (Grid 12) := box30328_9_gram144_run0Rows.map Grid.ofRows
private theorem box30328_9_gram144_run0_eq : (box30328_9_gram143_left.bind (run row30328Orientation.signs 12 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a0512150)) = box30328_9_gram144_run0 := by decide +kernel

private theorem box30328_9_gram144_run : box30328_9_gram143_left.bind (run row30328Orientation.signs 12 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a0512150) = box30328_9_gram144_run0 :=
  box30328_9_gram144_run0_eq

def box30328_9_gram144 : Tree 12 := .close 12 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a0512150
private theorem box30328_9_gram144_checked : box30328_9_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram143_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram144_run (by decide +kernel)

private def box30328_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram143_right.bind (run row30328Orientation.signs 7 0x712072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_9_gram145_run0 : Option (Grid 12) := box30328_9_gram145_run0Rows.map Grid.ofRows
private theorem box30328_9_gram145_run0_eq : (box30328_9_gram143_right.bind (run row30328Orientation.signs 7 0x712072b571a5a152b052b2512150)) = box30328_9_gram145_run0 := by decide +kernel

private theorem box30328_9_gram145_run : box30328_9_gram143_right.bind (run row30328Orientation.signs 7 0x712072b571a5a152b052b2512150) = box30328_9_gram145_run0 :=
  box30328_9_gram145_run0_eq

private def box30328_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram145_run0 0 0 0 7 (100340092529786) false).map Grid.toRows)
private def box30328_9_gram145_left : Option (Grid 12) := box30328_9_gram145_leftRows.map Grid.ofRows
private theorem box30328_9_gram145_left_eq : splitChild? row30328Orientation.signs box30328_9_gram145_run0 0 0 0 7 (100340092529786) false = box30328_9_gram145_left := by decide +kernel

private def box30328_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram145_run0 0 0 0 7 (100340092529786) true).map Grid.toRows)
private def box30328_9_gram145_right : Option (Grid 12) := box30328_9_gram145_rightRows.map Grid.ofRows
private theorem box30328_9_gram145_right_eq : splitChild? row30328Orientation.signs box30328_9_gram145_run0 0 0 0 7 (100340092529786) true = box30328_9_gram145_right := by decide +kernel

private def box30328_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram145_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7b075b052b27171207210))).map Grid.toRows)
private def box30328_9_gram146_run0 : Option (Grid 12) := box30328_9_gram146_run0Rows.map Grid.ofRows
private theorem box30328_9_gram146_run0_eq : (box30328_9_gram145_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7b075b052b27171207210)) = box30328_9_gram146_run0 := by decide +kernel

private theorem box30328_9_gram146_run : box30328_9_gram145_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7b075b052b27171207210) = box30328_9_gram146_run0 :=
  box30328_9_gram146_run0_eq

def box30328_9_gram146 : Tree 12 := .close 8 0xa520a210a0b7b075b052b27171207210
private theorem box30328_9_gram146_checked : box30328_9_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram146_run (by decide +kernel)

private def box30328_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram145_right.bind (run row30328Orientation.signs 31 0x8752873282a072a032a0a8b782b6a2b58675b27587656572a372a0513270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230))).map Grid.toRows)
private def box30328_9_gram147_run0 : Option (Grid 12) := box30328_9_gram147_run0Rows.map Grid.ofRows
private theorem box30328_9_gram147_run0_eq : (box30328_9_gram145_right.bind (run row30328Orientation.signs 31 0x8752873282a072a032a0a8b782b6a2b58675b27587656572a372a0513270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230)) = box30328_9_gram147_run0 := by decide +kernel

private theorem box30328_9_gram147_run : box30328_9_gram145_right.bind (run row30328Orientation.signs 31 0x8752873282a072a032a0a8b782b6a2b58675b27587656572a372a0513270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230) = box30328_9_gram147_run0 :=
  box30328_9_gram147_run0_eq

def box30328_9_gram147 : Tree 12 := .close 31 0x8752873282a072a032a0a8b782b6a2b58675b27587656572a372a0513270a1207210a0b7a2b572b571a5a172b05272a07120b210b0a7a0b5a07380737230
private theorem box30328_9_gram147_checked : box30328_9_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram147_run (by decide +kernel)

def box30328_9_gram145 : Tree 12 := .split 7 0x712072b571a5a152b052b2512150 0 7 (100340092529786) box30328_9_gram146 box30328_9_gram147
private theorem box30328_9_gram145_checked : box30328_9_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram145_run box30328_9_gram145_left_eq box30328_9_gram145_right_eq box30328_9_gram146_checked box30328_9_gram147_checked

def box30328_9_gram143 : Tree 12 := .split 4 0x87b5a1b5b2a5ba75 0 5 (147137857037959) box30328_9_gram144 box30328_9_gram145
private theorem box30328_9_gram143_checked : box30328_9_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram139_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram143_run box30328_9_gram143_left_eq box30328_9_gram143_right_eq box30328_9_gram144_checked box30328_9_gram145_checked

def box30328_9_gram139 : Tree 12 := .split 1 0xa073 5 7 (-138566248743382) box30328_9_gram140 box30328_9_gram143
private theorem box30328_9_gram139_checked : box30328_9_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram139_run box30328_9_gram139_left_eq box30328_9_gram139_right_eq box30328_9_gram140_checked box30328_9_gram143_checked

def box30328_9_gram135 : Tree 12 := .split 1 0x2150 0 7 (88640651402743) box30328_9_gram136 box30328_9_gram139
private theorem box30328_9_gram135_checked : box30328_9_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram135_run box30328_9_gram135_left_eq box30328_9_gram135_right_eq box30328_9_gram136_checked box30328_9_gram139_checked

def box30328_9_gram127 : Tree 12 := .split 2 0xa1b5ba75 0 5 (135438415910916) box30328_9_gram128 box30328_9_gram135
theorem box30328_9_gram127_checked : box30328_9_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram127_run box30328_9_gram127_left_eq box30328_9_gram127_right_eq box30328_9_gram128_checked box30328_9_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
