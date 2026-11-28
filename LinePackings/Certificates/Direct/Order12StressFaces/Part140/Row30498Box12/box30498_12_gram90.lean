module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram82_right.bind (run row30498Orientation.signs 2 0x215050a2))).map Grid.toRows)
private def box30498_12_gram90_run0 : Option (Grid 12) := box30498_12_gram90_run0Rows.map Grid.ofRows
private theorem box30498_12_gram90_run0_eq : (box30498_12_gram82_right.bind (run row30498Orientation.signs 2 0x215050a2)) = box30498_12_gram90_run0 := by decide +kernel

private theorem box30498_12_gram90_run : box30498_12_gram82_right.bind (run row30498Orientation.signs 2 0x215050a2) = box30498_12_gram90_run0 :=
  box30498_12_gram90_run0_eq

private def box30498_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram90_run0 0 0 2 10 (-76395330172831) false).map Grid.toRows)
private def box30498_12_gram90_left : Option (Grid 12) := box30498_12_gram90_leftRows.map Grid.ofRows
private theorem box30498_12_gram90_left_eq : splitChild? row30498Orientation.signs box30498_12_gram90_run0 0 0 2 10 (-76395330172831) false = box30498_12_gram90_left := by decide +kernel

private def box30498_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram90_run0 0 0 2 10 (-76395330172831) true).map Grid.toRows)
private def box30498_12_gram90_right : Option (Grid 12) := box30498_12_gram90_rightRows.map Grid.ofRows
private theorem box30498_12_gram90_right_eq : splitChild? row30498Orientation.signs box30498_12_gram90_run0 0 0 2 10 (-76395330172831) true = box30498_12_gram90_right := by decide +kernel

private def box30498_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram90_left.bind (run row30498Orientation.signs 2 0x76a2a082))).map Grid.toRows)
private def box30498_12_gram91_run0 : Option (Grid 12) := box30498_12_gram91_run0Rows.map Grid.ofRows
private theorem box30498_12_gram91_run0_eq : (box30498_12_gram90_left.bind (run row30498Orientation.signs 2 0x76a2a082)) = box30498_12_gram91_run0 := by decide +kernel

private theorem box30498_12_gram91_run : box30498_12_gram90_left.bind (run row30498Orientation.signs 2 0x76a2a082) = box30498_12_gram91_run0 :=
  box30498_12_gram91_run0_eq

private def box30498_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram91_run0 0 0 5 10 (93163326740848) false).map Grid.toRows)
private def box30498_12_gram91_left : Option (Grid 12) := box30498_12_gram91_leftRows.map Grid.ofRows
private theorem box30498_12_gram91_left_eq : splitChild? row30498Orientation.signs box30498_12_gram91_run0 0 0 5 10 (93163326740848) false = box30498_12_gram91_left := by decide +kernel

private def box30498_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram91_run0 0 0 5 10 (93163326740848) true).map Grid.toRows)
private def box30498_12_gram91_right : Option (Grid 12) := box30498_12_gram91_rightRows.map Grid.ofRows
private theorem box30498_12_gram91_right_eq : splitChild? row30498Orientation.signs box30498_12_gram91_run0 0 0 5 10 (93163326740848) true = box30498_12_gram91_right := by decide +kernel

private def box30498_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram91_left.bind (run row30498Orientation.signs 32 0x549774a5549774a571a5a19454717120549774a521a5a975a1759175a1545471712095b75497807370a2a082b762215095b787a582a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_12_gram92_run0 : Option (Grid 12) := box30498_12_gram92_run0Rows.map Grid.ofRows
private theorem box30498_12_gram92_run0_eq : (box30498_12_gram91_left.bind (run row30498Orientation.signs 32 0x549774a5549774a571a5a19454717120549774a521a5a975a1759175a1545471712095b75497807370a2a082b762215095b787a582a5b765b26575a265a250a2)) = box30498_12_gram92_run0 := by decide +kernel

private theorem box30498_12_gram92_run : box30498_12_gram91_left.bind (run row30498Orientation.signs 32 0x549774a5549774a571a5a19454717120549774a521a5a975a1759175a1545471712095b75497807370a2a082b762215095b787a582a5b765b26575a265a250a2) = box30498_12_gram92_run0 :=
  box30498_12_gram92_run0_eq

private def box30498_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram92_run0 0 0 2 10 (-79162395099963) false).map Grid.toRows)
private def box30498_12_gram92_left : Option (Grid 12) := box30498_12_gram92_leftRows.map Grid.ofRows
private theorem box30498_12_gram92_left_eq : splitChild? row30498Orientation.signs box30498_12_gram92_run0 0 0 2 10 (-79162395099963) false = box30498_12_gram92_left := by decide +kernel

private def box30498_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram92_run0 0 0 2 10 (-79162395099963) true).map Grid.toRows)
private def box30498_12_gram92_right : Option (Grid 12) := box30498_12_gram92_rightRows.map Grid.ofRows
private theorem box30498_12_gram92_right_eq : splitChild? row30498Orientation.signs box30498_12_gram92_run0 0 0 2 10 (-79162395099963) true = box30498_12_gram92_right := by decide +kernel

private def box30498_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram92_left.bind (run row30498Orientation.signs 14 0x821081a521a5a1b4a154ba6254b7b49774a5b175b76576a275a265a2))).map Grid.toRows)
private def box30498_12_gram93_run0 : Option (Grid 12) := box30498_12_gram93_run0Rows.map Grid.ofRows
private theorem box30498_12_gram93_run0_eq : (box30498_12_gram92_left.bind (run row30498Orientation.signs 14 0x821081a521a5a1b4a154ba6254b7b49774a5b175b76576a275a265a2)) = box30498_12_gram93_run0 := by decide +kernel

private theorem box30498_12_gram93_run : box30498_12_gram92_left.bind (run row30498Orientation.signs 14 0x821081a521a5a1b4a154ba6254b7b49774a5b175b76576a275a265a2) = box30498_12_gram93_run0 :=
  box30498_12_gram93_run0_eq

def box30498_12_gram93 : Tree 12 := .close 14 0x821081a521a5a1b4a154ba6254b7b49774a5b175b76576a275a265a2
private theorem box30498_12_gram93_checked : box30498_12_gram93.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram93_run (by decide +kernel)

private def box30498_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram92_right.bind (run row30498Orientation.signs 26 0x821081a521a5a1b4807370a2a082ba6221508120b49774a582a521a5b475b175b765b265807387a276a275a265a250a2a0825471))).map Grid.toRows)
private def box30498_12_gram94_run0 : Option (Grid 12) := box30498_12_gram94_run0Rows.map Grid.ofRows
private theorem box30498_12_gram94_run0_eq : (box30498_12_gram92_right.bind (run row30498Orientation.signs 26 0x821081a521a5a1b4807370a2a082ba6221508120b49774a582a521a5b475b175b765b265807387a276a275a265a250a2a0825471)) = box30498_12_gram94_run0 := by decide +kernel

private theorem box30498_12_gram94_run : box30498_12_gram92_right.bind (run row30498Orientation.signs 26 0x821081a521a5a1b4807370a2a082ba6221508120b49774a582a521a5b475b175b765b265807387a276a275a265a250a2a0825471) = box30498_12_gram94_run0 :=
  box30498_12_gram94_run0_eq

def box30498_12_gram94 : Tree 12 := .close 26 0x821081a521a5a1b4807370a2a082ba6221508120b49774a582a521a5b475b175b765b265807387a276a275a265a250a2a0825471
private theorem box30498_12_gram94_checked : box30498_12_gram94.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram94_run (by decide +kernel)

def box30498_12_gram92 : Tree 12 := .split 32 0x549774a5549774a571a5a19454717120549774a521a5a975a1759175a1545471712095b75497807370a2a082b762215095b787a582a5b765b26575a265a250a2 2 10 (-79162395099963) box30498_12_gram93 box30498_12_gram94
private theorem box30498_12_gram92_checked : box30498_12_gram92.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram91_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram92_run box30498_12_gram92_left_eq box30498_12_gram92_right_eq box30498_12_gram93_checked box30498_12_gram94_checked

private def box30498_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram91_right.bind (run row30498Orientation.signs 17 0x54717120a1b02150b0a250a2a082807370a2a08287a582a5ba756475b26575a265a2))).map Grid.toRows)
private def box30498_12_gram95_run0 : Option (Grid 12) := box30498_12_gram95_run0Rows.map Grid.ofRows
private theorem box30498_12_gram95_run0_eq : (box30498_12_gram91_right.bind (run row30498Orientation.signs 17 0x54717120a1b02150b0a250a2a082807370a2a08287a582a5ba756475b26575a265a2)) = box30498_12_gram95_run0 := by decide +kernel

private theorem box30498_12_gram95_run : box30498_12_gram91_right.bind (run row30498Orientation.signs 17 0x54717120a1b02150b0a250a2a082807370a2a08287a582a5ba756475b26575a265a2) = box30498_12_gram95_run0 :=
  box30498_12_gram95_run0_eq

private def box30498_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram95_run0 0 0 2 10 (-79162395099963) false).map Grid.toRows)
private def box30498_12_gram95_left : Option (Grid 12) := box30498_12_gram95_leftRows.map Grid.ofRows
private theorem box30498_12_gram95_left_eq : splitChild? row30498Orientation.signs box30498_12_gram95_run0 0 0 2 10 (-79162395099963) false = box30498_12_gram95_left := by decide +kernel

private def box30498_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram95_run0 0 0 2 10 (-79162395099963) true).map Grid.toRows)
private def box30498_12_gram95_right : Option (Grid 12) := box30498_12_gram95_rightRows.map Grid.ofRows
private theorem box30498_12_gram95_right_eq : splitChild? row30498Orientation.signs box30498_12_gram95_run0 0 0 2 10 (-79162395099963) true = box30498_12_gram95_right := by decide +kernel

private def box30498_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram95_left.bind (run row30498Orientation.signs 32 0x542142a04280218042ba54b7b49784a574a581a521a5b475a19497839842547140514280712092ba549792b698a584a574a542a521a5a9759675a175917571b4a954807387a25471405171b0712095b754b7b49742a674a582a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082ba62))).map Grid.toRows)
private def box30498_12_gram96_run0 : Option (Grid 12) := box30498_12_gram96_run0Rows.map Grid.ofRows
private theorem box30498_12_gram96_run0_eq : (box30498_12_gram95_left.bind (run row30498Orientation.signs 32 0x542142a04280218042ba54b7b49784a574a581a521a5b475a19497839842547140514280712092ba549792b698a584a574a542a521a5a9759675a175917571b4a954807387a25471405171b0712095b754b7b49742a674a582a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082ba62)) = box30498_12_gram96_run0 := by decide +kernel

private def box30498_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram96_run0.bind (run row30498Orientation.signs 29 0x542142a04280218042ba54b7b49784a574a581a521a5b475a19497839842547140514280712092ba549792b698a584a574a542a521a5a9759675))).map Grid.toRows)
private def box30498_12_gram96_run32 : Option (Grid 12) := box30498_12_gram96_run32Rows.map Grid.ofRows
private theorem box30498_12_gram96_run32_eq : (box30498_12_gram96_run0.bind (run row30498Orientation.signs 29 0x542142a04280218042ba54b7b49784a574a581a521a5b475a19497839842547140514280712092ba549792b698a584a574a542a521a5a9759675)) = box30498_12_gram96_run32 := by decide +kernel

private theorem box30498_12_gram96_run : box30498_12_gram95_left.bind (run row30498Orientation.signs 61 0x542142a04280218042ba54b7b49784a574a581a521a5b475a19497839842547140514280712092ba549792b698a584a574a542a521a5a9759675a175917571b4a954807387a25471405171b0712095b754b7b49742a674a582a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082ba62) = box30498_12_gram96_run32 :=
  run_from_eq row30498Orientation.signs 32 29 0x542142a04280218042ba54b7b49784a574a581a521a5b475a19497839842547140514280712092ba549792b698a584a574a542a521a5a9759675a175917571b4a954807387a25471405171b0712095b754b7b49742a674a582a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082ba62 box30498_12_gram96_run0_eq (box30498_12_gram96_run32_eq)

def box30498_12_gram96 : Tree 12 := .close 61 0x542142a04280218042ba54b7b49784a574a581a521a5b475a19497839842547140514280712092ba549792b698a584a574a542a521a5a9759675a175917571b4a954807387a25471405171b0712095b754b7b49742a674a582a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082ba62
private theorem box30498_12_gram96_checked : box30498_12_gram96.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram96_run (by decide +kernel)

private def box30498_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram95_right.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a270a250a2a082547140512150712053a895b754b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_12_gram97_run0 : Option (Grid 12) := box30498_12_gram97_run0Rows.map Grid.ofRows
private theorem box30498_12_gram97_run0_eq : (box30498_12_gram95_right.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a270a250a2a082547140512150712053a895b754b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a270a250a2a082)) = box30498_12_gram97_run0 := by decide +kernel

private def box30498_12_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram97_run0.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a2))).map Grid.toRows)
private def box30498_12_gram97_run32 : Option (Grid 12) := box30498_12_gram97_run32Rows.map Grid.ofRows
private theorem box30498_12_gram97_run32_eq : (box30498_12_gram97_run0.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a2)) = box30498_12_gram97_run32 := by decide +kernel

private def box30498_12_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram97_run32.bind (run row30498Orientation.signs 7 0x759497839873874397a284a254a2))).map Grid.toRows)
private def box30498_12_gram97_run64 : Option (Grid 12) := box30498_12_gram97_run64Rows.map Grid.ofRows
private theorem box30498_12_gram97_run64_eq : (box30498_12_gram97_run32.bind (run row30498Orientation.signs 7 0x759497839873874397a284a254a2)) = box30498_12_gram97_run64 := by decide +kernel

private theorem box30498_12_gram97_run : box30498_12_gram95_right.bind (run row30498Orientation.signs 71 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a270a250a2a082547140512150712053a895b754b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a270a250a2a082) = box30498_12_gram97_run64 :=
  run_from_eq row30498Orientation.signs 32 39 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a270a250a2a082547140512150712053a895b754b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a270a250a2a082 box30498_12_gram97_run0_eq (run_from_eq row30498Orientation.signs 32 7 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a2 box30498_12_gram97_run32_eq (box30498_12_gram97_run64_eq))

def box30498_12_gram97 : Tree 12 := .close 71 0x759497839873874397a284a254a2a942984284a042a092ba43b992a784a574a542a540a5a975b475b375a954807370a2a082547140515041712053a85497a38792b674a540a5a37571b4807387a270a250a2a082547140512150712053a895b754b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a270a250a2a082
private theorem box30498_12_gram97_checked : box30498_12_gram97.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram95_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram97_run (by decide +kernel)

def box30498_12_gram95 : Tree 12 := .split 17 0x54717120a1b02150b0a250a2a082807370a2a08287a582a5ba756475b26575a265a2 2 10 (-79162395099963) box30498_12_gram96 box30498_12_gram97
private theorem box30498_12_gram95_checked : box30498_12_gram95.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram91_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram95_run box30498_12_gram95_left_eq box30498_12_gram95_right_eq box30498_12_gram96_checked box30498_12_gram97_checked

def box30498_12_gram91 : Tree 12 := .split 2 0x76a2a082 5 10 (93163326740848) box30498_12_gram92 box30498_12_gram95
private theorem box30498_12_gram91_checked : box30498_12_gram91.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram90_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram91_run box30498_12_gram91_left_eq box30498_12_gram91_right_eq box30498_12_gram92_checked box30498_12_gram95_checked

private def box30498_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram90_right.bind (run row30498Orientation.signs 7 0x215050a2a08242a782a576a2a120))).map Grid.toRows)
private def box30498_12_gram98_run0 : Option (Grid 12) := box30498_12_gram98_run0Rows.map Grid.ofRows
private theorem box30498_12_gram98_run0_eq : (box30498_12_gram90_right.bind (run row30498Orientation.signs 7 0x215050a2a08242a782a576a2a120)) = box30498_12_gram98_run0 := by decide +kernel

private theorem box30498_12_gram98_run : box30498_12_gram90_right.bind (run row30498Orientation.signs 7 0x215050a2a08242a782a576a2a120) = box30498_12_gram98_run0 :=
  box30498_12_gram98_run0_eq

private def box30498_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram98_run0 0 0 5 10 (93163326740848) false).map Grid.toRows)
private def box30498_12_gram98_left : Option (Grid 12) := box30498_12_gram98_leftRows.map Grid.ofRows
private theorem box30498_12_gram98_left_eq : splitChild? row30498Orientation.signs box30498_12_gram98_run0 0 0 5 10 (93163326740848) false = box30498_12_gram98_left := by decide +kernel

private def box30498_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram98_run0 0 0 5 10 (93163326740848) true).map Grid.toRows)
private def box30498_12_gram98_right : Option (Grid 12) := box30498_12_gram98_rightRows.map Grid.ofRows
private theorem box30498_12_gram98_right_eq : splitChild? row30498Orientation.signs box30498_12_gram98_run0 0 0 5 10 (93163326740848) true = box30498_12_gram98_right := by decide +kernel

private def box30498_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram98_left.bind (run row30498Orientation.signs 32 0x549774a571a5a194549774a591755471549774a571a5a185a19454718120549774a5549774a591755471712095b75497a975807370a2a082b76295b787a582a5b765b26575a265a2))).map Grid.toRows)
private def box30498_12_gram99_run0 : Option (Grid 12) := box30498_12_gram99_run0Rows.map Grid.ofRows
private theorem box30498_12_gram99_run0_eq : (box30498_12_gram98_left.bind (run row30498Orientation.signs 32 0x549774a571a5a194549774a591755471549774a571a5a185a19454718120549774a5549774a591755471712095b75497a975807370a2a082b76295b787a582a5b765b26575a265a2)) = box30498_12_gram99_run0 := by decide +kernel

private def box30498_12_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram99_run0.bind (run row30498Orientation.signs 4 0x549774a571a5a194))).map Grid.toRows)
private def box30498_12_gram99_run32 : Option (Grid 12) := box30498_12_gram99_run32Rows.map Grid.ofRows
private theorem box30498_12_gram99_run32_eq : (box30498_12_gram99_run0.bind (run row30498Orientation.signs 4 0x549774a571a5a194)) = box30498_12_gram99_run32 := by decide +kernel

private theorem box30498_12_gram99_run : box30498_12_gram98_left.bind (run row30498Orientation.signs 36 0x549774a571a5a194549774a591755471549774a571a5a185a19454718120549774a5549774a591755471712095b75497a975807370a2a082b76295b787a582a5b765b26575a265a2) = box30498_12_gram99_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x549774a571a5a194549774a591755471549774a571a5a185a19454718120549774a5549774a591755471712095b75497a975807370a2a082b76295b787a582a5b765b26575a265a2 box30498_12_gram99_run0_eq (box30498_12_gram99_run32_eq)

private def box30498_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram99_run32 0 0 2 10 (-73628265245699) false).map Grid.toRows)
private def box30498_12_gram99_left : Option (Grid 12) := box30498_12_gram99_leftRows.map Grid.ofRows
private theorem box30498_12_gram99_left_eq : splitChild? row30498Orientation.signs box30498_12_gram99_run32 0 0 2 10 (-73628265245699) false = box30498_12_gram99_left := by decide +kernel

private def box30498_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram99_run32 0 0 2 10 (-73628265245699) true).map Grid.toRows)
private def box30498_12_gram99_right : Option (Grid 12) := box30498_12_gram99_rightRows.map Grid.ofRows
private theorem box30498_12_gram99_right_eq : splitChild? row30498Orientation.signs box30498_12_gram99_run32 0 0 2 10 (-73628265245699) true = box30498_12_gram99_right := by decide +kernel

private def box30498_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram99_left.bind (run row30498Orientation.signs 27 0x821081a521a5a1b4a154807387a270a2a082ba6254718120712054b7b49774a582a521a5b175b765b265807375a265a270a2a0825471))).map Grid.toRows)
private def box30498_12_gram100_run0 : Option (Grid 12) := box30498_12_gram100_run0Rows.map Grid.ofRows
private theorem box30498_12_gram100_run0_eq : (box30498_12_gram99_left.bind (run row30498Orientation.signs 27 0x821081a521a5a1b4a154807387a270a2a082ba6254718120712054b7b49774a582a521a5b175b765b265807375a265a270a2a0825471)) = box30498_12_gram100_run0 := by decide +kernel

private theorem box30498_12_gram100_run : box30498_12_gram99_left.bind (run row30498Orientation.signs 27 0x821081a521a5a1b4a154807387a270a2a082ba6254718120712054b7b49774a582a521a5b175b765b265807375a265a270a2a0825471) = box30498_12_gram100_run0 :=
  box30498_12_gram100_run0_eq

def box30498_12_gram100 : Tree 12 := .close 27 0x821081a521a5a1b4a154807387a270a2a082ba6254718120712054b7b49774a582a521a5b175b765b265807375a265a270a2a0825471
private theorem box30498_12_gram100_checked : box30498_12_gram100.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram99_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram100_run (by decide +kernel)

private def box30498_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram99_right.bind (run row30498Orientation.signs 28 0x10a5a1b450a4a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051))).map Grid.toRows)
private def box30498_12_gram101_run0 : Option (Grid 12) := box30498_12_gram101_run0Rows.map Grid.ofRows
private theorem box30498_12_gram101_run0_eq : (box30498_12_gram99_right.bind (run row30498Orientation.signs 28 0x10a5a1b450a4a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051)) = box30498_12_gram101_run0 := by decide +kernel

private theorem box30498_12_gram101_run : box30498_12_gram99_right.bind (run row30498Orientation.signs 28 0x10a5a1b450a4a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051) = box30498_12_gram101_run0 :=
  box30498_12_gram101_run0_eq

def box30498_12_gram101 : Tree 12 := .close 28 0x10a5a1b450a4a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051
private theorem box30498_12_gram101_checked : box30498_12_gram101.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram101_run (by decide +kernel)

def box30498_12_gram99 : Tree 12 := .split 36 0x549774a571a5a194549774a591755471549774a571a5a185a19454718120549774a5549774a591755471712095b75497a975807370a2a082b76295b787a582a5b765b26575a265a2 2 10 (-73628265245699) box30498_12_gram100 box30498_12_gram101
private theorem box30498_12_gram99_checked : box30498_12_gram99.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram99_run box30498_12_gram99_left_eq box30498_12_gram99_right_eq box30498_12_gram100_checked box30498_12_gram101_checked

private def box30498_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram98_right.bind (run row30498Orientation.signs 6 0x7120807370a287a582a575a2))).map Grid.toRows)
private def box30498_12_gram102_run0 : Option (Grid 12) := box30498_12_gram102_run0Rows.map Grid.ofRows
private theorem box30498_12_gram102_run0_eq : (box30498_12_gram98_right.bind (run row30498Orientation.signs 6 0x7120807370a287a582a575a2)) = box30498_12_gram102_run0 := by decide +kernel

private theorem box30498_12_gram102_run : box30498_12_gram98_right.bind (run row30498Orientation.signs 6 0x7120807370a287a582a575a2) = box30498_12_gram102_run0 :=
  box30498_12_gram102_run0_eq

private def box30498_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram102_run0 0 0 2 10 (-73628265245699) false).map Grid.toRows)
private def box30498_12_gram102_left : Option (Grid 12) := box30498_12_gram102_leftRows.map Grid.ofRows
private theorem box30498_12_gram102_left_eq : splitChild? row30498Orientation.signs box30498_12_gram102_run0 0 0 2 10 (-73628265245699) false = box30498_12_gram102_left := by decide +kernel

private def box30498_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram102_run0 0 0 2 10 (-73628265245699) true).map Grid.toRows)
private def box30498_12_gram102_right : Option (Grid 12) := box30498_12_gram102_rightRows.map Grid.ofRows
private theorem box30498_12_gram102_right_eq : splitChild? row30498Orientation.signs box30498_12_gram102_run0 0 0 2 10 (-73628265245699) true = box30498_12_gram102_right := by decide +kernel

private def box30498_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram102_left.bind (run row30498Orientation.signs 32 0x874384a242a0428043b974a540a5b475b375a08254714051712053a85497a38784a574a5a375807387a270a250a2a0825471215053a895b754b7b497a38774a582a5b475b765807387a276a275a265a270a250a2a0825471))).map Grid.toRows)
private def box30498_12_gram103_run0 : Option (Grid 12) := box30498_12_gram103_run0Rows.map Grid.ofRows
private theorem box30498_12_gram103_run0_eq : (box30498_12_gram102_left.bind (run row30498Orientation.signs 32 0x874384a242a0428043b974a540a5b475b375a08254714051712053a85497a38784a574a5a375807387a270a250a2a0825471215053a895b754b7b497a38774a582a5b475b765807387a276a275a265a270a250a2a0825471)) = box30498_12_gram103_run0 := by decide +kernel

private def box30498_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram103_run0.bind (run row30498Orientation.signs 12 0x874384a242a0428043b974a540a5b475b375a08254714051))).map Grid.toRows)
private def box30498_12_gram103_run32 : Option (Grid 12) := box30498_12_gram103_run32Rows.map Grid.ofRows
private theorem box30498_12_gram103_run32_eq : (box30498_12_gram103_run0.bind (run row30498Orientation.signs 12 0x874384a242a0428043b974a540a5b475b375a08254714051)) = box30498_12_gram103_run32 := by decide +kernel

private theorem box30498_12_gram103_run : box30498_12_gram102_left.bind (run row30498Orientation.signs 44 0x874384a242a0428043b974a540a5b475b375a08254714051712053a85497a38784a574a5a375807387a270a250a2a0825471215053a895b754b7b497a38774a582a5b475b765807387a276a275a265a270a250a2a0825471) = box30498_12_gram103_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x874384a242a0428043b974a540a5b475b375a08254714051712053a85497a38784a574a5a375807387a270a250a2a0825471215053a895b754b7b497a38774a582a5b475b765807387a276a275a265a270a250a2a0825471 box30498_12_gram103_run0_eq (box30498_12_gram103_run32_eq)

def box30498_12_gram103 : Tree 12 := .close 44 0x874384a242a0428043b974a540a5b475b375a08254714051712053a85497a38784a574a5a375807387a270a250a2a0825471215053a895b754b7b497a38774a582a5b475b765807387a276a275a265a270a250a2a0825471
private theorem box30498_12_gram103_checked : box30498_12_gram103.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram103_run (by decide +kernel)

private def box30498_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram102_right.bind (run row30498Orientation.signs 32 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a154807387a270a250a2a082ba62547140512150712053a895b754b7b497a38774a582a521a5ba75a975b475a175b765b265807387a276a275a265a270a250a2a0825471))).map Grid.toRows)
private def box30498_12_gram104_run0 : Option (Grid 12) := box30498_12_gram104_run0Rows.map Grid.ofRows
private theorem box30498_12_gram104_run0_eq : (box30498_12_gram102_right.bind (run row30498Orientation.signs 32 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a154807387a270a250a2a082ba62547140512150712053a895b754b7b497a38774a582a521a5ba75a975b475a175b765b265807387a276a275a265a270a250a2a0825471)) = box30498_12_gram104_run0 := by decide +kernel

private def box30498_12_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram104_run0.bind (run row30498Orientation.signs 32 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a1548073))).map Grid.toRows)
private def box30498_12_gram104_run32 : Option (Grid 12) := box30498_12_gram104_run32Rows.map Grid.ofRows
private theorem box30498_12_gram104_run32_eq : (box30498_12_gram104_run0.bind (run row30498Orientation.signs 32 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a1548073)) = box30498_12_gram104_run32 := by decide +kernel

private def box30498_12_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram104_run32.bind (run row30498Orientation.signs 8 0x541040ba50a854b7b49774a57495b475))).map Grid.toRows)
private def box30498_12_gram104_run64 : Option (Grid 12) := box30498_12_gram104_run64Rows.map Grid.ofRows
private theorem box30498_12_gram104_run64_eq : (box30498_12_gram104_run32.bind (run row30498Orientation.signs 8 0x541040ba50a854b7b49774a57495b475)) = box30498_12_gram104_run64 := by decide +kernel

private theorem box30498_12_gram104_run : box30498_12_gram102_right.bind (run row30498Orientation.signs 72 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a154807387a270a250a2a082ba62547140512150712053a895b754b7b497a38774a582a521a5ba75a975b475a175b765b265807387a276a275a265a270a250a2a0825471) = box30498_12_gram104_run64 :=
  run_from_eq row30498Orientation.signs 32 40 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a154807387a270a250a2a082ba62547140512150712053a895b754b7b497a38774a582a521a5ba75a975b475a175b765b265807387a276a275a265a270a250a2a0825471 box30498_12_gram104_run0_eq (run_from_eq row30498Orientation.signs 32 8 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a1548073 box30498_12_gram104_run32_eq (box30498_12_gram104_run64_eq))

def box30498_12_gram104 : Tree 12 := .close 72 0x541040ba50a854b7b49774a57495b475b0a4a05497838073985370a2a082b052984254714051504142809230712092ba53a832a7b4975497a38784a574a542a521a590a540a5a975a375a954a154807387a270a250a2a082ba62547140512150712053a895b754b7b497a38774a582a521a5ba75a975b475a175b765b265807387a276a275a265a270a250a2a0825471
private theorem box30498_12_gram104_checked : box30498_12_gram104.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram104_run (by decide +kernel)

def box30498_12_gram102 : Tree 12 := .split 6 0x7120807370a287a582a575a2 2 10 (-73628265245699) box30498_12_gram103 box30498_12_gram104
private theorem box30498_12_gram102_checked : box30498_12_gram102.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram98_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram102_run box30498_12_gram102_left_eq box30498_12_gram102_right_eq box30498_12_gram103_checked box30498_12_gram104_checked

def box30498_12_gram98 : Tree 12 := .split 7 0x215050a2a08242a782a576a2a120 5 10 (93163326740848) box30498_12_gram99 box30498_12_gram102
private theorem box30498_12_gram98_checked : box30498_12_gram98.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram90_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram98_run box30498_12_gram98_left_eq box30498_12_gram98_right_eq box30498_12_gram99_checked box30498_12_gram102_checked

def box30498_12_gram90 : Tree 12 := .split 2 0x215050a2 2 10 (-76395330172831) box30498_12_gram91 box30498_12_gram98
theorem box30498_12_gram90_checked : box30498_12_gram90.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram90_run box30498_12_gram90_left_eq box30498_12_gram90_right_eq box30498_12_gram91_checked box30498_12_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
