module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram76_right.bind (run row30498Orientation.signs 9 0x42a6608264baba75b762b497a1b5b7a5b2a5))).map Grid.toRows)
private def box30498_10_gram98_run0 : Option (Grid 12) := box30498_10_gram98_run0Rows.map Grid.ofRows
private theorem box30498_10_gram98_run0_eq : (box30498_10_gram76_right.bind (run row30498Orientation.signs 9 0x42a6608264baba75b762b497a1b5b7a5b2a5)) = box30498_10_gram98_run0 := by decide +kernel

private theorem box30498_10_gram98_run : box30498_10_gram76_right.bind (run row30498Orientation.signs 9 0x42a6608264baba75b762b497a1b5b7a5b2a5) = box30498_10_gram98_run0 :=
  box30498_10_gram98_run0_eq

private def box30498_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram98_run0 0 0 2 10 (-81005383912853) false).map Grid.toRows)
private def box30498_10_gram98_left : Option (Grid 12) := box30498_10_gram98_leftRows.map Grid.ofRows
private theorem box30498_10_gram98_left_eq : splitChild? row30498Orientation.signs box30498_10_gram98_run0 0 0 2 10 (-81005383912853) false = box30498_10_gram98_left := by decide +kernel

private def box30498_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram98_run0 0 0 2 10 (-81005383912853) true).map Grid.toRows)
private def box30498_10_gram98_right : Option (Grid 12) := box30498_10_gram98_rightRows.map Grid.ofRows
private theorem box30498_10_gram98_right_eq : splitChild? row30498Orientation.signs box30498_10_gram98_run0 0 0 2 10 (-81005383912853) true = box30498_10_gram98_right := by decide +kernel

private def box30498_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram98_left.bind (run row30498Orientation.signs 15 0x60a46072a0524051504164ba40a6647576a265a254a250a2a082a072ba52))).map Grid.toRows)
private def box30498_10_gram99_run0 : Option (Grid 12) := box30498_10_gram99_run0Rows.map Grid.ofRows
private theorem box30498_10_gram99_run0_eq : (box30498_10_gram98_left.bind (run row30498Orientation.signs 15 0x60a46072a0524051504164ba40a6647576a265a254a250a2a082a072ba52)) = box30498_10_gram99_run0 := by decide +kernel

private theorem box30498_10_gram99_run : box30498_10_gram98_left.bind (run row30498Orientation.signs 15 0x60a46072a0524051504164ba40a6647576a265a254a250a2a082a072ba52) = box30498_10_gram99_run0 :=
  box30498_10_gram99_run0_eq

def box30498_10_gram99 : Tree 12 := .close 15 0x60a46072a0524051504164ba40a6647576a265a254a250a2a082a072ba52
private theorem box30498_10_gram99_checked : box30498_10_gram99.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram99_run (by decide +kernel)

private def box30498_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram98_right.bind (run row30498Orientation.signs 32 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a56480541040a6807387a284a2a0826082648042a640a682b584a560824051b8a054a7807387a2b0a270a2a08275ba64ba71ba50a882b5b8a5b8a250a2a072ba62))).map Grid.toRows)
private def box30498_10_gram100_run0 : Option (Grid 12) := box30498_10_gram100_run0Rows.map Grid.ofRows
private theorem box30498_10_gram100_run0_eq : (box30498_10_gram98_right.bind (run row30498Orientation.signs 32 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a56480541040a6807387a284a2a0826082648042a640a682b584a560824051b8a054a7807387a2b0a270a2a08275ba64ba71ba50a882b5b8a5b8a250a2a072ba62)) = box30498_10_gram100_run0 := by decide +kernel

private def box30498_10_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram100_run0.bind (run row30498Orientation.signs 32 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a5))).map Grid.toRows)
private def box30498_10_gram100_run32 : Option (Grid 12) := box30498_10_gram100_run32Rows.map Grid.ofRows
private theorem box30498_10_gram100_run32_eq : (box30498_10_gram100_run0.bind (run row30498Orientation.signs 32 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a5)) = box30498_10_gram100_run32 := by decide +kernel

private def box30498_10_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram100_run32.bind (run row30498Orientation.signs 13 0xb05240515041541040a654a270a2a082608240515041648042a6))).map Grid.toRows)
private def box30498_10_gram100_run64 : Option (Grid 12) := box30498_10_gram100_run64Rows.map Grid.ofRows
private theorem box30498_10_gram100_run64_eq : (box30498_10_gram100_run32.bind (run row30498Orientation.signs 13 0xb05240515041541040a654a270a2a082608240515041648042a6)) = box30498_10_gram100_run64 := by decide +kernel

private theorem box30498_10_gram100_run : box30498_10_gram98_right.bind (run row30498Orientation.signs 77 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a56480541040a6807387a284a2a0826082648042a640a682b584a560824051b8a054a7807387a2b0a270a2a08275ba64ba71ba50a882b5b8a5b8a250a2a072ba62) = box30498_10_gram100_run64 :=
  run_from_eq row30498Orientation.signs 32 45 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a56480541040a6807387a284a2a0826082648042a640a682b584a560824051b8a054a7807387a2b0a270a2a08275ba64ba71ba50a882b5b8a5b8a250a2a072ba62 box30498_10_gram100_run0_eq (run_from_eq row30498Orientation.signs 32 13 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a5 box30498_10_gram100_run32_eq (box30498_10_gram100_run64_eq))

private def box30498_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram100_run64 0 0 5 10 (122944163181288) false).map Grid.toRows)
private def box30498_10_gram100_left : Option (Grid 12) := box30498_10_gram100_leftRows.map Grid.ofRows
private theorem box30498_10_gram100_left_eq : splitChild? row30498Orientation.signs box30498_10_gram100_run64 0 0 5 10 (122944163181288) false = box30498_10_gram100_left := by decide +kernel

private def box30498_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram100_run64 0 0 5 10 (122944163181288) true).map Grid.toRows)
private def box30498_10_gram100_right : Option (Grid 12) := box30498_10_gram100_rightRows.map Grid.ofRows
private theorem box30498_10_gram100_right_eq : splitChild? row30498Orientation.signs box30498_10_gram100_run64 0 0 5 10 (122944163181288) true = box30498_10_gram100_right := by decide +kernel

private def box30498_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram100_left.bind (run row30498Orientation.signs 8 0x648084a5a0826082547171b082b5b8a5))).map Grid.toRows)
private def box30498_10_gram101_run0 : Option (Grid 12) := box30498_10_gram101_run0Rows.map Grid.ofRows
private theorem box30498_10_gram101_run0_eq : (box30498_10_gram100_left.bind (run row30498Orientation.signs 8 0x648084a5a0826082547171b082b5b8a5)) = box30498_10_gram101_run0 := by decide +kernel

private theorem box30498_10_gram101_run : box30498_10_gram100_left.bind (run row30498Orientation.signs 8 0x648084a5a0826082547171b082b5b8a5) = box30498_10_gram101_run0 :=
  box30498_10_gram101_run0_eq

private def box30498_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram101_run0 0 0 2 10 (-75345417407993) false).map Grid.toRows)
private def box30498_10_gram101_left : Option (Grid 12) := box30498_10_gram101_leftRows.map Grid.ofRows
private theorem box30498_10_gram101_left_eq : splitChild? row30498Orientation.signs box30498_10_gram101_run0 0 0 2 10 (-75345417407993) false = box30498_10_gram101_left := by decide +kernel

private def box30498_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram101_run0 0 0 2 10 (-75345417407993) true).map Grid.toRows)
private def box30498_10_gram101_right : Option (Grid 12) := box30498_10_gram101_rightRows.map Grid.ofRows
private theorem box30498_10_gram101_right_eq : splitChild? row30498Orientation.signs box30498_10_gram101_run0 0 0 2 10 (-75345417407993) true = box30498_10_gram101_right := by decide +kernel

private def box30498_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram101_left.bind (run row30498Orientation.signs 11 0xa0424051428042a682b5b8a584a554a250a2a072ba52))).map Grid.toRows)
private def box30498_10_gram102_run0 : Option (Grid 12) := box30498_10_gram102_run0Rows.map Grid.ofRows
private theorem box30498_10_gram102_run0_eq : (box30498_10_gram101_left.bind (run row30498Orientation.signs 11 0xa0424051428042a682b5b8a584a554a250a2a072ba52)) = box30498_10_gram102_run0 := by decide +kernel

private theorem box30498_10_gram102_run : box30498_10_gram101_left.bind (run row30498Orientation.signs 11 0xa0424051428042a682b5b8a584a554a250a2a072ba52) = box30498_10_gram102_run0 :=
  box30498_10_gram102_run0_eq

def box30498_10_gram102 : Tree 12 := .close 11 0xa0424051428042a682b5b8a584a554a250a2a072ba52
private theorem box30498_10_gram102_checked : box30498_10_gram102.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram101_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram102_run (by decide +kernel)

private def box30498_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram101_right.bind (run row30498Orientation.signs 32 0x5041402121502140542050a840a621a460a2a04240515041a1b042a050a840a654a260a2a042405164a042a0428042a640a682b5b8a5807387a254a250a2a072ba62))).map Grid.toRows)
private def box30498_10_gram103_run0 : Option (Grid 12) := box30498_10_gram103_run0Rows.map Grid.ofRows
private theorem box30498_10_gram103_run0_eq : (box30498_10_gram101_right.bind (run row30498Orientation.signs 32 0x5041402121502140542050a840a621a460a2a04240515041a1b042a050a840a654a260a2a042405164a042a0428042a640a682b5b8a5807387a254a250a2a072ba62)) = box30498_10_gram103_run0 := by decide +kernel

private def box30498_10_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram103_run0.bind (run row30498Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30498_10_gram103_run32 : Option (Grid 12) := box30498_10_gram103_run32Rows.map Grid.ofRows
private theorem box30498_10_gram103_run32_eq : (box30498_10_gram103_run0.bind (run row30498Orientation.signs 1 0x5041)) = box30498_10_gram103_run32 := by decide +kernel

private theorem box30498_10_gram103_run : box30498_10_gram101_right.bind (run row30498Orientation.signs 33 0x5041402121502140542050a840a621a460a2a04240515041a1b042a050a840a654a260a2a042405164a042a0428042a640a682b5b8a5807387a254a250a2a072ba62) = box30498_10_gram103_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x5041402121502140542050a840a621a460a2a04240515041a1b042a050a840a654a260a2a042405164a042a0428042a640a682b5b8a5807387a254a250a2a072ba62 box30498_10_gram103_run0_eq (box30498_10_gram103_run32_eq)

def box30498_10_gram103 : Tree 12 := .close 33 0x5041402121502140542050a840a621a460a2a04240515041a1b042a050a840a654a260a2a042405164a042a0428042a640a682b5b8a5807387a254a250a2a072ba62
private theorem box30498_10_gram103_checked : box30498_10_gram103.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram101_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram103_run (by decide +kernel)

def box30498_10_gram101 : Tree 12 := .split 8 0x648084a5a0826082547171b082b5b8a5 2 10 (-75345417407993) box30498_10_gram102 box30498_10_gram103
private theorem box30498_10_gram101_checked : box30498_10_gram101.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram100_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram101_run box30498_10_gram101_left_eq box30498_10_gram101_right_eq box30498_10_gram102_checked box30498_10_gram103_checked

private def box30498_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram100_right.bind (run row30498Orientation.signs 15 0xa042428140512180215082b5b8a584a581a5a15454a250a2ba52547171b0))).map Grid.toRows)
private def box30498_10_gram104_run0 : Option (Grid 12) := box30498_10_gram104_run0Rows.map Grid.ofRows
private theorem box30498_10_gram104_run0_eq : (box30498_10_gram100_right.bind (run row30498Orientation.signs 15 0xa042428140512180215082b5b8a584a581a5a15454a250a2ba52547171b0)) = box30498_10_gram104_run0 := by decide +kernel

private theorem box30498_10_gram104_run : box30498_10_gram100_right.bind (run row30498Orientation.signs 15 0xa042428140512180215082b5b8a584a581a5a15454a250a2ba52547171b0) = box30498_10_gram104_run0 :=
  box30498_10_gram104_run0_eq

def box30498_10_gram104 : Tree 12 := .close 15 0xa042428140512180215082b5b8a584a581a5a15454a250a2ba52547171b0
private theorem box30498_10_gram104_checked : box30498_10_gram104.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram104_run (by decide +kernel)

def box30498_10_gram100 : Tree 12 := .split 77 0xb05240515041541040a654a270a2a082608240515041648042a640a684a554a240516480541042a640a684a56480541040a684a5807387a284a254a26480541042a640a682b584a56480541040a684a5b8a06480541040a684a56480541040a6807387a284a2a0826082648042a640a682b584a560824051b8a054a7807387a2b0a270a2a08275ba64ba71ba50a882b5b8a5b8a250a2a072ba62 5 10 (122944163181288) box30498_10_gram101 box30498_10_gram104
private theorem box30498_10_gram100_checked : box30498_10_gram100.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram98_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram100_run box30498_10_gram100_left_eq box30498_10_gram100_right_eq box30498_10_gram101_checked box30498_10_gram104_checked

def box30498_10_gram98 : Tree 12 := .split 9 0x42a6608264baba75b762b497a1b5b7a5b2a5 2 10 (-81005383912853) box30498_10_gram99 box30498_10_gram100
theorem box30498_10_gram98_checked : box30498_10_gram98.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram98_run box30498_10_gram98_left_eq box30498_10_gram98_right_eq box30498_10_gram99_checked box30498_10_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
