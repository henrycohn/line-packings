module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_11_gram5_run : box30498_11_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_11_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_11_gram4_left

private def box30498_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram4_left 0 0 2 10 (-92663385251509) false).map Grid.toRows)
private def box30498_11_gram5_left : Option (Grid 12) := box30498_11_gram5_leftRows.map Grid.ofRows
private theorem box30498_11_gram5_left_eq : splitChild? row30498Orientation.signs box30498_11_gram4_left 0 0 2 10 (-92663385251509) false = box30498_11_gram5_left := by decide +kernel

private def box30498_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram4_left 0 0 2 10 (-92663385251509) true).map Grid.toRows)
private def box30498_11_gram5_right : Option (Grid 12) := box30498_11_gram5_rightRows.map Grid.ofRows
private theorem box30498_11_gram5_right_eq : splitChild? row30498Orientation.signs box30498_11_gram4_left 0 0 2 10 (-92663385251509) true = box30498_11_gram5_right := by decide +kernel

private def box30498_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram5_left.bind (run row30498Orientation.signs 11 0xa382a07265a082a032a076a270a250a2a382a082a072))).map Grid.toRows)
private def box30498_11_gram6_run0 : Option (Grid 12) := box30498_11_gram6_run0Rows.map Grid.ofRows
private theorem box30498_11_gram6_run0_eq : (box30498_11_gram5_left.bind (run row30498Orientation.signs 11 0xa382a07265a082a032a076a270a250a2a382a082a072)) = box30498_11_gram6_run0 := by decide +kernel

private theorem box30498_11_gram6_run : box30498_11_gram5_left.bind (run row30498Orientation.signs 11 0xa382a07265a082a032a076a270a250a2a382a082a072) = box30498_11_gram6_run0 :=
  box30498_11_gram6_run0_eq

private def box30498_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram6_run0 0 0 5 10 (43655630713224) false).map Grid.toRows)
private def box30498_11_gram6_left : Option (Grid 12) := box30498_11_gram6_leftRows.map Grid.ofRows
private theorem box30498_11_gram6_left_eq : splitChild? row30498Orientation.signs box30498_11_gram6_run0 0 0 5 10 (43655630713224) false = box30498_11_gram6_left := by decide +kernel

private def box30498_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram6_run0 0 0 5 10 (43655630713224) true).map Grid.toRows)
private def box30498_11_gram6_right : Option (Grid 12) := box30498_11_gram6_rightRows.map Grid.ofRows
private theorem box30498_11_gram6_right_eq : splitChild? row30498Orientation.signs box30498_11_gram6_run0 0 0 5 10 (43655630713224) true = box30498_11_gram6_right := by decide +kernel

private def box30498_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram6_left.bind (run row30498Orientation.signs 21 0x74a5a975547174a5547174a5547174a554717120421040a5b76275626152215050a8b7a5b2a565a250a2))).map Grid.toRows)
private def box30498_11_gram7_run0 : Option (Grid 12) := box30498_11_gram7_run0Rows.map Grid.ofRows
private theorem box30498_11_gram7_run0_eq : (box30498_11_gram6_left.bind (run row30498Orientation.signs 21 0x74a5a975547174a5547174a5547174a554717120421040a5b76275626152215050a8b7a5b2a565a250a2)) = box30498_11_gram7_run0 := by decide +kernel

private theorem box30498_11_gram7_run : box30498_11_gram6_left.bind (run row30498Orientation.signs 21 0x74a5a975547174a5547174a5547174a554717120421040a5b76275626152215050a8b7a5b2a565a250a2) = box30498_11_gram7_run0 :=
  box30498_11_gram7_run0_eq

private def box30498_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram7_run0 0 0 2 10 (-103857954392577) false).map Grid.toRows)
private def box30498_11_gram7_left : Option (Grid 12) := box30498_11_gram7_leftRows.map Grid.ofRows
private theorem box30498_11_gram7_left_eq : splitChild? row30498Orientation.signs box30498_11_gram7_run0 0 0 2 10 (-103857954392577) false = box30498_11_gram7_left := by decide +kernel

private def box30498_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram7_run0 0 0 2 10 (-103857954392577) true).map Grid.toRows)
private def box30498_11_gram7_right : Option (Grid 12) := box30498_11_gram7_rightRows.map Grid.ofRows
private theorem box30498_11_gram7_right_eq : splitChild? row30498Orientation.signs box30498_11_gram7_run0 0 0 2 10 (-103857954392577) true = box30498_11_gram7_right := by decide +kernel

private def box30498_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram7_left.bind (run row30498Orientation.signs 16 0xb7a5ba95b795a9759574a954b75475625471712095b7b497b76576a265a270a2))).map Grid.toRows)
private def box30498_11_gram8_run0 : Option (Grid 12) := box30498_11_gram8_run0Rows.map Grid.ofRows
private theorem box30498_11_gram8_run0_eq : (box30498_11_gram7_left.bind (run row30498Orientation.signs 16 0xb7a5ba95b795a9759574a954b75475625471712095b7b497b76576a265a270a2)) = box30498_11_gram8_run0 := by decide +kernel

private theorem box30498_11_gram8_run : box30498_11_gram7_left.bind (run row30498Orientation.signs 16 0xb7a5ba95b795a9759574a954b75475625471712095b7b497b76576a265a270a2) = box30498_11_gram8_run0 :=
  box30498_11_gram8_run0_eq

def box30498_11_gram8 : Tree 12 := .close 16 0xb7a5ba95b795a9759574a954b75475625471712095b7b497b76576a265a270a2
private theorem box30498_11_gram8_checked : box30498_11_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram8_run (by decide +kernel)

private def box30498_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram7_right.bind (run row30498Orientation.signs 32 0xb975b7949574b75475629742547142519230712065b995b732a7b49754974297329792a690a6957697b596b574a592a542a5a9759675b475b7659574a95470a2a08275625471b76182a02150712050a895b7b76576a265a270a250a2a072))).map Grid.toRows)
private def box30498_11_gram9_run0 : Option (Grid 12) := box30498_11_gram9_run0Rows.map Grid.ofRows
private theorem box30498_11_gram9_run0_eq : (box30498_11_gram7_right.bind (run row30498Orientation.signs 32 0xb975b7949574b75475629742547142519230712065b995b732a7b49754974297329792a690a6957697b596b574a592a542a5a9759675b475b7659574a95470a2a08275625471b76182a02150712050a895b7b76576a265a270a250a2a072)) = box30498_11_gram9_run0 := by decide +kernel

private def box30498_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram9_run0.bind (run row30498Orientation.signs 15 0xb975b7949574b75475629742547142519230712065b995b732a7b4975497))).map Grid.toRows)
private def box30498_11_gram9_run32 : Option (Grid 12) := box30498_11_gram9_run32Rows.map Grid.ofRows
private theorem box30498_11_gram9_run32_eq : (box30498_11_gram9_run0.bind (run row30498Orientation.signs 15 0xb975b7949574b75475629742547142519230712065b995b732a7b4975497)) = box30498_11_gram9_run32 := by decide +kernel

private theorem box30498_11_gram9_run : box30498_11_gram7_right.bind (run row30498Orientation.signs 47 0xb975b7949574b75475629742547142519230712065b995b732a7b49754974297329792a690a6957697b596b574a592a542a5a9759675b475b7659574a95470a2a08275625471b76182a02150712050a895b7b76576a265a270a250a2a072) = box30498_11_gram9_run32 :=
  run_from_eq row30498Orientation.signs 32 15 0xb975b7949574b75475629742547142519230712065b995b732a7b49754974297329792a690a6957697b596b574a592a542a5a9759675b475b7659574a95470a2a08275625471b76182a02150712050a895b7b76576a265a270a250a2a072 box30498_11_gram9_run0_eq (box30498_11_gram9_run32_eq)

def box30498_11_gram9 : Tree 12 := .close 47 0xb975b7949574b75475629742547142519230712065b995b732a7b49754974297329792a690a6957697b596b574a592a542a5a9759675b475b7659574a95470a2a08275625471b76182a02150712050a895b7b76576a265a270a250a2a072
private theorem box30498_11_gram9_checked : box30498_11_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram9_run (by decide +kernel)

def box30498_11_gram7 : Tree 12 := .split 21 0x74a5a975547174a5547174a5547174a554717120421040a5b76275626152215050a8b7a5b2a565a250a2 2 10 (-103857954392577) box30498_11_gram8 box30498_11_gram9
private theorem box30498_11_gram7_checked : box30498_11_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram7_run box30498_11_gram7_left_eq box30498_11_gram7_right_eq box30498_11_gram8_checked box30498_11_gram9_checked

private def box30498_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram6_right.bind (run row30498Orientation.signs 18 0x74a5a154547174a5a1755471712070a2a082b7627562215050a8b7a5b2a582a565a250a2))).map Grid.toRows)
private def box30498_11_gram10_run0 : Option (Grid 12) := box30498_11_gram10_run0Rows.map Grid.ofRows
private theorem box30498_11_gram10_run0_eq : (box30498_11_gram6_right.bind (run row30498Orientation.signs 18 0x74a5a154547174a5a1755471712070a2a082b7627562215050a8b7a5b2a582a565a250a2)) = box30498_11_gram10_run0 := by decide +kernel

private theorem box30498_11_gram10_run : box30498_11_gram6_right.bind (run row30498Orientation.signs 18 0x74a5a154547174a5a1755471712070a2a082b7627562215050a8b7a5b2a582a565a250a2) = box30498_11_gram10_run0 :=
  box30498_11_gram10_run0_eq

private def box30498_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram10_run0 0 0 2 10 (-103857954392577) false).map Grid.toRows)
private def box30498_11_gram10_left : Option (Grid 12) := box30498_11_gram10_leftRows.map Grid.ofRows
private theorem box30498_11_gram10_left_eq : splitChild? row30498Orientation.signs box30498_11_gram10_run0 0 0 2 10 (-103857954392577) false = box30498_11_gram10_left := by decide +kernel

private def box30498_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram10_run0 0 0 2 10 (-103857954392577) true).map Grid.toRows)
private def box30498_11_gram10_right : Option (Grid 12) := box30498_11_gram10_rightRows.map Grid.ofRows
private theorem box30498_11_gram10_right_eq : splitChild? row30498Orientation.signs box30498_11_gram10_run0 0 0 2 10 (-103857954392577) true = box30498_11_gram10_right := by decide +kernel

private def box30498_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram10_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0))).map Grid.toRows)
private def box30498_11_gram11_run0 : Option (Grid 12) := box30498_11_gram11_run0Rows.map Grid.ofRows
private theorem box30498_11_gram11_run0_eq : (box30498_11_gram10_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0)) = box30498_11_gram11_run0 := by decide +kernel

private theorem box30498_11_gram11_run : box30498_11_gram10_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0) = box30498_11_gram11_run0 :=
  box30498_11_gram11_run0_eq

def box30498_11_gram11 : Tree 12 := .close 10 0x703232a032a7a38232a0a382a082a07282a032a0
private theorem box30498_11_gram11_checked : box30498_11_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram11_run (by decide +kernel)

private def box30498_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram10_right.bind (run row30498Orientation.signs 32 0x65b996b795b7b7a697a6ba7696b576b5ba95b795a9759675b7949574a9545471712095b7549774a5ba75a975b475b76570a2a0827562547182a02150712095b721a5b76576a265a270a250a2a072))).map Grid.toRows)
private def box30498_11_gram12_run0 : Option (Grid 12) := box30498_11_gram12_run0Rows.map Grid.ofRows
private theorem box30498_11_gram12_run0_eq : (box30498_11_gram10_right.bind (run row30498Orientation.signs 32 0x65b996b795b7b7a697a6ba7696b576b5ba95b795a9759675b7949574a9545471712095b7549774a5ba75a975b475b76570a2a0827562547182a02150712095b721a5b76576a265a270a250a2a072)) = box30498_11_gram12_run0 := by decide +kernel

private def box30498_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram12_run0.bind (run row30498Orientation.signs 7 0x65b996b795b7b7a697a6ba7696b5))).map Grid.toRows)
private def box30498_11_gram12_run32 : Option (Grid 12) := box30498_11_gram12_run32Rows.map Grid.ofRows
private theorem box30498_11_gram12_run32_eq : (box30498_11_gram12_run0.bind (run row30498Orientation.signs 7 0x65b996b795b7b7a697a6ba7696b5)) = box30498_11_gram12_run32 := by decide +kernel

private theorem box30498_11_gram12_run : box30498_11_gram10_right.bind (run row30498Orientation.signs 39 0x65b996b795b7b7a697a6ba7696b576b5ba95b795a9759675b7949574a9545471712095b7549774a5ba75a975b475b76570a2a0827562547182a02150712095b721a5b76576a265a270a250a2a072) = box30498_11_gram12_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x65b996b795b7b7a697a6ba7696b576b5ba95b795a9759675b7949574a9545471712095b7549774a5ba75a975b475b76570a2a0827562547182a02150712095b721a5b76576a265a270a250a2a072 box30498_11_gram12_run0_eq (box30498_11_gram12_run32_eq)

def box30498_11_gram12 : Tree 12 := .close 39 0x65b996b795b7b7a697a6ba7696b576b5ba95b795a9759675b7949574a9545471712095b7549774a5ba75a975b475b76570a2a0827562547182a02150712095b721a5b76576a265a270a250a2a072
private theorem box30498_11_gram12_checked : box30498_11_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram12_run (by decide +kernel)

def box30498_11_gram10 : Tree 12 := .split 18 0x74a5a154547174a5a1755471712070a2a082b7627562215050a8b7a5b2a582a565a250a2 2 10 (-103857954392577) box30498_11_gram11 box30498_11_gram12
private theorem box30498_11_gram10_checked : box30498_11_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram10_run box30498_11_gram10_left_eq box30498_11_gram10_right_eq box30498_11_gram11_checked box30498_11_gram12_checked

def box30498_11_gram6 : Tree 12 := .split 11 0xa382a07265a082a032a076a270a250a2a382a082a072 5 10 (43655630713224) box30498_11_gram7 box30498_11_gram10
private theorem box30498_11_gram6_checked : box30498_11_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram6_run box30498_11_gram6_left_eq box30498_11_gram6_right_eq box30498_11_gram7_checked box30498_11_gram10_checked

private def box30498_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram5_right.bind (run row30498Orientation.signs 5 0x70a2a07265a770a676a2))).map Grid.toRows)
private def box30498_11_gram13_run0 : Option (Grid 12) := box30498_11_gram13_run0Rows.map Grid.ofRows
private theorem box30498_11_gram13_run0_eq : (box30498_11_gram5_right.bind (run row30498Orientation.signs 5 0x70a2a07265a770a676a2)) = box30498_11_gram13_run0 := by decide +kernel

private theorem box30498_11_gram13_run : box30498_11_gram5_right.bind (run row30498Orientation.signs 5 0x70a2a07265a770a676a2) = box30498_11_gram13_run0 :=
  box30498_11_gram13_run0_eq

private def box30498_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram13_run0 0 0 5 10 (43655630713224) false).map Grid.toRows)
private def box30498_11_gram13_left : Option (Grid 12) := box30498_11_gram13_leftRows.map Grid.ofRows
private theorem box30498_11_gram13_left_eq : splitChild? row30498Orientation.signs box30498_11_gram13_run0 0 0 5 10 (43655630713224) false = box30498_11_gram13_left := by decide +kernel

private def box30498_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram13_run0 0 0 5 10 (43655630713224) true).map Grid.toRows)
private def box30498_11_gram13_right : Option (Grid 12) := box30498_11_gram13_rightRows.map Grid.ofRows
private theorem box30498_11_gram13_right_eq : splitChild? row30498Orientation.signs box30498_11_gram13_run0 0 0 5 10 (43655630713224) true = box30498_11_gram13_right := by decide +kernel

private def box30498_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram13_left.bind (run row30498Orientation.signs 8 0x74a55471712075626152215050a865a2))).map Grid.toRows)
private def box30498_11_gram14_run0 : Option (Grid 12) := box30498_11_gram14_run0Rows.map Grid.ofRows
private theorem box30498_11_gram14_run0_eq : (box30498_11_gram13_left.bind (run row30498Orientation.signs 8 0x74a55471712075626152215050a865a2)) = box30498_11_gram14_run0 := by decide +kernel

private theorem box30498_11_gram14_run : box30498_11_gram13_left.bind (run row30498Orientation.signs 8 0x74a55471712075626152215050a865a2) = box30498_11_gram14_run0 :=
  box30498_11_gram14_run0_eq

private def box30498_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram14_run0 0 0 2 10 (-81468816110441) false).map Grid.toRows)
private def box30498_11_gram14_left : Option (Grid 12) := box30498_11_gram14_leftRows.map Grid.ofRows
private theorem box30498_11_gram14_left_eq : splitChild? row30498Orientation.signs box30498_11_gram14_run0 0 0 2 10 (-81468816110441) false = box30498_11_gram14_left := by decide +kernel

private def box30498_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram14_run0 0 0 2 10 (-81468816110441) true).map Grid.toRows)
private def box30498_11_gram14_right : Option (Grid 12) := box30498_11_gram14_rightRows.map Grid.ofRows
private theorem box30498_11_gram14_right_eq : splitChild? row30498Orientation.signs box30498_11_gram14_run0 0 0 2 10 (-81468816110441) true = box30498_11_gram14_right := by decide +kernel

private def box30498_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram14_left.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175807387a25471b761712087a574a5b175b76570a2a082b7628762756261525471b76182a02150712050a874a582a5b26576a275a265a270a250a2a082a0725471))).map Grid.toRows)
private def box30498_11_gram15_run0 : Option (Grid 12) := box30498_11_gram15_run0Rows.map Grid.ofRows
private theorem box30498_11_gram15_run0_eq : (box30498_11_gram14_left.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175807387a25471b761712087a574a5b175b76570a2a082b7628762756261525471b76182a02150712050a874a582a5b26576a275a265a270a250a2a082a0725471)) = box30498_11_gram15_run0 := by decide +kernel

private def box30498_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram15_run0.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175))).map Grid.toRows)
private def box30498_11_gram15_run32 : Option (Grid 12) := box30498_11_gram15_run32Rows.map Grid.ofRows
private theorem box30498_11_gram15_run32_eq : (box30498_11_gram15_run0.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175)) = box30498_11_gram15_run32 := by decide +kernel

private def box30498_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram15_run32.bind (run row30498Orientation.signs 8 0xb97575b4b7949574b75454a2425195b7))).map Grid.toRows)
private def box30498_11_gram15_run64 : Option (Grid 12) := box30498_11_gram15_run64Rows.map Grid.ofRows
private theorem box30498_11_gram15_run64_eq : (box30498_11_gram15_run32.bind (run row30498Orientation.signs 8 0xb97575b4b7949574b75454a2425195b7)) = box30498_11_gram15_run64 := by decide +kernel

private theorem box30498_11_gram15_run : box30498_11_gram14_left.bind (run row30498Orientation.signs 72 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175807387a25471b761712087a574a5b175b76570a2a082b7628762756261525471b76182a02150712050a874a582a5b26576a275a265a270a250a2a082a0725471) = box30498_11_gram15_run64 :=
  run_from_eq row30498Orientation.signs 32 40 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175807387a25471b761712087a574a5b175b76570a2a082b7628762756261525471b76182a02150712050a874a582a5b26576a275a265a270a250a2a082a0725471 box30498_11_gram15_run0_eq (run_from_eq row30498Orientation.signs 32 8 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175 box30498_11_gram15_run32_eq (box30498_11_gram15_run64_eq))

def box30498_11_gram15 : Tree 12 := .close 72 0xb97575b4b7949574b75454a2425195b754b7b497b7a674a5ba75b475b794ba625471b76154b7b49774a5b475b275b175b7945471b761712074a5b475b175b79470a2a0825471b76182a074a5b475b175807387a25471b761712087a574a5b175b76570a2a082b7628762756261525471b76182a02150712050a874a582a5b26576a275a265a270a250a2a082a0725471
private theorem box30498_11_gram15_checked : box30498_11_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram15_run (by decide +kernel)

private def box30498_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram14_right.bind (run row30498Orientation.signs 32 0x547174a5b17532745471b761817361522150712074a542a521a5a185817387a270a250a2a0828762756254717120421031a8b7a687a582a581a540a576a265a270a2a072a152))).map Grid.toRows)
private def box30498_11_gram16_run0 : Option (Grid 12) := box30498_11_gram16_run0Rows.map Grid.ofRows
private theorem box30498_11_gram16_run0_eq : (box30498_11_gram14_right.bind (run row30498Orientation.signs 32 0x547174a5b17532745471b761817361522150712074a542a521a5a185817387a270a250a2a0828762756254717120421031a8b7a687a582a581a540a576a265a270a2a072a152)) = box30498_11_gram16_run0 := by decide +kernel

private def box30498_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram16_run0.bind (run row30498Orientation.signs 3 0x547174a5b175))).map Grid.toRows)
private def box30498_11_gram16_run32 : Option (Grid 12) := box30498_11_gram16_run32Rows.map Grid.ofRows
private theorem box30498_11_gram16_run32_eq : (box30498_11_gram16_run0.bind (run row30498Orientation.signs 3 0x547174a5b175)) = box30498_11_gram16_run32 := by decide +kernel

private theorem box30498_11_gram16_run : box30498_11_gram14_right.bind (run row30498Orientation.signs 35 0x547174a5b17532745471b761817361522150712074a542a521a5a185817387a270a250a2a0828762756254717120421031a8b7a687a582a581a540a576a265a270a2a072a152) = box30498_11_gram16_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x547174a5b17532745471b761817361522150712074a542a521a5a185817387a270a250a2a0828762756254717120421031a8b7a687a582a581a540a576a265a270a2a072a152 box30498_11_gram16_run0_eq (box30498_11_gram16_run32_eq)

private def box30498_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram16_run32 0 0 5 10 (34575800559161) false).map Grid.toRows)
private def box30498_11_gram16_left : Option (Grid 12) := box30498_11_gram16_leftRows.map Grid.ofRows
private theorem box30498_11_gram16_left_eq : splitChild? row30498Orientation.signs box30498_11_gram16_run32 0 0 5 10 (34575800559161) false = box30498_11_gram16_left := by decide +kernel

private def box30498_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram16_run32 0 0 5 10 (34575800559161) true).map Grid.toRows)
private def box30498_11_gram16_right : Option (Grid 12) := box30498_11_gram16_rightRows.map Grid.ofRows
private theorem box30498_11_gram16_right_eq : splitChild? row30498Orientation.signs box30498_11_gram16_run32 0 0 5 10 (34575800559161) true = box30498_11_gram16_right := by decide +kernel

private def box30498_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152))).map Grid.toRows)
private def box30498_11_gram17_run0 : Option (Grid 12) := box30498_11_gram17_run0Rows.map Grid.ofRows
private theorem box30498_11_gram17_run0_eq : (box30498_11_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152)) = box30498_11_gram17_run0 := by decide +kernel

private theorem box30498_11_gram17_run : box30498_11_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152) = box30498_11_gram17_run0 :=
  box30498_11_gram17_run0_eq

def box30498_11_gram17 : Tree 12 := .close 4 0x10a881a5a185a152
private theorem box30498_11_gram17_checked : box30498_11_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram17_run (by decide +kernel)

private def box30498_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram16_right.bind (run row30498Orientation.signs 32 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a574a521a5a185a975b475b175b765b7943274817386a270a2a382a0826082756261525471712095b787a574a582a542a581a521a5a185b475b76565a2a152b761))).map Grid.toRows)
private def box30498_11_gram18_run0 : Option (Grid 12) := box30498_11_gram18_run0Rows.map Grid.ofRows
private theorem box30498_11_gram18_run0_eq : (box30498_11_gram16_right.bind (run row30498Orientation.signs 32 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a574a521a5a185a975b475b175b765b7943274817386a270a2a382a0826082756261525471712095b787a574a582a542a581a521a5a185b475b76565a2a152b761)) = box30498_11_gram18_run0 := by decide +kernel

private def box30498_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram18_run0.bind (run row30498Orientation.signs 32 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a5))).map Grid.toRows)
private def box30498_11_gram18_run32 : Option (Grid 12) := box30498_11_gram18_run32Rows.map Grid.ofRows
private theorem box30498_11_gram18_run32_eq : (box30498_11_gram18_run0.bind (run row30498Orientation.signs 32 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a5)) = box30498_11_gram18_run32 := by decide +kernel

private def box30498_11_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram18_run32.bind (run row30498Orientation.signs 20 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b3619680))).map Grid.toRows)
private def box30498_11_gram18_run64 : Option (Grid 12) := box30498_11_gram18_run64Rows.map Grid.ofRows
private theorem box30498_11_gram18_run64_eq : (box30498_11_gram18_run32.bind (run row30498Orientation.signs 20 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b3619680)) = box30498_11_gram18_run64 := by decide +kernel

private theorem box30498_11_gram18_run : box30498_11_gram16_right.bind (run row30498Orientation.signs 84 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a574a521a5a185a975b475b175b765b7943274817386a270a2a382a0826082756261525471712095b787a574a582a542a581a521a5a185b475b76565a2a152b761) = box30498_11_gram18_run64 :=
  run_from_eq row30498Orientation.signs 32 52 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a574a521a5a185a975b475b175b765b7943274817386a270a2a382a0826082756261525471712095b787a574a582a542a581a521a5a185b475b76565a2a152b761 box30498_11_gram18_run0_eq (run_from_eq row30498Orientation.signs 32 20 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a5 box30498_11_gram18_run32_eq (box30498_11_gram18_run64_eq))

def box30498_11_gram18 : Tree 12 := .close 84 0x743143b971b931b9b7a6ba9696b574a5ba75b475b17591a49574a954714354a1b791b761b361968043b931a895b754b791b7b497908696b598a574a571a5a185a975b475b17591a4b794957481738073a382615254a16371b761b361712031a895b763a7a38787a574a521a5a185a975b475b175b765b7943274817386a270a2a382a0826082756261525471712095b787a574a582a542a581a521a5a185b475b76565a2a152b761
private theorem box30498_11_gram18_checked : box30498_11_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram18_run (by decide +kernel)

def box30498_11_gram16 : Tree 12 := .split 35 0x547174a5b17532745471b761817361522150712074a542a521a5a185817387a270a250a2a0828762756254717120421031a8b7a687a582a581a540a576a265a270a2a072a152 5 10 (34575800559161) box30498_11_gram17 box30498_11_gram18
private theorem box30498_11_gram16_checked : box30498_11_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram16_run box30498_11_gram16_left_eq box30498_11_gram16_right_eq box30498_11_gram17_checked box30498_11_gram18_checked

def box30498_11_gram14 : Tree 12 := .split 8 0x74a55471712075626152215050a865a2 2 10 (-81468816110441) box30498_11_gram15 box30498_11_gram16
private theorem box30498_11_gram14_checked : box30498_11_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram14_run box30498_11_gram14_left_eq box30498_11_gram14_right_eq box30498_11_gram15_checked box30498_11_gram16_checked

private def box30498_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram13_right.bind (run row30498Orientation.signs 7 0x42a7b7628762b2a582a5b26565a2))).map Grid.toRows)
private def box30498_11_gram19_run0 : Option (Grid 12) := box30498_11_gram19_run0Rows.map Grid.ofRows
private theorem box30498_11_gram19_run0_eq : (box30498_11_gram13_right.bind (run row30498Orientation.signs 7 0x42a7b7628762b2a582a5b26565a2)) = box30498_11_gram19_run0 := by decide +kernel

private theorem box30498_11_gram19_run : box30498_11_gram13_right.bind (run row30498Orientation.signs 7 0x42a7b7628762b2a582a5b26565a2) = box30498_11_gram19_run0 :=
  box30498_11_gram19_run0_eq

private def box30498_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram19_run0 0 0 2 10 (-81468816110441) false).map Grid.toRows)
private def box30498_11_gram19_left : Option (Grid 12) := box30498_11_gram19_leftRows.map Grid.ofRows
private theorem box30498_11_gram19_left_eq : splitChild? row30498Orientation.signs box30498_11_gram19_run0 0 0 2 10 (-81468816110441) false = box30498_11_gram19_left := by decide +kernel

private def box30498_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram19_run0 0 0 2 10 (-81468816110441) true).map Grid.toRows)
private def box30498_11_gram19_right : Option (Grid 12) := box30498_11_gram19_rightRows.map Grid.ofRows
private theorem box30498_11_gram19_right_eq : splitChild? row30498Orientation.signs box30498_11_gram19_run0 0 0 2 10 (-81468816110441) true = box30498_11_gram19_right := by decide +kernel

private def box30498_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram19_left.bind (run row30498Orientation.signs 32 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b774a5b475b794547174a5b475b7945471b475b79474a5b4755471b761712074a56152547121507120b76570a250a2a0827562215082a576a265a250a2a082a072))).map Grid.toRows)
private def box30498_11_gram20_run0 : Option (Grid 12) := box30498_11_gram20_run0Rows.map Grid.ofRows
private theorem box30498_11_gram20_run0_eq : (box30498_11_gram19_left.bind (run row30498Orientation.signs 32 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b774a5b475b794547174a5b475b7945471b475b79474a5b4755471b761712074a56152547121507120b76570a250a2a0827562215082a576a265a250a2a082a072)) = box30498_11_gram20_run0 := by decide +kernel

private def box30498_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram20_run0.bind (run row30498Orientation.signs 32 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b7))).map Grid.toRows)
private def box30498_11_gram20_run32 : Option (Grid 12) := box30498_11_gram20_run32Rows.map Grid.ofRows
private theorem box30498_11_gram20_run32_eq : (box30498_11_gram20_run0.bind (run row30498Orientation.signs 32 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b7)) = box30498_11_gram20_run32 := by decide +kernel

private def box30498_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram20_run32.bind (run row30498Orientation.signs 10 0x549774a521a5b4759175b794a1945471712095b7))).map Grid.toRows)
private def box30498_11_gram20_run64 : Option (Grid 12) := box30498_11_gram20_run64Rows.map Grid.ofRows
private theorem box30498_11_gram20_run64_eq : (box30498_11_gram20_run32.bind (run row30498Orientation.signs 10 0x549774a521a5b4759175b794a1945471712095b7)) = box30498_11_gram20_run64 := by decide +kernel

private theorem box30498_11_gram20_run : box30498_11_gram19_left.bind (run row30498Orientation.signs 74 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b774a5b475b794547174a5b475b7945471b475b79474a5b4755471b761712074a56152547121507120b76570a250a2a0827562215082a576a265a250a2a082a072) = box30498_11_gram20_run64 :=
  run_from_eq row30498Orientation.signs 32 42 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b774a5b475b794547174a5b475b7945471b475b79474a5b4755471b761712074a56152547121507120b76570a250a2a0827562215082a576a265a250a2a082a072 box30498_11_gram20_run0_eq (run_from_eq row30498Orientation.signs 32 10 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b7 box30498_11_gram20_run32_eq (box30498_11_gram20_run64_eq))

private def box30498_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram20_run64 0 0 5 10 (52735460867287) false).map Grid.toRows)
private def box30498_11_gram20_left : Option (Grid 12) := box30498_11_gram20_leftRows.map Grid.ofRows
private theorem box30498_11_gram20_left_eq : splitChild? row30498Orientation.signs box30498_11_gram20_run64 0 0 5 10 (52735460867287) false = box30498_11_gram20_left := by decide +kernel

private def box30498_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram20_run64 0 0 5 10 (52735460867287) true).map Grid.toRows)
private def box30498_11_gram20_right : Option (Grid 12) := box30498_11_gram20_rightRows.map Grid.ofRows
private theorem box30498_11_gram20_right_eq : splitChild? row30498Orientation.signs box30498_11_gram20_run64 0 0 5 10 (52735460867287) true = box30498_11_gram20_right := by decide +kernel

private def box30498_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram20_left.bind (run row30498Orientation.signs 32 0x54b7b497b7a6ba7676b574a5ba95b795a975b475b7949574a954b7627562ba4254714251712095b754b7b49774a5b2a542a521a5ba75b475b765b265b794a15465a254717120))).map Grid.toRows)
private def box30498_11_gram21_run0 : Option (Grid 12) := box30498_11_gram21_run0Rows.map Grid.ofRows
private theorem box30498_11_gram21_run0_eq : (box30498_11_gram20_left.bind (run row30498Orientation.signs 32 0x54b7b497b7a6ba7676b574a5ba95b795a975b475b7949574a954b7627562ba4254714251712095b754b7b49774a5b2a542a521a5ba75b475b765b265b794a15465a254717120)) = box30498_11_gram21_run0 := by decide +kernel

private def box30498_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram21_run0.bind (run row30498Orientation.signs 3 0x54b7b497b7a6))).map Grid.toRows)
private def box30498_11_gram21_run32 : Option (Grid 12) := box30498_11_gram21_run32Rows.map Grid.ofRows
private theorem box30498_11_gram21_run32_eq : (box30498_11_gram21_run0.bind (run row30498Orientation.signs 3 0x54b7b497b7a6)) = box30498_11_gram21_run32 := by decide +kernel

private theorem box30498_11_gram21_run : box30498_11_gram20_left.bind (run row30498Orientation.signs 35 0x54b7b497b7a6ba7676b574a5ba95b795a975b475b7949574a954b7627562ba4254714251712095b754b7b49774a5b2a542a521a5ba75b475b765b265b794a15465a254717120) = box30498_11_gram21_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x54b7b497b7a6ba7676b574a5ba95b795a975b475b7949574a954b7627562ba4254714251712095b754b7b49774a5b2a542a521a5ba75b475b765b265b794a15465a254717120 box30498_11_gram21_run0_eq (box30498_11_gram21_run32_eq)

def box30498_11_gram21 : Tree 12 := .close 35 0x54b7b497b7a6ba7676b574a5ba95b795a975b475b7949574a954b7627562ba4254714251712095b754b7b49774a5b2a542a521a5ba75b475b765b265b794a15465a254717120
private theorem box30498_11_gram21_checked : box30498_11_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram21_run (by decide +kernel)

private def box30498_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram20_right.bind (run row30498Orientation.signs 32 0x927696b576b597a5b79596a495749274a954645254714251b741712064a995b754b7b497429792a696b597a574a592a571a5b795a9759675b475b175b765a1b49574a954a15470a2a08275625471712095b754b7b49774a582a521a5ba75b175b765b794a19465a254717120))).map Grid.toRows)
private def box30498_11_gram22_run0 : Option (Grid 12) := box30498_11_gram22_run0Rows.map Grid.ofRows
private theorem box30498_11_gram22_run0_eq : (box30498_11_gram20_right.bind (run row30498Orientation.signs 32 0x927696b576b597a5b79596a495749274a954645254714251b741712064a995b754b7b497429792a696b597a574a592a571a5b795a9759675b475b175b765a1b49574a954a15470a2a08275625471712095b754b7b49774a582a521a5ba75b175b765b794a19465a254717120)) = box30498_11_gram22_run0 := by decide +kernel

private def box30498_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram22_run0.bind (run row30498Orientation.signs 22 0x927696b576b597a5b79596a495749274a954645254714251b741712064a995b754b7b497429792a696b597a5))).map Grid.toRows)
private def box30498_11_gram22_run32 : Option (Grid 12) := box30498_11_gram22_run32Rows.map Grid.ofRows
private theorem box30498_11_gram22_run32_eq : (box30498_11_gram22_run0.bind (run row30498Orientation.signs 22 0x927696b576b597a5b79596a495749274a954645254714251b741712064a995b754b7b497429792a696b597a5)) = box30498_11_gram22_run32 := by decide +kernel

private theorem box30498_11_gram22_run : box30498_11_gram20_right.bind (run row30498Orientation.signs 54 0x927696b576b597a5b79596a495749274a954645254714251b741712064a995b754b7b497429792a696b597a574a592a571a5b795a9759675b475b175b765a1b49574a954a15470a2a08275625471712095b754b7b49774a582a521a5ba75b175b765b794a19465a254717120) = box30498_11_gram22_run32 :=
  run_from_eq row30498Orientation.signs 32 22 0x927696b576b597a5b79596a495749274a954645254714251b741712064a995b754b7b497429792a696b597a574a592a571a5b795a9759675b475b175b765a1b49574a954a15470a2a08275625471712095b754b7b49774a582a521a5ba75b175b765b794a19465a254717120 box30498_11_gram22_run0_eq (box30498_11_gram22_run32_eq)

def box30498_11_gram22 : Tree 12 := .close 54 0x927696b576b597a5b79596a495749274a954645254714251b741712064a995b754b7b497429792a696b597a574a592a571a5b795a9759675b475b175b765a1b49574a954a15470a2a08275625471712095b754b7b49774a582a521a5ba75b175b765b794a19465a254717120
private theorem box30498_11_gram22_checked : box30498_11_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram22_run (by decide +kernel)

def box30498_11_gram20 : Tree 12 := .split 74 0x549774a521a5b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a19495b7549774a5a975b4759175b79495b75497b475b794547195b774a5b475b794547174a5b475b7945471b475b79474a5b4755471b761712074a56152547121507120b76570a250a2a0827562215082a576a265a250a2a082a072 5 10 (52735460867287) box30498_11_gram21 box30498_11_gram22
private theorem box30498_11_gram20_checked : box30498_11_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram20_run box30498_11_gram20_left_eq box30498_11_gram20_right_eq box30498_11_gram21_checked box30498_11_gram22_checked

private def box30498_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram19_right.bind (run row30498Orientation.signs 12 0x5471b761712075626152215087a276a265a270a250a2a072))).map Grid.toRows)
private def box30498_11_gram23_run0 : Option (Grid 12) := box30498_11_gram23_run0Rows.map Grid.ofRows
private theorem box30498_11_gram23_run0_eq : (box30498_11_gram19_right.bind (run row30498Orientation.signs 12 0x5471b761712075626152215087a276a265a270a250a2a072)) = box30498_11_gram23_run0 := by decide +kernel

private theorem box30498_11_gram23_run : box30498_11_gram19_right.bind (run row30498Orientation.signs 12 0x5471b761712075626152215087a276a265a270a250a2a072) = box30498_11_gram23_run0 :=
  box30498_11_gram23_run0_eq

private def box30498_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram23_run0 0 0 5 10 (52735460867287) false).map Grid.toRows)
private def box30498_11_gram23_left : Option (Grid 12) := box30498_11_gram23_leftRows.map Grid.ofRows
private theorem box30498_11_gram23_left_eq : splitChild? row30498Orientation.signs box30498_11_gram23_run0 0 0 5 10 (52735460867287) false = box30498_11_gram23_left := by decide +kernel

private def box30498_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram23_run0 0 0 5 10 (52735460867287) true).map Grid.toRows)
private def box30498_11_gram23_right : Option (Grid 12) := box30498_11_gram23_rightRows.map Grid.ofRows
private theorem box30498_11_gram23_right_eq : splitChild? row30498Orientation.signs box30498_11_gram23_run0 0 0 5 10 (52735460867287) true = box30498_11_gram23_right := by decide +kernel

private def box30498_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram23_left.bind (run row30498Orientation.signs 32 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b7948173615254713180712095b787a574a571a5a185a975b475b7658173807370a2a0827562ba525471b7613180712095b787a574a582a581a521a5b175b765b265a15465a2a152))).map Grid.toRows)
private def box30498_11_gram24_run0 : Option (Grid 12) := box30498_11_gram24_run0Rows.map Grid.ofRows
private theorem box30498_11_gram24_run0_eq : (box30498_11_gram23_left.bind (run row30498Orientation.signs 32 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b7948173615254713180712095b787a574a571a5a185a975b475b7658173807370a2a0827562ba525471b7613180712095b787a574a582a581a521a5b175b765b265a15465a2a152)) = box30498_11_gram24_run0 := by decide +kernel

private def box30498_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram24_run0.bind (run row30498Orientation.signs 32 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b794817361525471))).map Grid.toRows)
private def box30498_11_gram24_run32 : Option (Grid 12) := box30498_11_gram24_run32Rows.map Grid.ofRows
private theorem box30498_11_gram24_run32_eq : (box30498_11_gram24_run0.bind (run row30498Orientation.signs 32 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b794817361525471)) = box30498_11_gram24_run32 := by decide +kernel

private def box30498_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram24_run32.bind (run row30498Orientation.signs 12 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497))).map Grid.toRows)
private def box30498_11_gram24_run64 : Option (Grid 12) := box30498_11_gram24_run64Rows.map Grid.ofRows
private theorem box30498_11_gram24_run64_eq : (box30498_11_gram24_run32.bind (run row30498Orientation.signs 12 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497)) = box30498_11_gram24_run64 := by decide +kernel

private theorem box30498_11_gram24_run : box30498_11_gram23_left.bind (run row30498Orientation.signs 76 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b7948173615254713180712095b787a574a571a5a185a975b475b7658173807370a2a0827562ba525471b7613180712095b787a574a582a581a521a5b175b765b265a15465a2a152) = box30498_11_gram24_run64 :=
  run_from_eq row30498Orientation.signs 32 44 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b7948173615254713180712095b787a574a571a5a185a975b475b7658173807370a2a0827562ba525471b7613180712095b787a574a582a581a521a5b175b765b265a15465a2a152 box30498_11_gram24_run0_eq (run_from_eq row30498Orientation.signs 32 12 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b794817361525471 box30498_11_gram24_run32_eq (box30498_11_gram24_run64_eq))

def box30498_11_gram24 : Tree 12 := .close 76 0x61b5b175b1a461a4a1546452ba425471425171b954b7b497b7a674a542a5ba75b17591a4b762b791547154b7b49774a5a975b475b275917591a4b791547195b7549774a571a5a185a975b175917591a4b7948173615254713180712095b787a574a571a5a185a975b475b7658173807370a2a0827562ba525471b7613180712095b787a574a582a581a521a5b175b765b265a15465a2a152
private theorem box30498_11_gram24_checked : box30498_11_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram24_run (by decide +kernel)

private def box30498_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram23_right.bind (run row30498Orientation.signs 32 0xa975b475b7945471712095b7549774a521a5b475b794a1945471712095b7549774a521a5a185a975b475917581735471b7613160712095b763a774a521a5b765a15470a2a382a0826082756261525471b76187a574a582a5b175b76565a2))).map Grid.toRows)
private def box30498_11_gram25_run0 : Option (Grid 12) := box30498_11_gram25_run0Rows.map Grid.ofRows
private theorem box30498_11_gram25_run0_eq : (box30498_11_gram23_right.bind (run row30498Orientation.signs 32 0xa975b475b7945471712095b7549774a521a5b475b794a1945471712095b7549774a521a5a185a975b475917581735471b7613160712095b763a774a521a5b765a15470a2a382a0826082756261525471b76187a574a582a5b175b76565a2)) = box30498_11_gram25_run0 := by decide +kernel

private def box30498_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram25_run0.bind (run row30498Orientation.signs 15 0xa975b475b7945471712095b7549774a521a5b475b794a1945471712095b7))).map Grid.toRows)
private def box30498_11_gram25_run32 : Option (Grid 12) := box30498_11_gram25_run32Rows.map Grid.ofRows
private theorem box30498_11_gram25_run32_eq : (box30498_11_gram25_run0.bind (run row30498Orientation.signs 15 0xa975b475b7945471712095b7549774a521a5b475b794a1945471712095b7)) = box30498_11_gram25_run32 := by decide +kernel

private theorem box30498_11_gram25_run : box30498_11_gram23_right.bind (run row30498Orientation.signs 47 0xa975b475b7945471712095b7549774a521a5b475b794a1945471712095b7549774a521a5a185a975b475917581735471b7613160712095b763a774a521a5b765a15470a2a382a0826082756261525471b76187a574a582a5b175b76565a2) = box30498_11_gram25_run32 :=
  run_from_eq row30498Orientation.signs 32 15 0xa975b475b7945471712095b7549774a521a5b475b794a1945471712095b7549774a521a5a185a975b475917581735471b7613160712095b763a774a521a5b765a15470a2a382a0826082756261525471b76187a574a582a5b175b76565a2 box30498_11_gram25_run0_eq (box30498_11_gram25_run32_eq)

private def box30498_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram25_run32 0 0 2 10 (-75871531539907) false).map Grid.toRows)
private def box30498_11_gram25_left : Option (Grid 12) := box30498_11_gram25_leftRows.map Grid.ofRows
private theorem box30498_11_gram25_left_eq : splitChild? row30498Orientation.signs box30498_11_gram25_run32 0 0 2 10 (-75871531539907) false = box30498_11_gram25_left := by decide +kernel

private def box30498_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram25_run32 0 0 2 10 (-75871531539907) true).map Grid.toRows)
private def box30498_11_gram25_right : Option (Grid 12) := box30498_11_gram25_rightRows.map Grid.ofRows
private theorem box30498_11_gram25_right_eq : splitChild? row30498Orientation.signs box30498_11_gram25_run32 0 0 2 10 (-75871531539907) true = box30498_11_gram25_right := by decide +kernel

private def box30498_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram25_left.bind (run row30498Orientation.signs 12 0x754171b954b7b49774a5b175b76591a476a275a265a2a152))).map Grid.toRows)
private def box30498_11_gram26_run0 : Option (Grid 12) := box30498_11_gram26_run0Rows.map Grid.ofRows
private theorem box30498_11_gram26_run0_eq : (box30498_11_gram25_left.bind (run row30498Orientation.signs 12 0x754171b954b7b49774a5b175b76591a476a275a265a2a152)) = box30498_11_gram26_run0 := by decide +kernel

private theorem box30498_11_gram26_run : box30498_11_gram25_left.bind (run row30498Orientation.signs 12 0x754171b954b7b49774a5b175b76591a476a275a265a2a152) = box30498_11_gram26_run0 :=
  box30498_11_gram26_run0_eq

def box30498_11_gram26 : Tree 12 := .close 12 0x754171b954b7b49774a5b175b76591a476a275a265a2a152
private theorem box30498_11_gram26_checked : box30498_11_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram26_run (by decide +kernel)

private def box30498_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram25_right.bind (run row30498Orientation.signs 11 0x754171b954b7b49774a5b175b76591a4b79465a2a152))).map Grid.toRows)
private def box30498_11_gram27_run0 : Option (Grid 12) := box30498_11_gram27_run0Rows.map Grid.ofRows
private theorem box30498_11_gram27_run0_eq : (box30498_11_gram25_right.bind (run row30498Orientation.signs 11 0x754171b954b7b49774a5b175b76591a4b79465a2a152)) = box30498_11_gram27_run0 := by decide +kernel

private theorem box30498_11_gram27_run : box30498_11_gram25_right.bind (run row30498Orientation.signs 11 0x754171b954b7b49774a5b175b76591a4b79465a2a152) = box30498_11_gram27_run0 :=
  box30498_11_gram27_run0_eq

def box30498_11_gram27 : Tree 12 := .close 11 0x754171b954b7b49774a5b175b76591a4b79465a2a152
private theorem box30498_11_gram27_checked : box30498_11_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram27_run (by decide +kernel)

def box30498_11_gram25 : Tree 12 := .split 47 0xa975b475b7945471712095b7549774a521a5b475b794a1945471712095b7549774a521a5a185a975b475917581735471b7613160712095b763a774a521a5b765a15470a2a382a0826082756261525471b76187a574a582a5b175b76565a2 2 10 (-75871531539907) box30498_11_gram26 box30498_11_gram27
private theorem box30498_11_gram25_checked : box30498_11_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram25_run box30498_11_gram25_left_eq box30498_11_gram25_right_eq box30498_11_gram26_checked box30498_11_gram27_checked

def box30498_11_gram23 : Tree 12 := .split 12 0x5471b761712075626152215087a276a265a270a250a2a072 5 10 (52735460867287) box30498_11_gram24 box30498_11_gram25
private theorem box30498_11_gram23_checked : box30498_11_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram23_run box30498_11_gram23_left_eq box30498_11_gram23_right_eq box30498_11_gram24_checked box30498_11_gram25_checked

def box30498_11_gram19 : Tree 12 := .split 7 0x42a7b7628762b2a582a5b26565a2 2 10 (-81468816110441) box30498_11_gram20 box30498_11_gram23
private theorem box30498_11_gram19_checked : box30498_11_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram19_run box30498_11_gram19_left_eq box30498_11_gram19_right_eq box30498_11_gram20_checked box30498_11_gram23_checked

def box30498_11_gram13 : Tree 12 := .split 5 0x70a2a07265a770a676a2 5 10 (43655630713224) box30498_11_gram14 box30498_11_gram19
private theorem box30498_11_gram13_checked : box30498_11_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram13_run box30498_11_gram13_left_eq box30498_11_gram13_right_eq box30498_11_gram14_checked box30498_11_gram19_checked

def box30498_11_gram5 : Tree 12 := .split 0 0x0 2 10 (-92663385251509) box30498_11_gram6 box30498_11_gram13
theorem box30498_11_gram5_checked : box30498_11_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram5_run box30498_11_gram5_left_eq box30498_11_gram5_right_eq box30498_11_gram6_checked box30498_11_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
