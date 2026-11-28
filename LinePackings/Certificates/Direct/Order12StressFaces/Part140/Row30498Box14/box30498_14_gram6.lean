module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram5_left.bind (run row30498Orientation.signs 7 0x876286a076a280a250a2a082a072))).map Grid.toRows)
private def box30498_14_gram6_run0 : Option (Grid 12) := box30498_14_gram6_run0Rows.map Grid.ofRows
private theorem box30498_14_gram6_run0_eq : (box30498_14_gram5_left.bind (run row30498Orientation.signs 7 0x876286a076a280a250a2a082a072)) = box30498_14_gram6_run0 := by decide +kernel

private theorem box30498_14_gram6_run : box30498_14_gram5_left.bind (run row30498Orientation.signs 7 0x876286a076a280a250a2a082a072) = box30498_14_gram6_run0 :=
  box30498_14_gram6_run0_eq

private def box30498_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram6_run0 0 0 5 10 (45693012730526) false).map Grid.toRows)
private def box30498_14_gram6_left : Option (Grid 12) := box30498_14_gram6_leftRows.map Grid.ofRows
private theorem box30498_14_gram6_left_eq : splitChild? row30498Orientation.signs box30498_14_gram6_run0 0 0 5 10 (45693012730526) false = box30498_14_gram6_left := by decide +kernel

private def box30498_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram6_run0 0 0 5 10 (45693012730526) true).map Grid.toRows)
private def box30498_14_gram6_right : Option (Grid 12) := box30498_14_gram6_rightRows.map Grid.ofRows
private theorem box30498_14_gram6_right_eq : splitChild? row30498Orientation.signs box30498_14_gram6_run0 0 0 5 10 (45693012730526) true = box30498_14_gram6_right := by decide +kernel

private def box30498_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram6_left.bind (run row30498Orientation.signs 31 0x957474a5547174a5547174a55471a32032a7a38232a0712070a2a3826382a082608282a032a0b76275626152215050a8b7a587a5b2a565a2a38265a032a0))).map Grid.toRows)
private def box30498_14_gram7_run0 : Option (Grid 12) := box30498_14_gram7_run0Rows.map Grid.ofRows
private theorem box30498_14_gram7_run0_eq : (box30498_14_gram6_left.bind (run row30498Orientation.signs 31 0x957474a5547174a5547174a55471a32032a7a38232a0712070a2a3826382a082608282a032a0b76275626152215050a8b7a587a5b2a565a2a38265a032a0)) = box30498_14_gram7_run0 := by decide +kernel

private theorem box30498_14_gram7_run : box30498_14_gram6_left.bind (run row30498Orientation.signs 31 0x957474a5547174a5547174a55471a32032a7a38232a0712070a2a3826382a082608282a032a0b76275626152215050a8b7a587a5b2a565a2a38265a032a0) = box30498_14_gram7_run0 :=
  box30498_14_gram7_run0_eq

private def box30498_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram7_run0 0 0 2 10 (-104467474096287) false).map Grid.toRows)
private def box30498_14_gram7_left : Option (Grid 12) := box30498_14_gram7_leftRows.map Grid.ofRows
private theorem box30498_14_gram7_left_eq : splitChild? row30498Orientation.signs box30498_14_gram7_run0 0 0 2 10 (-104467474096287) false = box30498_14_gram7_left := by decide +kernel

private def box30498_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram7_run0 0 0 2 10 (-104467474096287) true).map Grid.toRows)
private def box30498_14_gram7_right : Option (Grid 12) := box30498_14_gram7_rightRows.map Grid.ofRows
private theorem box30498_14_gram7_right_eq : splitChild? row30498Orientation.signs box30498_14_gram7_run0 0 0 2 10 (-104467474096287) true = box30498_14_gram7_right := by decide +kernel

private def box30498_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram7_left.bind (run row30498Orientation.signs 7 0x703232a032a7a382a082a07232a0))).map Grid.toRows)
private def box30498_14_gram8_run0 : Option (Grid 12) := box30498_14_gram8_run0Rows.map Grid.ofRows
private theorem box30498_14_gram8_run0_eq : (box30498_14_gram7_left.bind (run row30498Orientation.signs 7 0x703232a032a7a382a082a07232a0)) = box30498_14_gram8_run0 := by decide +kernel

private theorem box30498_14_gram8_run : box30498_14_gram7_left.bind (run row30498Orientation.signs 7 0x703232a032a7a382a082a07232a0) = box30498_14_gram8_run0 :=
  box30498_14_gram8_run0_eq

def box30498_14_gram8 : Tree 12 := .close 7 0x703232a032a7a382a082a07232a0
private theorem box30498_14_gram8_checked : box30498_14_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram8_run (by decide +kernel)

private def box30498_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram7_right.bind (run row30498Orientation.signs 32 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b7658073816387a270a2a3826382a08260826072756261525471b76186a082a032a0316061502150a320712050a895b763a7b175b76576a265a280a270a250a2a072))).map Grid.toRows)
private def box30498_14_gram9_run0 : Option (Grid 12) := box30498_14_gram9_run0Rows.map Grid.ofRows
private theorem box30498_14_gram9_run0_eq : (box30498_14_gram7_right.bind (run row30498Orientation.signs 32 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b7658073816387a270a2a3826382a08260826072756261525471b76186a082a032a0316061502150a320712050a895b763a7b175b76576a265a280a270a250a2a072)) = box30498_14_gram9_run0 := by decide +kernel

private def box30498_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram9_run0.bind (run row30498Orientation.signs 32 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b765))).map Grid.toRows)
private def box30498_14_gram9_run32 : Option (Grid 12) := box30498_14_gram9_run32Rows.map Grid.ofRows
private theorem box30498_14_gram9_run32_eq : (box30498_14_gram9_run0.bind (run row30498Orientation.signs 32 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b765)) = box30498_14_gram9_run32 := by decide +kernel

private def box30498_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram9_run32.bind (run row30498Orientation.signs 21 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b5))).map Grid.toRows)
private def box30498_14_gram9_run64 : Option (Grid 12) := box30498_14_gram9_run64Rows.map Grid.ofRows
private theorem box30498_14_gram9_run64_eq : (box30498_14_gram9_run32.bind (run row30498Orientation.signs 21 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b5)) = box30498_14_gram9_run64 := by decide +kernel

private theorem box30498_14_gram9_run : box30498_14_gram7_right.bind (run row30498Orientation.signs 85 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b7658073816387a270a2a3826382a08260826072756261525471b76186a082a032a0316061502150a320712050a895b763a7b175b76576a265a280a270a250a2a072) = box30498_14_gram9_run64 :=
  run_from_eq row30498Orientation.signs 32 53 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b7658073816387a270a2a3826382a08260826072756261525471b76186a082a032a0316061502150a320712050a895b763a7b175b76576a265a280a270a250a2a072 box30498_14_gram9_run0_eq (run_from_eq row30498Orientation.signs 32 21 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b765 box30498_14_gram9_run32_eq (box30498_14_gram9_run64_eq))

def box30498_14_gram9 : Tree 12 := .close 85 0xb2a6b27676b5ba95b795a975b7949574a954975475625471b761a580712065b995b754b7b49797b596b574a571a5a185b175b79495748073816365a270a250a26382a0825471b76186a082a032a0a58031609630712095b763a787a574a571a5a185b475b1759075b7658073816387a270a2a3826382a08260826072756261525471b76186a082a032a0316061502150a320712050a895b763a7b175b76576a265a280a270a250a2a072
private theorem box30498_14_gram9_checked : box30498_14_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram9_run (by decide +kernel)

def box30498_14_gram7 : Tree 12 := .split 31 0x957474a5547174a5547174a55471a32032a7a38232a0712070a2a3826382a082608282a032a0b76275626152215050a8b7a587a5b2a565a2a38265a032a0 2 10 (-104467474096287) box30498_14_gram8 box30498_14_gram9
private theorem box30498_14_gram7_checked : box30498_14_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram7_run box30498_14_gram7_left_eq box30498_14_gram7_right_eq box30498_14_gram8_checked box30498_14_gram9_checked

private def box30498_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram6_right.bind (run row30498Orientation.signs 11 0xa38232a0a382a08282a032a0215050a8b7a5a38265a0))).map Grid.toRows)
private def box30498_14_gram10_run0 : Option (Grid 12) := box30498_14_gram10_run0Rows.map Grid.ofRows
private theorem box30498_14_gram10_run0_eq : (box30498_14_gram6_right.bind (run row30498Orientation.signs 11 0xa38232a0a382a08282a032a0215050a8b7a5a38265a0)) = box30498_14_gram10_run0 := by decide +kernel

private theorem box30498_14_gram10_run : box30498_14_gram6_right.bind (run row30498Orientation.signs 11 0xa38232a0a382a08282a032a0215050a8b7a5a38265a0) = box30498_14_gram10_run0 :=
  box30498_14_gram10_run0_eq

private def box30498_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram10_run0 0 0 2 10 (-104467474096287) false).map Grid.toRows)
private def box30498_14_gram10_left : Option (Grid 12) := box30498_14_gram10_leftRows.map Grid.ofRows
private theorem box30498_14_gram10_left_eq : splitChild? row30498Orientation.signs box30498_14_gram10_run0 0 0 2 10 (-104467474096287) false = box30498_14_gram10_left := by decide +kernel

private def box30498_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram10_run0 0 0 2 10 (-104467474096287) true).map Grid.toRows)
private def box30498_14_gram10_right : Option (Grid 12) := box30498_14_gram10_rightRows.map Grid.ofRows
private theorem box30498_14_gram10_right_eq : splitChild? row30498Orientation.signs box30498_14_gram10_run0 0 0 2 10 (-104467474096287) true = box30498_14_gram10_right := by decide +kernel

private def box30498_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram10_left.bind (run row30498Orientation.signs 7 0x703232a032a7a382a082a07232a0))).map Grid.toRows)
private def box30498_14_gram11_run0 : Option (Grid 12) := box30498_14_gram11_run0Rows.map Grid.ofRows
private theorem box30498_14_gram11_run0_eq : (box30498_14_gram10_left.bind (run row30498Orientation.signs 7 0x703232a032a7a382a082a07232a0)) = box30498_14_gram11_run0 := by decide +kernel

private theorem box30498_14_gram11_run : box30498_14_gram10_left.bind (run row30498Orientation.signs 7 0x703232a032a7a382a082a07232a0) = box30498_14_gram11_run0 :=
  box30498_14_gram11_run0_eq

def box30498_14_gram11 : Tree 12 := .close 7 0x703232a032a7a382a082a07232a0
private theorem box30498_14_gram11_checked : box30498_14_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram11_run (by decide +kernel)

private def box30498_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram10_right.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5807370a2a382a082547182a032a0712087a574a5b76587a270a2a382a0826072b7627562547182a032a02150712050a8b26576a275a265a280a270a250a2a072))).map Grid.toRows)
private def box30498_14_gram12_run0 : Option (Grid 12) := box30498_14_gram12_run0Rows.map Grid.ofRows
private theorem box30498_14_gram12_run0_eq : (box30498_14_gram10_right.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5807370a2a382a082547182a032a0712087a574a5b76587a270a2a382a0826072b7627562547182a032a02150712050a8b26576a275a265a280a270a250a2a072)) = box30498_14_gram12_run0 := by decide +kernel

private def box30498_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram12_run0.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5))).map Grid.toRows)
private def box30498_14_gram12_run32 : Option (Grid 12) := box30498_14_gram12_run32Rows.map Grid.ofRows
private theorem box30498_14_gram12_run32_eq : (box30498_14_gram12_run0.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5)) = box30498_14_gram12_run32 := by decide +kernel

private def box30498_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram12_run32.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a08260825471))).map Grid.toRows)
private def box30498_14_gram12_run64 : Option (Grid 12) := box30498_14_gram12_run64Rows.map Grid.ofRows
private theorem box30498_14_gram12_run64_eq : (box30498_14_gram12_run32.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a08260825471)) = box30498_14_gram12_run64 := by decide +kernel

private def box30498_14_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram12_run64.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a0))).map Grid.toRows)
private def box30498_14_gram12_run96 : Option (Grid 12) := box30498_14_gram12_run96Rows.map Grid.ofRows
private theorem box30498_14_gram12_run96_eq : (box30498_14_gram12_run64.bind (run row30498Orientation.signs 32 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a0)) = box30498_14_gram12_run96 := by decide +kernel

private def box30498_14_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram12_run96.bind (run row30498Orientation.signs 6 0x549774a5b475b794806370a2))).map Grid.toRows)
private def box30498_14_gram12_run128 : Option (Grid 12) := box30498_14_gram12_run128Rows.map Grid.ofRows
private theorem box30498_14_gram12_run128_eq : (box30498_14_gram12_run96.bind (run row30498Orientation.signs 6 0x549774a5b475b794806370a2)) = box30498_14_gram12_run128 := by decide +kernel

private theorem box30498_14_gram12_run : box30498_14_gram10_right.bind (run row30498Orientation.signs 134 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5807370a2a382a082547182a032a0712087a574a5b76587a270a2a382a0826072b7627562547182a032a02150712050a8b26576a275a265a280a270a250a2a072) = box30498_14_gram12_run128 :=
  run_from_eq row30498Orientation.signs 32 102 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5807370a2a382a082547182a032a0712087a574a5b76587a270a2a382a0826072b7627562547182a032a02150712050a8b26576a275a265a280a270a250a2a072 box30498_14_gram12_run0_eq (run_from_eq row30498Orientation.signs 32 70 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5 box30498_14_gram12_run32_eq (run_from_eq row30498Orientation.signs 32 38 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a08260825471 box30498_14_gram12_run64_eq (run_from_eq row30498Orientation.signs 32 6 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a0 box30498_14_gram12_run96_eq (box30498_14_gram12_run128_eq))))

private def box30498_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram12_run128 0 0 5 10 (54150337966434) false).map Grid.toRows)
private def box30498_14_gram12_left : Option (Grid 12) := box30498_14_gram12_leftRows.map Grid.ofRows
private theorem box30498_14_gram12_left_eq : splitChild? row30498Orientation.signs box30498_14_gram12_run128 0 0 5 10 (54150337966434) false = box30498_14_gram12_left := by decide +kernel

private def box30498_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram12_run128 0 0 5 10 (54150337966434) true).map Grid.toRows)
private def box30498_14_gram12_right : Option (Grid 12) := box30498_14_gram12_rightRows.map Grid.ofRows
private theorem box30498_14_gram12_right_eq : splitChild? row30498Orientation.signs box30498_14_gram12_run128 0 0 5 10 (54150337966434) true = box30498_14_gram12_right := by decide +kernel

private def box30498_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram12_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba7676b574a5ba95b795ba75a975b475b175b765b79495749174a95475625471712095b754b7b49774a521a5a185b475b765b794817365a270a2a082547182a031607120))).map Grid.toRows)
private def box30498_14_gram13_run0 : Option (Grid 12) := box30498_14_gram13_run0Rows.map Grid.ofRows
private theorem box30498_14_gram13_run0_eq : (box30498_14_gram12_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba7676b574a5ba95b795ba75a975b475b175b765b79495749174a95475625471712095b754b7b49774a521a5a185b475b765b794817365a270a2a082547182a031607120)) = box30498_14_gram13_run0 := by decide +kernel

private def box30498_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram13_run0.bind (run row30498Orientation.signs 7 0x754171b954b7b497b7a6ba7676b5))).map Grid.toRows)
private def box30498_14_gram13_run32 : Option (Grid 12) := box30498_14_gram13_run32Rows.map Grid.ofRows
private theorem box30498_14_gram13_run32_eq : (box30498_14_gram13_run0.bind (run row30498Orientation.signs 7 0x754171b954b7b497b7a6ba7676b5)) = box30498_14_gram13_run32 := by decide +kernel

private theorem box30498_14_gram13_run : box30498_14_gram12_left.bind (run row30498Orientation.signs 39 0x754171b954b7b497b7a6ba7676b574a5ba95b795ba75a975b475b175b765b79495749174a95475625471712095b754b7b49774a521a5a185b475b765b794817365a270a2a082547182a031607120) = box30498_14_gram13_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x754171b954b7b497b7a6ba7676b574a5ba95b795ba75a975b475b175b765b79495749174a95475625471712095b754b7b49774a521a5a185b475b765b794817365a270a2a082547182a031607120 box30498_14_gram13_run0_eq (box30498_14_gram13_run32_eq)

def box30498_14_gram13 : Tree 12 := .close 39 0x754171b954b7b497b7a6ba7676b574a5ba95b795ba75a975b475b175b765b79495749174a95475625471712095b754b7b49774a521a5a185b475b765b794817365a270a2a082547182a031607120
private theorem box30498_14_gram13_checked : box30498_14_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram13_run (by decide +kernel)

private def box30498_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram12_right.bind (run row30498Orientation.signs 32 0x927697b596b576b5b79595749672b76275625471b2a995b792a7b2a692a696b576b597a574a571a5b795ba75a975a1b4ba94b7949574a9545471ba41963095b754b7b49774a571a5a975b475b175a175a1b4b794a194b7627562547195b754b791b7b49774a5b2a590a5ba75a975b475b175b765b265b79465a2))).map Grid.toRows)
private def box30498_14_gram14_run0 : Option (Grid 12) := box30498_14_gram14_run0Rows.map Grid.ofRows
private theorem box30498_14_gram14_run0_eq : (box30498_14_gram12_right.bind (run row30498Orientation.signs 32 0x927697b596b576b5b79595749672b76275625471b2a995b792a7b2a692a696b576b597a574a571a5b795ba75a975a1b4ba94b7949574a9545471ba41963095b754b7b49774a571a5a975b475b175a175a1b4b794a194b7627562547195b754b791b7b49774a5b2a590a5ba75a975b475b175b765b265b79465a2)) = box30498_14_gram14_run0 := by decide +kernel

private def box30498_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram14_run0.bind (run row30498Orientation.signs 29 0x927697b596b576b5b79595749672b76275625471b2a995b792a7b2a692a696b576b597a574a571a5b795ba75a975a1b4ba94b7949574a9545471))).map Grid.toRows)
private def box30498_14_gram14_run32 : Option (Grid 12) := box30498_14_gram14_run32Rows.map Grid.ofRows
private theorem box30498_14_gram14_run32_eq : (box30498_14_gram14_run0.bind (run row30498Orientation.signs 29 0x927697b596b576b5b79595749672b76275625471b2a995b792a7b2a692a696b576b597a574a571a5b795ba75a975a1b4ba94b7949574a9545471)) = box30498_14_gram14_run32 := by decide +kernel

private theorem box30498_14_gram14_run : box30498_14_gram12_right.bind (run row30498Orientation.signs 61 0x927697b596b576b5b79595749672b76275625471b2a995b792a7b2a692a696b576b597a574a571a5b795ba75a975a1b4ba94b7949574a9545471ba41963095b754b7b49774a571a5a975b475b175a175a1b4b794a194b7627562547195b754b791b7b49774a5b2a590a5ba75a975b475b175b765b265b79465a2) = box30498_14_gram14_run32 :=
  run_from_eq row30498Orientation.signs 32 29 0x927697b596b576b5b79595749672b76275625471b2a995b792a7b2a692a696b576b597a574a571a5b795ba75a975a1b4ba94b7949574a9545471ba41963095b754b7b49774a571a5a975b475b175a175a1b4b794a194b7627562547195b754b791b7b49774a5b2a590a5ba75a975b475b175b765b265b79465a2 box30498_14_gram14_run0_eq (box30498_14_gram14_run32_eq)

def box30498_14_gram14 : Tree 12 := .close 61 0x927697b596b576b5b79595749672b76275625471b2a995b792a7b2a692a696b576b597a574a571a5b795ba75a975a1b4ba94b7949574a9545471ba41963095b754b7b49774a571a5a975b475b175a175a1b4b794a194b7627562547195b754b791b7b49774a5b2a590a5ba75a975b475b175b765b265b79465a2
private theorem box30498_14_gram14_checked : box30498_14_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram14_run (by decide +kernel)

def box30498_14_gram12 : Tree 12 := .split 134 0x549774a5b475b794806370a295b763a75497b475b794a32095b732a7b475b79474a5b475b794a0826082615254712150712050a874a5b475b794806370a2a3826382a0826082547182a032a02150712050a863a774a5b475b794806370a2a3826382a0826082547182a032a02150a320712050a863a732a774a5b475b794806370a2a3826382a0826082547182a032a02150a32050a863a732a774a5b475b7948063a38263826082547132a0a320712063a732a774a5b47570a2a382a082547182a032a0a320712032a774a5807370a2a382a082547182a032a0712087a574a5b76587a270a2a382a0826072b7627562547182a032a02150712050a8b26576a275a265a280a270a250a2a072 5 10 (54150337966434) box30498_14_gram13 box30498_14_gram14
private theorem box30498_14_gram12_checked : box30498_14_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram12_run box30498_14_gram12_left_eq box30498_14_gram12_right_eq box30498_14_gram13_checked box30498_14_gram14_checked

def box30498_14_gram10 : Tree 12 := .split 11 0xa38232a0a382a08282a032a0215050a8b7a5a38265a0 2 10 (-104467474096287) box30498_14_gram11 box30498_14_gram12
private theorem box30498_14_gram10_checked : box30498_14_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram10_run box30498_14_gram10_left_eq box30498_14_gram10_right_eq box30498_14_gram11_checked box30498_14_gram12_checked

def box30498_14_gram6 : Tree 12 := .split 7 0x876286a076a280a250a2a082a072 5 10 (45693012730526) box30498_14_gram7 box30498_14_gram10
theorem box30498_14_gram6_checked : box30498_14_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram6_run box30498_14_gram6_left_eq box30498_14_gram6_right_eq box30498_14_gram7_checked box30498_14_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
