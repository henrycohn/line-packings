module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

/-! # Gram checks for row 30498 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_6_gram5_run : box30498_6_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_6_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_6_gram4_left

private def box30498_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram4_left 0 0 2 10 (-89930292986378) false).map Grid.toRows)
private def box30498_6_gram5_left : Option (Grid 12) := box30498_6_gram5_leftRows.map Grid.ofRows
private theorem box30498_6_gram5_left_eq : splitChild? row30498Orientation.signs box30498_6_gram4_left 0 0 2 10 (-89930292986378) false = box30498_6_gram5_left := by decide +kernel

private def box30498_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram4_left 0 0 2 10 (-89930292986378) true).map Grid.toRows)
private def box30498_6_gram5_right : Option (Grid 12) := box30498_6_gram5_rightRows.map Grid.ofRows
private theorem box30498_6_gram5_right_eq : splitChild? row30498Orientation.signs box30498_6_gram4_left 0 0 2 10 (-89930292986378) true = box30498_6_gram5_right := by decide +kernel

private def box30498_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram5_left.bind (run row30498Orientation.signs 11 0x756265a2a38265a070a250a2a07270a676a2a082a072))).map Grid.toRows)
private def box30498_6_gram6_run0 : Option (Grid 12) := box30498_6_gram6_run0Rows.map Grid.ofRows
private theorem box30498_6_gram6_run0_eq : (box30498_6_gram5_left.bind (run row30498Orientation.signs 11 0x756265a2a38265a070a250a2a07270a676a2a082a072)) = box30498_6_gram6_run0 := by decide +kernel

private theorem box30498_6_gram6_run : box30498_6_gram5_left.bind (run row30498Orientation.signs 11 0x756265a2a38265a070a250a2a07270a676a2a082a072) = box30498_6_gram6_run0 :=
  box30498_6_gram6_run0_eq

private def box30498_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram6_run0 0 0 5 10 (40131107159234) false).map Grid.toRows)
private def box30498_6_gram6_left : Option (Grid 12) := box30498_6_gram6_leftRows.map Grid.ofRows
private theorem box30498_6_gram6_left_eq : splitChild? row30498Orientation.signs box30498_6_gram6_run0 0 0 5 10 (40131107159234) false = box30498_6_gram6_left := by decide +kernel

private def box30498_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram6_run0 0 0 5 10 (40131107159234) true).map Grid.toRows)
private def box30498_6_gram6_right : Option (Grid 12) := box30498_6_gram6_rightRows.map Grid.ofRows
private theorem box30498_6_gram6_right_eq : splitChild? row30498Orientation.signs box30498_6_gram6_run0 0 0 5 10 (40131107159234) true = box30498_6_gram6_right := by decide +kernel

private def box30498_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram6_left.bind (run row30498Orientation.signs 16 0x91745471421074a5547174a540a5547171203120b7626152215050a8b7a5b2a5))).map Grid.toRows)
private def box30498_6_gram7_run0 : Option (Grid 12) := box30498_6_gram7_run0Rows.map Grid.ofRows
private theorem box30498_6_gram7_run0_eq : (box30498_6_gram6_left.bind (run row30498Orientation.signs 16 0x91745471421074a5547174a540a5547171203120b7626152215050a8b7a5b2a5)) = box30498_6_gram7_run0 := by decide +kernel

private theorem box30498_6_gram7_run : box30498_6_gram6_left.bind (run row30498Orientation.signs 16 0x91745471421074a5547174a540a5547171203120b7626152215050a8b7a5b2a5) = box30498_6_gram7_run0 :=
  box30498_6_gram7_run0_eq

private def box30498_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram7_run0 0 0 2 10 (-101574657136445) false).map Grid.toRows)
private def box30498_6_gram7_left : Option (Grid 12) := box30498_6_gram7_leftRows.map Grid.ofRows
private theorem box30498_6_gram7_left_eq : splitChild? row30498Orientation.signs box30498_6_gram7_run0 0 0 2 10 (-101574657136445) false = box30498_6_gram7_left := by decide +kernel

private def box30498_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram7_run0 0 0 2 10 (-101574657136445) true).map Grid.toRows)
private def box30498_6_gram7_right : Option (Grid 12) := box30498_6_gram7_rightRows.map Grid.ofRows
private theorem box30498_6_gram7_right_eq : splitChild? row30498Orientation.signs box30498_6_gram7_run0 0 0 2 10 (-101574657136445) true = box30498_6_gram7_right := by decide +kernel

private def box30498_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram7_left.bind (run row30498Orientation.signs 32 0xb4734392b342b7914251b741923132a03160615021509230712054b950a895b791b763a732a7b49792a690a6a97696b574a543a542a5a9759675b475b765b265957476a275a265a270a250a2a3826382a082a07282a032a0))).map Grid.toRows)
private def box30498_6_gram8_run0 : Option (Grid 12) := box30498_6_gram8_run0Rows.map Grid.ofRows
private theorem box30498_6_gram8_run0_eq : (box30498_6_gram7_left.bind (run row30498Orientation.signs 32 0xb4734392b342b7914251b741923132a03160615021509230712054b950a895b791b763a732a7b49792a690a6a97696b574a543a542a5a9759675b475b765b265957476a275a265a270a250a2a3826382a082a07282a032a0)) = box30498_6_gram8_run0 := by decide +kernel

private def box30498_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram8_run0.bind (run row30498Orientation.signs 12 0xb4734392b342b7914251b741923132a03160615021509230))).map Grid.toRows)
private def box30498_6_gram8_run32 : Option (Grid 12) := box30498_6_gram8_run32Rows.map Grid.ofRows
private theorem box30498_6_gram8_run32_eq : (box30498_6_gram8_run0.bind (run row30498Orientation.signs 12 0xb4734392b342b7914251b741923132a03160615021509230)) = box30498_6_gram8_run32 := by decide +kernel

private theorem box30498_6_gram8_run : box30498_6_gram7_left.bind (run row30498Orientation.signs 44 0xb4734392b342b7914251b741923132a03160615021509230712054b950a895b791b763a732a7b49792a690a6a97696b574a543a542a5a9759675b475b765b265957476a275a265a270a250a2a3826382a082a07282a032a0) = box30498_6_gram8_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0xb4734392b342b7914251b741923132a03160615021509230712054b950a895b791b763a732a7b49792a690a6a97696b574a543a542a5a9759675b475b765b265957476a275a265a270a250a2a3826382a082a07282a032a0 box30498_6_gram8_run0_eq (box30498_6_gram8_run32_eq)

def box30498_6_gram8 : Tree 12 := .close 44 0xb4734392b342b7914251b741923132a03160615021509230712054b950a895b791b763a732a7b49792a690a6a97696b574a543a542a5a9759675b475b765b265957476a275a265a270a250a2a3826382a082a07282a032a0
private theorem box30498_6_gram8_checked : box30498_6_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram8_run (by decide +kernel)

private def box30498_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram7_right.bind (run row30498Orientation.signs 13 0xb975b7949574b754756295b7b49774a5b475b76576a275a265a2))).map Grid.toRows)
private def box30498_6_gram9_run0 : Option (Grid 12) := box30498_6_gram9_run0Rows.map Grid.ofRows
private theorem box30498_6_gram9_run0_eq : (box30498_6_gram7_right.bind (run row30498Orientation.signs 13 0xb975b7949574b754756295b7b49774a5b475b76576a275a265a2)) = box30498_6_gram9_run0 := by decide +kernel

private theorem box30498_6_gram9_run : box30498_6_gram7_right.bind (run row30498Orientation.signs 13 0xb975b7949574b754756295b7b49774a5b475b76576a275a265a2) = box30498_6_gram9_run0 :=
  box30498_6_gram9_run0_eq

def box30498_6_gram9 : Tree 12 := .close 13 0xb975b7949574b754756295b7b49774a5b475b76576a275a265a2
private theorem box30498_6_gram9_checked : box30498_6_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram9_run (by decide +kernel)

def box30498_6_gram7 : Tree 12 := .split 16 0x91745471421074a5547174a540a5547171203120b7626152215050a8b7a5b2a5 2 10 (-101574657136445) box30498_6_gram8 box30498_6_gram9
private theorem box30498_6_gram7_checked : box30498_6_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram7_run box30498_6_gram7_left_eq box30498_6_gram7_right_eq box30498_6_gram8_checked box30498_6_gram9_checked

private def box30498_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram6_right.bind (run row30498Orientation.signs 7 0xb7627562215050a8b7a5b2a565a2))).map Grid.toRows)
private def box30498_6_gram10_run0 : Option (Grid 12) := box30498_6_gram10_run0Rows.map Grid.ofRows
private theorem box30498_6_gram10_run0_eq : (box30498_6_gram6_right.bind (run row30498Orientation.signs 7 0xb7627562215050a8b7a5b2a565a2)) = box30498_6_gram10_run0 := by decide +kernel

private theorem box30498_6_gram10_run : box30498_6_gram6_right.bind (run row30498Orientation.signs 7 0xb7627562215050a8b7a5b2a565a2) = box30498_6_gram10_run0 :=
  box30498_6_gram10_run0_eq

private def box30498_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram10_run0 0 0 2 10 (-101574657136445) false).map Grid.toRows)
private def box30498_6_gram10_left : Option (Grid 12) := box30498_6_gram10_leftRows.map Grid.ofRows
private theorem box30498_6_gram10_left_eq : splitChild? row30498Orientation.signs box30498_6_gram10_run0 0 0 2 10 (-101574657136445) false = box30498_6_gram10_left := by decide +kernel

private def box30498_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram10_run0 0 0 2 10 (-101574657136445) true).map Grid.toRows)
private def box30498_6_gram10_right : Option (Grid 12) := box30498_6_gram10_rightRows.map Grid.ofRows
private theorem box30498_6_gram10_right_eq : splitChild? row30498Orientation.signs box30498_6_gram10_run0 0 0 2 10 (-101574657136445) true = box30498_6_gram10_right := by decide +kernel

private def box30498_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram10_left.bind (run row30498Orientation.signs 17 0x75417120549774a5756254712150712050a895b7b76576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_6_gram11_run0 : Option (Grid 12) := box30498_6_gram11_run0Rows.map Grid.ofRows
private theorem box30498_6_gram11_run0_eq : (box30498_6_gram10_left.bind (run row30498Orientation.signs 17 0x75417120549774a5756254712150712050a895b7b76576a265a270a250a2a082a072)) = box30498_6_gram11_run0 := by decide +kernel

private theorem box30498_6_gram11_run : box30498_6_gram10_left.bind (run row30498Orientation.signs 17 0x75417120549774a5756254712150712050a895b7b76576a265a270a250a2a082a072) = box30498_6_gram11_run0 :=
  box30498_6_gram11_run0_eq

def box30498_6_gram11 : Tree 12 := .close 17 0x75417120549774a5756254712150712050a895b7b76576a265a270a250a2a082a072
private theorem box30498_6_gram11_checked : box30498_6_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram11_run (by decide +kernel)

private def box30498_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram10_right.bind (run row30498Orientation.signs 25 0xa195a975917595a491a4a1947194a9545471712095b75497a9759175b7657562a1522150712095b7b76576a265a270a250a2))).map Grid.toRows)
private def box30498_6_gram12_run0 : Option (Grid 12) := box30498_6_gram12_run0Rows.map Grid.ofRows
private theorem box30498_6_gram12_run0_eq : (box30498_6_gram10_right.bind (run row30498Orientation.signs 25 0xa195a975917595a491a4a1947194a9545471712095b75497a9759175b7657562a1522150712095b7b76576a265a270a250a2)) = box30498_6_gram12_run0 := by decide +kernel

private theorem box30498_6_gram12_run : box30498_6_gram10_right.bind (run row30498Orientation.signs 25 0xa195a975917595a491a4a1947194a9545471712095b75497a9759175b7657562a1522150712095b7b76576a265a270a250a2) = box30498_6_gram12_run0 :=
  box30498_6_gram12_run0_eq

def box30498_6_gram12 : Tree 12 := .close 25 0xa195a975917595a491a4a1947194a9545471712095b75497a9759175b7657562a1522150712095b7b76576a265a270a250a2
private theorem box30498_6_gram12_checked : box30498_6_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram12_run (by decide +kernel)

def box30498_6_gram10 : Tree 12 := .split 7 0xb7627562215050a8b7a5b2a565a2 2 10 (-101574657136445) box30498_6_gram11 box30498_6_gram12
private theorem box30498_6_gram10_checked : box30498_6_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram10_run box30498_6_gram10_left_eq box30498_6_gram10_right_eq box30498_6_gram11_checked box30498_6_gram12_checked

def box30498_6_gram6 : Tree 12 := .split 11 0x756265a2a38265a070a250a2a07270a676a2a082a072 5 10 (40131107159234) box30498_6_gram7 box30498_6_gram10
private theorem box30498_6_gram6_checked : box30498_6_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram6_run box30498_6_gram6_left_eq box30498_6_gram6_right_eq box30498_6_gram7_checked box30498_6_gram10_checked

private def box30498_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram5_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062))).map Grid.toRows)
private def box30498_6_gram13_run0 : Option (Grid 12) := box30498_6_gram13_run0Rows.map Grid.ofRows
private theorem box30498_6_gram13_run0_eq : (box30498_6_gram5_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062)) = box30498_6_gram13_run0 := by decide +kernel

private theorem box30498_6_gram13_run : box30498_6_gram5_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062) = box30498_6_gram13_run0 :=
  box30498_6_gram13_run0_eq

private def box30498_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram13_run0 0 0 5 10 (40131107159234) false).map Grid.toRows)
private def box30498_6_gram13_left : Option (Grid 12) := box30498_6_gram13_leftRows.map Grid.ofRows
private theorem box30498_6_gram13_left_eq : splitChild? row30498Orientation.signs box30498_6_gram13_run0 0 0 5 10 (40131107159234) false = box30498_6_gram13_left := by decide +kernel

private def box30498_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram13_run0 0 0 5 10 (40131107159234) true).map Grid.toRows)
private def box30498_6_gram13_right : Option (Grid 12) := box30498_6_gram13_rightRows.map Grid.ofRows
private theorem box30498_6_gram13_right_eq : splitChild? row30498Orientation.signs box30498_6_gram13_run0 0 0 5 10 (40131107159234) true = box30498_6_gram13_right := by decide +kernel

private def box30498_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram13_left.bind (run row30498Orientation.signs 15 0x615274a521a5a1545471712070a2a082a07282a521a570a5a15465a254a1))).map Grid.toRows)
private def box30498_6_gram14_run0 : Option (Grid 12) := box30498_6_gram14_run0Rows.map Grid.ofRows
private theorem box30498_6_gram14_run0_eq : (box30498_6_gram13_left.bind (run row30498Orientation.signs 15 0x615274a521a5a1545471712070a2a082a07282a521a570a5a15465a254a1)) = box30498_6_gram14_run0 := by decide +kernel

private theorem box30498_6_gram14_run : box30498_6_gram13_left.bind (run row30498Orientation.signs 15 0x615274a521a5a1545471712070a2a082a07282a521a570a5a15465a254a1) = box30498_6_gram14_run0 :=
  box30498_6_gram14_run0_eq

private def box30498_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram14_run0 0 0 2 10 (-78285928836312) false).map Grid.toRows)
private def box30498_6_gram14_left : Option (Grid 12) := box30498_6_gram14_leftRows.map Grid.ofRows
private theorem box30498_6_gram14_left_eq : splitChild? row30498Orientation.signs box30498_6_gram14_run0 0 0 2 10 (-78285928836312) false = box30498_6_gram14_left := by decide +kernel

private def box30498_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram14_run0 0 0 2 10 (-78285928836312) true).map Grid.toRows)
private def box30498_6_gram14_right : Option (Grid 12) := box30498_6_gram14_rightRows.map Grid.ofRows
private theorem box30498_6_gram14_right_eq : splitChild? row30498Orientation.signs box30498_6_gram14_run0 0 0 2 10 (-78285928836312) true = box30498_6_gram14_right := by decide +kernel

private def box30498_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram14_left.bind (run row30498Orientation.signs 32 0x71b6719696b5b7959675b175b79495749174615254712150712095b774a521a5b475b765a15470a250a2a082b76275625471b761712074a582a521a5b265a15476a275a265a270a2a082a0725471))).map Grid.toRows)
private def box30498_6_gram15_run0 : Option (Grid 12) := box30498_6_gram15_run0Rows.map Grid.ofRows
private theorem box30498_6_gram15_run0_eq : (box30498_6_gram14_left.bind (run row30498Orientation.signs 32 0x71b6719696b5b7959675b175b79495749174615254712150712095b774a521a5b475b765a15470a250a2a082b76275625471b761712074a582a521a5b265a15476a275a265a270a2a082a0725471)) = box30498_6_gram15_run0 := by decide +kernel

private def box30498_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram15_run0.bind (run row30498Orientation.signs 7 0x71b6719696b5b7959675b175b794))).map Grid.toRows)
private def box30498_6_gram15_run32 : Option (Grid 12) := box30498_6_gram15_run32Rows.map Grid.ofRows
private theorem box30498_6_gram15_run32_eq : (box30498_6_gram15_run0.bind (run row30498Orientation.signs 7 0x71b6719696b5b7959675b175b794)) = box30498_6_gram15_run32 := by decide +kernel

private theorem box30498_6_gram15_run : box30498_6_gram14_left.bind (run row30498Orientation.signs 39 0x71b6719696b5b7959675b175b79495749174615254712150712095b774a521a5b475b765a15470a250a2a082b76275625471b761712074a582a521a5b265a15476a275a265a270a2a082a0725471) = box30498_6_gram15_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x71b6719696b5b7959675b175b79495749174615254712150712095b774a521a5b475b765a15470a250a2a082b76275625471b761712074a582a521a5b265a15476a275a265a270a2a082a0725471 box30498_6_gram15_run0_eq (box30498_6_gram15_run32_eq)

def box30498_6_gram15 : Tree 12 := .close 39 0x71b6719696b5b7959675b175b79495749174615254712150712095b774a521a5b475b765a15470a250a2a082b76275625471b761712074a582a521a5b265a15476a275a265a270a2a082a0725471
private theorem box30498_6_gram15_checked : box30498_6_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram15_run (by decide +kernel)

private def box30498_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram14_right.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba75b175b7949174b76174a5b475b17561525471b7612150712074a570a250a2a0827562615254717120b7a674a582a521a576a275a265a270a2))).map Grid.toRows)
private def box30498_6_gram16_run0 : Option (Grid 12) := box30498_6_gram16_run0Rows.map Grid.ofRows
private theorem box30498_6_gram16_run0_eq : (box30498_6_gram14_right.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba75b175b7949174b76174a5b475b17561525471b7612150712074a570a250a2a0827562615254717120b7a674a582a521a576a275a265a270a2)) = box30498_6_gram16_run0 := by decide +kernel

private def box30498_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram16_run0.bind (run row30498Orientation.signs 2 0x754171b9))).map Grid.toRows)
private def box30498_6_gram16_run32 : Option (Grid 12) := box30498_6_gram16_run32Rows.map Grid.ofRows
private theorem box30498_6_gram16_run32_eq : (box30498_6_gram16_run0.bind (run row30498Orientation.signs 2 0x754171b9)) = box30498_6_gram16_run32 := by decide +kernel

private theorem box30498_6_gram16_run : box30498_6_gram14_right.bind (run row30498Orientation.signs 34 0x754171b954b7b497b7a6ba75b175b7949174b76174a5b475b17561525471b7612150712074a570a250a2a0827562615254717120b7a674a582a521a576a275a265a270a2) = box30498_6_gram16_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0x754171b954b7b497b7a6ba75b175b7949174b76174a5b475b17561525471b7612150712074a570a250a2a0827562615254717120b7a674a582a521a576a275a265a270a2 box30498_6_gram16_run0_eq (box30498_6_gram16_run32_eq)

def box30498_6_gram16 : Tree 12 := .close 34 0x754171b954b7b497b7a6ba75b175b7949174b76174a5b475b17561525471b7612150712074a570a250a2a0827562615254717120b7a674a582a521a576a275a265a270a2
private theorem box30498_6_gram16_checked : box30498_6_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram16_run (by decide +kernel)

def box30498_6_gram14 : Tree 12 := .split 15 0x615274a521a5a1545471712070a2a082a07282a521a570a5a15465a254a1 2 10 (-78285928836312) box30498_6_gram15 box30498_6_gram16
private theorem box30498_6_gram14_checked : box30498_6_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram14_run box30498_6_gram14_left_eq box30498_6_gram14_right_eq box30498_6_gram15_checked box30498_6_gram16_checked

private def box30498_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram13_right.bind (run row30498Orientation.signs 17 0xa15474a55471712070a2615254a1215070a550a2a082a0727562a15282a570a565a2))).map Grid.toRows)
private def box30498_6_gram17_run0 : Option (Grid 12) := box30498_6_gram17_run0Rows.map Grid.ofRows
private theorem box30498_6_gram17_run0_eq : (box30498_6_gram13_right.bind (run row30498Orientation.signs 17 0xa15474a55471712070a2615254a1215070a550a2a082a0727562a15282a570a565a2)) = box30498_6_gram17_run0 := by decide +kernel

private theorem box30498_6_gram17_run : box30498_6_gram13_right.bind (run row30498Orientation.signs 17 0xa15474a55471712070a2615254a1215070a550a2a082a0727562a15282a570a565a2) = box30498_6_gram17_run0 :=
  box30498_6_gram17_run0_eq

private def box30498_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram17_run0 0 0 2 10 (-78285928836312) false).map Grid.toRows)
private def box30498_6_gram17_left : Option (Grid 12) := box30498_6_gram17_leftRows.map Grid.ofRows
private theorem box30498_6_gram17_left_eq : splitChild? row30498Orientation.signs box30498_6_gram17_run0 0 0 2 10 (-78285928836312) false = box30498_6_gram17_left := by decide +kernel

private def box30498_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram17_run0 0 0 2 10 (-78285928836312) true).map Grid.toRows)
private def box30498_6_gram17_right : Option (Grid 12) := box30498_6_gram17_rightRows.map Grid.ofRows
private theorem box30498_6_gram17_right_eq : splitChild? row30498Orientation.signs box30498_6_gram17_run0 0 0 2 10 (-78285928836312) true = box30498_6_gram17_right := by decide +kernel

private def box30498_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram17_left.bind (run row30498Orientation.signs 29 0x74b5b795b79495745471712095b7b49774a521a5b475b765a15470a2a082b76275625471712074a5b2a582a521a576a275a265a270a2a082a152))).map Grid.toRows)
private def box30498_6_gram18_run0 : Option (Grid 12) := box30498_6_gram18_run0Rows.map Grid.ofRows
private theorem box30498_6_gram18_run0_eq : (box30498_6_gram17_left.bind (run row30498Orientation.signs 29 0x74b5b795b79495745471712095b7b49774a521a5b475b765a15470a2a082b76275625471712074a5b2a582a521a576a275a265a270a2a082a152)) = box30498_6_gram18_run0 := by decide +kernel

private theorem box30498_6_gram18_run : box30498_6_gram17_left.bind (run row30498Orientation.signs 29 0x74b5b795b79495745471712095b7b49774a521a5b475b765a15470a2a082b76275625471712074a5b2a582a521a576a275a265a270a2a082a152) = box30498_6_gram18_run0 :=
  box30498_6_gram18_run0_eq

def box30498_6_gram18 : Tree 12 := .close 29 0x74b5b795b79495745471712095b7b49774a521a5b475b765a15470a2a082b76275625471712074a5b2a582a521a576a275a265a270a2a082a152
private theorem box30498_6_gram18_checked : box30498_6_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram18_run (by decide +kernel)

private def box30498_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram17_right.bind (run row30498Orientation.signs 32 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275b7949574a15454717120421095b774a521a540a5b475b765a15470a2a082b7627562ba525471b7616150712074a582a521a5b26576a265a270a250a2a0725471))).map Grid.toRows)
private def box30498_6_gram19_run0 : Option (Grid 12) := box30498_6_gram19_run0Rows.map Grid.ofRows
private theorem box30498_6_gram19_run0_eq : (box30498_6_gram17_right.bind (run row30498Orientation.signs 32 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275b7949574a15454717120421095b774a521a540a5b475b765a15470a2a082b7627562ba525471b7616150712074a582a521a5b26576a265a270a250a2a0725471)) = box30498_6_gram19_run0 := by decide +kernel

private def box30498_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram19_run0.bind (run row30498Orientation.signs 32 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275))).map Grid.toRows)
private def box30498_6_gram19_run32 : Option (Grid 12) := box30498_6_gram19_run32Rows.map Grid.ofRows
private theorem box30498_6_gram19_run32_eq : (box30498_6_gram19_run0.bind (run row30498Orientation.signs 32 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275)) = box30498_6_gram19_run32 := by decide +kernel

private def box30498_6_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram19_run32.bind (run row30498Orientation.signs 10 0x54b995b7b497b7a697a696b574a5b795ba75b475))).map Grid.toRows)
private def box30498_6_gram19_run64 : Option (Grid 12) := box30498_6_gram19_run64Rows.map Grid.ofRows
private theorem box30498_6_gram19_run64_eq : (box30498_6_gram19_run32.bind (run row30498Orientation.signs 10 0x54b995b7b497b7a697a696b574a5b795ba75b475)) = box30498_6_gram19_run64 := by decide +kernel

private theorem box30498_6_gram19_run : box30498_6_gram17_right.bind (run row30498Orientation.signs 74 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275b7949574a15454717120421095b774a521a540a5b475b765a15470a2a082b7627562ba525471b7616150712074a582a521a5b26576a265a270a250a2a0725471) = box30498_6_gram19_run64 :=
  run_from_eq row30498Orientation.signs 32 42 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275b7949574a15454717120421095b774a521a540a5b475b765a15470a2a082b7627562ba525471b7616150712074a582a521a5b26576a265a270a250a2a0725471 box30498_6_gram19_run0_eq (run_from_eq row30498Orientation.signs 32 10 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275 box30498_6_gram19_run32_eq (box30498_6_gram19_run64_eq))

def box30498_6_gram19 : Tree 12 := .close 74 0x54b995b7b497b7a697a696b574a5b795ba75b47596a4b794957464a254a2b7626452ba42a942425195b754b7b49792b574a542a5b795a975b475b275b794957492745471712095b7549774a542a521a5b4759275b7949574a15454717120421095b774a521a540a5b475b765a15470a2a082b7627562ba525471b7616150712074a582a521a5b26576a265a270a250a2a0725471
private theorem box30498_6_gram19_checked : box30498_6_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram19_run (by decide +kernel)

def box30498_6_gram17 : Tree 12 := .split 17 0xa15474a55471712070a2615254a1215070a550a2a082a0727562a15282a570a565a2 2 10 (-78285928836312) box30498_6_gram18 box30498_6_gram19
private theorem box30498_6_gram17_checked : box30498_6_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram17_run box30498_6_gram17_left_eq box30498_6_gram17_right_eq box30498_6_gram18_checked box30498_6_gram19_checked

def box30498_6_gram13 : Tree 12 := .split 6 0xa152215065a776a250a2a062 5 10 (40131107159234) box30498_6_gram14 box30498_6_gram17
private theorem box30498_6_gram13_checked : box30498_6_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram13_run box30498_6_gram13_left_eq box30498_6_gram13_right_eq box30498_6_gram14_checked box30498_6_gram17_checked

def box30498_6_gram5 : Tree 12 := .split 0 0x0 2 10 (-89930292986378) box30498_6_gram6 box30498_6_gram13
theorem box30498_6_gram5_checked : box30498_6_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram5_run box30498_6_gram5_left_eq box30498_6_gram5_right_eq box30498_6_gram6_checked box30498_6_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
