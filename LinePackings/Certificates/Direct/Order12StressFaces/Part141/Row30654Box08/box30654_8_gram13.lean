module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.Bounds

/-! # Gram checks for row 30654 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram7_right.bind (run row30654Orientation.signs 2 0x64a7b276))).map Grid.toRows)
private def box30654_8_gram13_run0 : Option (Grid 12) := box30654_8_gram13_run0Rows.map Grid.ofRows
private theorem box30654_8_gram13_run0_eq : (box30654_8_gram7_right.bind (run row30654Orientation.signs 2 0x64a7b276)) = box30654_8_gram13_run0 := by decide +kernel

private theorem box30654_8_gram13_run : box30654_8_gram7_right.bind (run row30654Orientation.signs 2 0x64a7b276) = box30654_8_gram13_run0 :=
  box30654_8_gram13_run0_eq

private def box30654_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram13_run0 0 0 6 8 (-68451477373796) false).map Grid.toRows)
private def box30654_8_gram13_left : Option (Grid 12) := box30654_8_gram13_leftRows.map Grid.ofRows
private theorem box30654_8_gram13_left_eq : splitChild? row30654Orientation.signs box30654_8_gram13_run0 0 0 6 8 (-68451477373796) false = box30654_8_gram13_left := by decide +kernel

private def box30654_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram13_run0 0 0 6 8 (-68451477373796) true).map Grid.toRows)
private def box30654_8_gram13_right : Option (Grid 12) := box30654_8_gram13_rightRows.map Grid.ofRows
private theorem box30654_8_gram13_right_eq : splitChild? row30654Orientation.signs box30654_8_gram13_run0 0 0 6 8 (-68451477373796) true = box30654_8_gram13_right := by decide +kernel

private def box30654_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram13_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_8_gram14_run0 : Option (Grid 12) := box30654_8_gram14_run0Rows.map Grid.ofRows
private theorem box30654_8_gram14_run0_eq : (box30654_8_gram13_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_8_gram14_run0 := by decide +kernel

private theorem box30654_8_gram14_run : box30654_8_gram13_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_8_gram14_run0 :=
  box30654_8_gram14_run0_eq

private def box30654_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram14_run0 0 0 6 7 (91561698861648) false).map Grid.toRows)
private def box30654_8_gram14_left : Option (Grid 12) := box30654_8_gram14_leftRows.map Grid.ofRows
private theorem box30654_8_gram14_left_eq : splitChild? row30654Orientation.signs box30654_8_gram14_run0 0 0 6 7 (91561698861648) false = box30654_8_gram14_left := by decide +kernel

private def box30654_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram14_run0 0 0 6 7 (91561698861648) true).map Grid.toRows)
private def box30654_8_gram14_right : Option (Grid 12) := box30654_8_gram14_rightRows.map Grid.ofRows
private theorem box30654_8_gram14_right_eq : splitChild? row30654Orientation.signs box30654_8_gram14_run0 0 0 6 7 (91561698861648) true = box30654_8_gram14_right := by decide +kernel

private def box30654_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram14_left.bind (run row30654Orientation.signs 4 0xba72b462b2766472))).map Grid.toRows)
private def box30654_8_gram15_run0 : Option (Grid 12) := box30654_8_gram15_run0Rows.map Grid.ofRows
private theorem box30654_8_gram15_run0_eq : (box30654_8_gram14_left.bind (run row30654Orientation.signs 4 0xba72b462b2766472)) = box30654_8_gram15_run0 := by decide +kernel

private theorem box30654_8_gram15_run : box30654_8_gram14_left.bind (run row30654Orientation.signs 4 0xba72b462b2766472) = box30654_8_gram15_run0 :=
  box30654_8_gram15_run0_eq

private def box30654_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram15_run0 0 0 6 8 (-91561698861648) false).map Grid.toRows)
private def box30654_8_gram15_left : Option (Grid 12) := box30654_8_gram15_leftRows.map Grid.ofRows
private theorem box30654_8_gram15_left_eq : splitChild? row30654Orientation.signs box30654_8_gram15_run0 0 0 6 8 (-91561698861648) false = box30654_8_gram15_left := by decide +kernel

private def box30654_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram15_run0 0 0 6 8 (-91561698861648) true).map Grid.toRows)
private def box30654_8_gram15_right : Option (Grid 12) := box30654_8_gram15_rightRows.map Grid.ofRows
private theorem box30654_8_gram15_right_eq : splitChild? row30654Orientation.signs box30654_8_gram15_run0 0 0 6 8 (-91561698861648) true = box30654_8_gram15_right := by decide +kernel

private def box30654_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram15_left.bind (run row30654Orientation.signs 13 0x96b8986396b89863ba5353b863a853a8a36596b863b863a8a586))).map Grid.toRows)
private def box30654_8_gram16_run0 : Option (Grid 12) := box30654_8_gram16_run0Rows.map Grid.ofRows
private theorem box30654_8_gram16_run0_eq : (box30654_8_gram15_left.bind (run row30654Orientation.signs 13 0x96b8986396b89863ba5353b863a853a8a36596b863b863a8a586)) = box30654_8_gram16_run0 := by decide +kernel

private theorem box30654_8_gram16_run : box30654_8_gram15_left.bind (run row30654Orientation.signs 13 0x96b8986396b89863ba5353b863a853a8a36596b863b863a8a586) = box30654_8_gram16_run0 :=
  box30654_8_gram16_run0_eq

private def box30654_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram16_run0 0 0 6 7 (80006588117722) false).map Grid.toRows)
private def box30654_8_gram16_left : Option (Grid 12) := box30654_8_gram16_leftRows.map Grid.ofRows
private theorem box30654_8_gram16_left_eq : splitChild? row30654Orientation.signs box30654_8_gram16_run0 0 0 6 7 (80006588117722) false = box30654_8_gram16_left := by decide +kernel

private def box30654_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram16_run0 0 0 6 7 (80006588117722) true).map Grid.toRows)
private def box30654_8_gram16_right : Option (Grid 12) := box30654_8_gram16_rightRows.map Grid.ofRows
private theorem box30654_8_gram16_right_eq : splitChild? row30654Orientation.signs box30654_8_gram16_run0 0 0 6 7 (80006588117722) true = box30654_8_gram16_right := by decide +kernel

private def box30654_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram16_left.bind (run row30654Orientation.signs 2 0x64b7b276))).map Grid.toRows)
private def box30654_8_gram17_run0 : Option (Grid 12) := box30654_8_gram17_run0Rows.map Grid.ofRows
private theorem box30654_8_gram17_run0_eq : (box30654_8_gram16_left.bind (run row30654Orientation.signs 2 0x64b7b276)) = box30654_8_gram17_run0 := by decide +kernel

private theorem box30654_8_gram17_run : box30654_8_gram16_left.bind (run row30654Orientation.signs 2 0x64b7b276) = box30654_8_gram17_run0 :=
  box30654_8_gram17_run0_eq

private def box30654_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram17_run0 0 0 6 8 (-103116809605574) false).map Grid.toRows)
private def box30654_8_gram17_left : Option (Grid 12) := box30654_8_gram17_leftRows.map Grid.ofRows
private theorem box30654_8_gram17_left_eq : splitChild? row30654Orientation.signs box30654_8_gram17_run0 0 0 6 8 (-103116809605574) false = box30654_8_gram17_left := by decide +kernel

private def box30654_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram17_run0 0 0 6 8 (-103116809605574) true).map Grid.toRows)
private def box30654_8_gram17_right : Option (Grid 12) := box30654_8_gram17_rightRows.map Grid.ofRows
private theorem box30654_8_gram17_right_eq : splitChild? row30654Orientation.signs box30654_8_gram17_run0 0 0 6 8 (-103116809605574) true = box30654_8_gram17_right := by decide +kernel

private def box30654_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram17_left.bind (run row30654Orientation.signs 26 0x532121303120321032b65276317571a421a473b67586a175a1657154a4b9b3a963b863a853a8a2b675a654a6ba86a786a586b863))).map Grid.toRows)
private def box30654_8_gram18_run0 : Option (Grid 12) := box30654_8_gram18_run0Rows.map Grid.ofRows
private theorem box30654_8_gram18_run0_eq : (box30654_8_gram17_left.bind (run row30654Orientation.signs 26 0x532121303120321032b65276317571a421a473b67586a175a1657154a4b9b3a963b863a853a8a2b675a654a6ba86a786a586b863)) = box30654_8_gram18_run0 := by decide +kernel

private theorem box30654_8_gram18_run : box30654_8_gram17_left.bind (run row30654Orientation.signs 26 0x532121303120321032b65276317571a421a473b67586a175a1657154a4b9b3a963b863a853a8a2b675a654a6ba86a786a586b863) = box30654_8_gram18_run0 :=
  box30654_8_gram18_run0_eq

def box30654_8_gram18 : Tree 12 := .close 26 0x532121303120321032b65276317571a421a473b67586a175a1657154a4b9b3a963b863a853a8a2b675a654a6ba86a786a586b863
private theorem box30654_8_gram18_checked : box30654_8_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram18_run (by decide +kernel)

private def box30654_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram17_right.bind (run row30654Orientation.signs 25 0x406360424051437650b3b082b0728032703232b654a673868276a4b9b3a963b863a853a864a782b6b5a6ba86a786a586b876))).map Grid.toRows)
private def box30654_8_gram19_run0 : Option (Grid 12) := box30654_8_gram19_run0Rows.map Grid.ofRows
private theorem box30654_8_gram19_run0_eq : (box30654_8_gram17_right.bind (run row30654Orientation.signs 25 0x406360424051437650b3b082b0728032703232b654a673868276a4b9b3a963b863a853a864a782b6b5a6ba86a786a586b876)) = box30654_8_gram19_run0 := by decide +kernel

private theorem box30654_8_gram19_run : box30654_8_gram17_right.bind (run row30654Orientation.signs 25 0x406360424051437650b3b082b0728032703232b654a673868276a4b9b3a963b863a853a864a782b6b5a6ba86a786a586b876) = box30654_8_gram19_run0 :=
  box30654_8_gram19_run0_eq

def box30654_8_gram19 : Tree 12 := .close 25 0x406360424051437650b3b082b0728032703232b654a673868276a4b9b3a963b863a853a864a782b6b5a6ba86a786a586b876
private theorem box30654_8_gram19_checked : box30654_8_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram19_run (by decide +kernel)

def box30654_8_gram17 : Tree 12 := .split 2 0x64b7b276 6 8 (-103116809605574) box30654_8_gram18 box30654_8_gram19
private theorem box30654_8_gram17_checked : box30654_8_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram17_run box30654_8_gram17_left_eq box30654_8_gram17_right_eq box30654_8_gram18_checked box30654_8_gram19_checked

private def box30654_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram16_right.bind (run row30654Orientation.signs 14 0x7364312032b64376b47696baa4b9b3a964b742b764a77386ba76b276))).map Grid.toRows)
private def box30654_8_gram20_run0 : Option (Grid 12) := box30654_8_gram20_run0Rows.map Grid.ofRows
private theorem box30654_8_gram20_run0_eq : (box30654_8_gram16_right.bind (run row30654Orientation.signs 14 0x7364312032b64376b47696baa4b9b3a964b742b764a77386ba76b276)) = box30654_8_gram20_run0 := by decide +kernel

private theorem box30654_8_gram20_run : box30654_8_gram16_right.bind (run row30654Orientation.signs 14 0x7364312032b64376b47696baa4b9b3a964b742b764a77386ba76b276) = box30654_8_gram20_run0 :=
  box30654_8_gram20_run0_eq

private def box30654_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram20_run0 0 0 6 8 (-103116809605574) false).map Grid.toRows)
private def box30654_8_gram20_left : Option (Grid 12) := box30654_8_gram20_leftRows.map Grid.ofRows
private theorem box30654_8_gram20_left_eq : splitChild? row30654Orientation.signs box30654_8_gram20_run0 0 0 6 8 (-103116809605574) false = box30654_8_gram20_left := by decide +kernel

private def box30654_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram20_run0 0 0 6 8 (-103116809605574) true).map Grid.toRows)
private def box30654_8_gram20_right : Option (Grid 12) := box30654_8_gram20_rightRows.map Grid.ofRows
private theorem box30654_8_gram20_right_eq : splitChild? row30654Orientation.signs box30654_8_gram20_run0 0 0 6 8 (-103116809605574) true = box30654_8_gram20_right := by decide +kernel

private def box30654_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram20_left.bind (run row30654Orientation.signs 32 0x321032b631b5b1a421a4b19491a2213063b892b632b6ba8631b5a175b174a1747154b8637563b143a4b9b3a996b863b853b896a863a853a84387a2b698a6b5a654a6ba86a586758673868476b8639863))).map Grid.toRows)
private def box30654_8_gram21_run0 : Option (Grid 12) := box30654_8_gram21_run0Rows.map Grid.ofRows
private theorem box30654_8_gram21_run0_eq : (box30654_8_gram20_left.bind (run row30654Orientation.signs 32 0x321032b631b5b1a421a4b19491a2213063b892b632b6ba8631b5a175b174a1747154b8637563b143a4b9b3a996b863b853b896a863a853a84387a2b698a6b5a654a6ba86a586758673868476b8639863)) = box30654_8_gram21_run0 := by decide +kernel

private def box30654_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram21_run0.bind (run row30654Orientation.signs 8 0x321032b631b5b1a421a4b19491a22130))).map Grid.toRows)
private def box30654_8_gram21_run32 : Option (Grid 12) := box30654_8_gram21_run32Rows.map Grid.ofRows
private theorem box30654_8_gram21_run32_eq : (box30654_8_gram21_run0.bind (run row30654Orientation.signs 8 0x321032b631b5b1a421a4b19491a22130)) = box30654_8_gram21_run32 := by decide +kernel

private theorem box30654_8_gram21_run : box30654_8_gram20_left.bind (run row30654Orientation.signs 40 0x321032b631b5b1a421a4b19491a2213063b892b632b6ba8631b5a175b174a1747154b8637563b143a4b9b3a996b863b853b896a863a853a84387a2b698a6b5a654a6ba86a586758673868476b8639863) = box30654_8_gram21_run32 :=
  run_from_eq row30654Orientation.signs 32 8 0x321032b631b5b1a421a4b19491a2213063b892b632b6ba8631b5a175b174a1747154b8637563b143a4b9b3a996b863b853b896a863a853a84387a2b698a6b5a654a6ba86a586758673868476b8639863 box30654_8_gram21_run0_eq (box30654_8_gram21_run32_eq)

def box30654_8_gram21 : Tree 12 := .close 40 0x321032b631b5b1a421a4b19491a2213063b892b632b6ba8631b5a175b174a1747154b8637563b143a4b9b3a996b863b853b896a863a853a84387a2b698a6b5a654a6ba86a586758673868476b8639863
private theorem box30654_8_gram21_checked : box30654_8_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram21_run (by decide +kernel)

private def box30654_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram20_right.bind (run row30654Orientation.signs 25 0x53212130312032105276317571a421a432b675867386a175a165715463b853b863a853a8a2b675a654a6a786a5867586b876))).map Grid.toRows)
private def box30654_8_gram22_run0 : Option (Grid 12) := box30654_8_gram22_run0Rows.map Grid.ofRows
private theorem box30654_8_gram22_run0_eq : (box30654_8_gram20_right.bind (run row30654Orientation.signs 25 0x53212130312032105276317571a421a432b675867386a175a165715463b853b863a853a8a2b675a654a6a786a5867586b876)) = box30654_8_gram22_run0 := by decide +kernel

private theorem box30654_8_gram22_run : box30654_8_gram20_right.bind (run row30654Orientation.signs 25 0x53212130312032105276317571a421a432b675867386a175a165715463b853b863a853a8a2b675a654a6a786a5867586b876) = box30654_8_gram22_run0 :=
  box30654_8_gram22_run0_eq

def box30654_8_gram22 : Tree 12 := .close 25 0x53212130312032105276317571a421a432b675867386a175a165715463b853b863a853a8a2b675a654a6a786a5867586b876
private theorem box30654_8_gram22_checked : box30654_8_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram22_run (by decide +kernel)

def box30654_8_gram20 : Tree 12 := .split 14 0x7364312032b64376b47696baa4b9b3a964b742b764a77386ba76b276 6 8 (-103116809605574) box30654_8_gram21 box30654_8_gram22
private theorem box30654_8_gram20_checked : box30654_8_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram20_run box30654_8_gram20_left_eq box30654_8_gram20_right_eq box30654_8_gram21_checked box30654_8_gram22_checked

def box30654_8_gram16 : Tree 12 := .split 13 0x96b8986396b89863ba5353b863a853a8a36596b863b863a8a586 6 7 (80006588117722) box30654_8_gram17 box30654_8_gram20
private theorem box30654_8_gram16_checked : box30654_8_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram16_run box30654_8_gram16_left_eq box30654_8_gram16_right_eq box30654_8_gram17_checked box30654_8_gram20_checked

private def box30654_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram15_right.bind (run row30654Orientation.signs 3 0xa786a5866385))).map Grid.toRows)
private def box30654_8_gram23_run0 : Option (Grid 12) := box30654_8_gram23_run0Rows.map Grid.ofRows
private theorem box30654_8_gram23_run0_eq : (box30654_8_gram15_right.bind (run row30654Orientation.signs 3 0xa786a5866385)) = box30654_8_gram23_run0 := by decide +kernel

private theorem box30654_8_gram23_run : box30654_8_gram15_right.bind (run row30654Orientation.signs 3 0xa786a5866385) = box30654_8_gram23_run0 :=
  box30654_8_gram23_run0_eq

private def box30654_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram23_run0 0 0 6 7 (80006588117722) false).map Grid.toRows)
private def box30654_8_gram23_left : Option (Grid 12) := box30654_8_gram23_leftRows.map Grid.ofRows
private theorem box30654_8_gram23_left_eq : splitChild? row30654Orientation.signs box30654_8_gram23_run0 0 0 6 7 (80006588117722) false = box30654_8_gram23_left := by decide +kernel

private def box30654_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram23_run0 0 0 6 7 (80006588117722) true).map Grid.toRows)
private def box30654_8_gram23_right : Option (Grid 12) := box30654_8_gram23_rightRows.map Grid.ofRows
private theorem box30654_8_gram23_right_eq : splitChild? row30654Orientation.signs box30654_8_gram23_run0 0 0 6 7 (80006588117722) true = box30654_8_gram23_right := by decide +kernel

private def box30654_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram23_left.bind (run row30654Orientation.signs 8 0xa4b9b3a9a3b6ba76ba7282b675a6a786))).map Grid.toRows)
private def box30654_8_gram24_run0 : Option (Grid 12) := box30654_8_gram24_run0Rows.map Grid.ofRows
private theorem box30654_8_gram24_run0_eq : (box30654_8_gram23_left.bind (run row30654Orientation.signs 8 0xa4b9b3a9a3b6ba76ba7282b675a6a786)) = box30654_8_gram24_run0 := by decide +kernel

private theorem box30654_8_gram24_run : box30654_8_gram23_left.bind (run row30654Orientation.signs 8 0xa4b9b3a9a3b6ba76ba7282b675a6a786) = box30654_8_gram24_run0 :=
  box30654_8_gram24_run0_eq

private def box30654_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram24_run0 0 0 6 8 (-80006588117722) false).map Grid.toRows)
private def box30654_8_gram24_left : Option (Grid 12) := box30654_8_gram24_leftRows.map Grid.ofRows
private theorem box30654_8_gram24_left_eq : splitChild? row30654Orientation.signs box30654_8_gram24_run0 0 0 6 8 (-80006588117722) false = box30654_8_gram24_left := by decide +kernel

private def box30654_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram24_run0 0 0 6 8 (-80006588117722) true).map Grid.toRows)
private def box30654_8_gram24_right : Option (Grid 12) := box30654_8_gram24_rightRows.map Grid.ofRows
private theorem box30654_8_gram24_right_eq : splitChild? row30654Orientation.signs box30654_8_gram24_run0 0 0 6 8 (-80006588117722) true = box30654_8_gram24_right := by decide +kernel

private def box30654_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram24_left.bind (run row30654Orientation.signs 10 0x7082805363b853b863a853a8a786a586b8768276))).map Grid.toRows)
private def box30654_8_gram25_run0 : Option (Grid 12) := box30654_8_gram25_run0Rows.map Grid.ofRows
private theorem box30654_8_gram25_run0_eq : (box30654_8_gram24_left.bind (run row30654Orientation.signs 10 0x7082805363b853b863a853a8a786a586b8768276)) = box30654_8_gram25_run0 := by decide +kernel

private theorem box30654_8_gram25_run : box30654_8_gram24_left.bind (run row30654Orientation.signs 10 0x7082805363b853b863a853a8a786a586b8768276) = box30654_8_gram25_run0 :=
  box30654_8_gram25_run0_eq

private def box30654_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram25_run0 0 0 6 7 (74229032745759) false).map Grid.toRows)
private def box30654_8_gram25_left : Option (Grid 12) := box30654_8_gram25_leftRows.map Grid.ofRows
private theorem box30654_8_gram25_left_eq : splitChild? row30654Orientation.signs box30654_8_gram25_run0 0 0 6 7 (74229032745759) false = box30654_8_gram25_left := by decide +kernel

private def box30654_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram25_run0 0 0 6 7 (74229032745759) true).map Grid.toRows)
private def box30654_8_gram25_right : Option (Grid 12) := box30654_8_gram25_rightRows.map Grid.ofRows
private theorem box30654_8_gram25_right_eq : splitChild? row30654Orientation.signs box30654_8_gram25_run0 0 0 6 7 (74229032745759) true = box30654_8_gram25_right := by decide +kernel

private def box30654_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram25_left.bind (run row30654Orientation.signs 21 0x40634082604240518476437680b350b3b082b062b3a964a754a7b5a6a78675867386ba76b27682766072))).map Grid.toRows)
private def box30654_8_gram26_run0 : Option (Grid 12) := box30654_8_gram26_run0Rows.map Grid.ofRows
private theorem box30654_8_gram26_run0_eq : (box30654_8_gram25_left.bind (run row30654Orientation.signs 21 0x40634082604240518476437680b350b3b082b062b3a964a754a7b5a6a78675867386ba76b27682766072)) = box30654_8_gram26_run0 := by decide +kernel

private theorem box30654_8_gram26_run : box30654_8_gram25_left.bind (run row30654Orientation.signs 21 0x40634082604240518476437680b350b3b082b062b3a964a754a7b5a6a78675867386ba76b27682766072) = box30654_8_gram26_run0 :=
  box30654_8_gram26_run0_eq

def box30654_8_gram26 : Tree 12 := .close 21 0x40634082604240518476437680b350b3b082b062b3a964a754a7b5a6a78675867386ba76b27682766072
private theorem box30654_8_gram26_checked : box30654_8_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram26_run (by decide +kernel)

private def box30654_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram25_right.bind (run row30654Orientation.signs 28 0xa043a0824082a0428042405142a7a2b654a6ba768476437680b350b3a083b082b072a4b9b3a942b764a7a3b6b5a6a7867386ba76b2768276))).map Grid.toRows)
private def box30654_8_gram27_run0 : Option (Grid 12) := box30654_8_gram27_run0Rows.map Grid.ofRows
private theorem box30654_8_gram27_run0_eq : (box30654_8_gram25_right.bind (run row30654Orientation.signs 28 0xa043a0824082a0428042405142a7a2b654a6ba768476437680b350b3a083b082b072a4b9b3a942b764a7a3b6b5a6a7867386ba76b2768276)) = box30654_8_gram27_run0 := by decide +kernel

private theorem box30654_8_gram27_run : box30654_8_gram25_right.bind (run row30654Orientation.signs 28 0xa043a0824082a0428042405142a7a2b654a6ba768476437680b350b3a083b082b072a4b9b3a942b764a7a3b6b5a6a7867386ba76b2768276) = box30654_8_gram27_run0 :=
  box30654_8_gram27_run0_eq

def box30654_8_gram27 : Tree 12 := .close 28 0xa043a0824082a0428042405142a7a2b654a6ba768476437680b350b3a083b082b072a4b9b3a942b764a7a3b6b5a6a7867386ba76b2768276
private theorem box30654_8_gram27_checked : box30654_8_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram27_run (by decide +kernel)

def box30654_8_gram25 : Tree 12 := .split 10 0x7082805363b853b863a853a8a786a586b8768276 6 7 (74229032745759) box30654_8_gram26 box30654_8_gram27
private theorem box30654_8_gram25_checked : box30654_8_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram25_run box30654_8_gram25_left_eq box30654_8_gram25_right_eq box30654_8_gram26_checked box30654_8_gram27_checked

private def box30654_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram24_right.bind (run row30654Orientation.signs 10 0x7082a1858175805353b8ba86a5867586b8768276))).map Grid.toRows)
private def box30654_8_gram28_run0 : Option (Grid 12) := box30654_8_gram28_run0Rows.map Grid.ofRows
private theorem box30654_8_gram28_run0_eq : (box30654_8_gram24_right.bind (run row30654Orientation.signs 10 0x7082a1858175805353b8ba86a5867586b8768276)) = box30654_8_gram28_run0 := by decide +kernel

private theorem box30654_8_gram28_run : box30654_8_gram24_right.bind (run row30654Orientation.signs 10 0x7082a1858175805353b8ba86a5867586b8768276) = box30654_8_gram28_run0 :=
  box30654_8_gram28_run0_eq

private def box30654_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram28_run0 0 0 6 7 (74229032745759) false).map Grid.toRows)
private def box30654_8_gram28_left : Option (Grid 12) := box30654_8_gram28_leftRows.map Grid.ofRows
private theorem box30654_8_gram28_left_eq : splitChild? row30654Orientation.signs box30654_8_gram28_run0 0 0 6 7 (74229032745759) false = box30654_8_gram28_left := by decide +kernel

private def box30654_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram28_run0 0 0 6 7 (74229032745759) true).map Grid.toRows)
private def box30654_8_gram28_right : Option (Grid 12) := box30654_8_gram28_rightRows.map Grid.ofRows
private theorem box30654_8_gram28_right_eq : splitChild? row30654Orientation.signs box30654_8_gram28_run0 0 0 6 7 (74229032745759) true = box30654_8_gram28_right := by decide +kernel

private def box30654_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram28_left.bind (run row30654Orientation.signs 31 0x54212130321031b521a4b18454a2b15232b842a7a2b6b5a6ba76b4768476a1758175715454a2a4b9b3a964a742a75287a2b6a7867586ba76b876b2768276))).map Grid.toRows)
private def box30654_8_gram29_run0 : Option (Grid 12) := box30654_8_gram29_run0Rows.map Grid.ofRows
private theorem box30654_8_gram29_run0_eq : (box30654_8_gram28_left.bind (run row30654Orientation.signs 31 0x54212130321031b521a4b18454a2b15232b842a7a2b6b5a6ba76b4768476a1758175715454a2a4b9b3a964a742a75287a2b6a7867586ba76b876b2768276)) = box30654_8_gram29_run0 := by decide +kernel

private theorem box30654_8_gram29_run : box30654_8_gram28_left.bind (run row30654Orientation.signs 31 0x54212130321031b521a4b18454a2b15232b842a7a2b6b5a6ba76b4768476a1758175715454a2a4b9b3a964a742a75287a2b6a7867586ba76b876b2768276) = box30654_8_gram29_run0 :=
  box30654_8_gram29_run0_eq

def box30654_8_gram29 : Tree 12 := .close 31 0x54212130321031b521a4b18454a2b15232b842a7a2b6b5a6ba76b4768476a1758175715454a2a4b9b3a964a742a75287a2b6a7867586ba76b876b2768276
private theorem box30654_8_gram29_checked : box30654_8_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram29_run (by decide +kernel)

private def box30654_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram28_right.bind (run row30654Orientation.signs 32 0x524152312130312054103210317571a421a450b354a2b0824082405132b8a2b67386ba768476a175715480b350b354a2b082b062b052a4b9b3a963b842b764a742a75287a2b6b5a6ba86a7867586ba76b876b27682766072))).map Grid.toRows)
private def box30654_8_gram30_run0 : Option (Grid 12) := box30654_8_gram30_run0Rows.map Grid.ofRows
private theorem box30654_8_gram30_run0_eq : (box30654_8_gram28_right.bind (run row30654Orientation.signs 32 0x524152312130312054103210317571a421a450b354a2b0824082405132b8a2b67386ba768476a175715480b350b354a2b082b062b052a4b9b3a963b842b764a742a75287a2b6b5a6ba86a7867586ba76b876b27682766072)) = box30654_8_gram30_run0 := by decide +kernel

private def box30654_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram30_run0.bind (run row30654Orientation.signs 12 0x524152312130312054103210317571a421a450b354a2b082))).map Grid.toRows)
private def box30654_8_gram30_run32 : Option (Grid 12) := box30654_8_gram30_run32Rows.map Grid.ofRows
private theorem box30654_8_gram30_run32_eq : (box30654_8_gram30_run0.bind (run row30654Orientation.signs 12 0x524152312130312054103210317571a421a450b354a2b082)) = box30654_8_gram30_run32 := by decide +kernel

private theorem box30654_8_gram30_run : box30654_8_gram28_right.bind (run row30654Orientation.signs 44 0x524152312130312054103210317571a421a450b354a2b0824082405132b8a2b67386ba768476a175715480b350b354a2b082b062b052a4b9b3a963b842b764a742a75287a2b6b5a6ba86a7867586ba76b876b27682766072) = box30654_8_gram30_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x524152312130312054103210317571a421a450b354a2b0824082405132b8a2b67386ba768476a175715480b350b354a2b082b062b052a4b9b3a963b842b764a742a75287a2b6b5a6ba86a7867586ba76b876b27682766072 box30654_8_gram30_run0_eq (box30654_8_gram30_run32_eq)

def box30654_8_gram30 : Tree 12 := .close 44 0x524152312130312054103210317571a421a450b354a2b0824082405132b8a2b67386ba768476a175715480b350b354a2b082b062b052a4b9b3a963b842b764a742a75287a2b6b5a6ba86a7867586ba76b876b27682766072
private theorem box30654_8_gram30_checked : box30654_8_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram30_run (by decide +kernel)

def box30654_8_gram28 : Tree 12 := .split 10 0x7082a1858175805353b8ba86a5867586b8768276 6 7 (74229032745759) box30654_8_gram29 box30654_8_gram30
private theorem box30654_8_gram28_checked : box30654_8_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram28_run box30654_8_gram28_left_eq box30654_8_gram28_right_eq box30654_8_gram29_checked box30654_8_gram30_checked

def box30654_8_gram24 : Tree 12 := .split 8 0xa4b9b3a9a3b6ba76ba7282b675a6a786 6 8 (-80006588117722) box30654_8_gram25 box30654_8_gram28
private theorem box30654_8_gram24_checked : box30654_8_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram24_run box30654_8_gram24_left_eq box30654_8_gram24_right_eq box30654_8_gram25_checked box30654_8_gram28_checked

private def box30654_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram23_right.bind (run row30654Orientation.signs 11 0xa4b9b3a964b742b764a7a3b6a2b682b675a6ba76b276))).map Grid.toRows)
private def box30654_8_gram31_run0 : Option (Grid 12) := box30654_8_gram31_run0Rows.map Grid.ofRows
private theorem box30654_8_gram31_run0_eq : (box30654_8_gram23_right.bind (run row30654Orientation.signs 11 0xa4b9b3a964b742b764a7a3b6a2b682b675a6ba76b276)) = box30654_8_gram31_run0 := by decide +kernel

private theorem box30654_8_gram31_run : box30654_8_gram23_right.bind (run row30654Orientation.signs 11 0xa4b9b3a964b742b764a7a3b6a2b682b675a6ba76b276) = box30654_8_gram31_run0 :=
  box30654_8_gram31_run0_eq

private def box30654_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram31_run0 0 0 6 8 (-80006588117722) false).map Grid.toRows)
private def box30654_8_gram31_left : Option (Grid 12) := box30654_8_gram31_leftRows.map Grid.ofRows
private theorem box30654_8_gram31_left_eq : splitChild? row30654Orientation.signs box30654_8_gram31_run0 0 0 6 8 (-80006588117722) false = box30654_8_gram31_left := by decide +kernel

private def box30654_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram31_run0 0 0 6 8 (-80006588117722) true).map Grid.toRows)
private def box30654_8_gram31_right : Option (Grid 12) := box30654_8_gram31_rightRows.map Grid.ofRows
private theorem box30654_8_gram31_right_eq : splitChild? row30654Orientation.signs box30654_8_gram31_run0 0 0 6 8 (-80006588117722) true = box30654_8_gram31_right := by decide +kernel

private def box30654_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram31_left.bind (run row30654Orientation.signs 24 0x70437351435131203210317571a421a4a175715432b654a67386a1858175715463b863a853a864a754a6a786a5867586))).map Grid.toRows)
private def box30654_8_gram32_run0 : Option (Grid 12) := box30654_8_gram32_run0Rows.map Grid.ofRows
private theorem box30654_8_gram32_run0_eq : (box30654_8_gram31_left.bind (run row30654Orientation.signs 24 0x70437351435131203210317571a421a4a175715432b654a67386a1858175715463b863a853a864a754a6a786a5867586)) = box30654_8_gram32_run0 := by decide +kernel

private theorem box30654_8_gram32_run : box30654_8_gram31_left.bind (run row30654Orientation.signs 24 0x70437351435131203210317571a421a4a175715432b654a67386a1858175715463b863a853a864a754a6a786a5867586) = box30654_8_gram32_run0 :=
  box30654_8_gram32_run0_eq

def box30654_8_gram32 : Tree 12 := .close 24 0x70437351435131203210317571a421a4a175715432b654a67386a1858175715463b863a853a864a754a6a786a5867586
private theorem box30654_8_gram32_checked : box30654_8_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram32_run (by decide +kernel)

private def box30654_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram31_right.bind (run row30654Orientation.signs 4 0x805363b853b8b876))).map Grid.toRows)
private def box30654_8_gram33_run0 : Option (Grid 12) := box30654_8_gram33_run0Rows.map Grid.ofRows
private theorem box30654_8_gram33_run0_eq : (box30654_8_gram31_right.bind (run row30654Orientation.signs 4 0x805363b853b8b876)) = box30654_8_gram33_run0 := by decide +kernel

private theorem box30654_8_gram33_run : box30654_8_gram31_right.bind (run row30654Orientation.signs 4 0x805363b853b8b876) = box30654_8_gram33_run0 :=
  box30654_8_gram33_run0_eq

private def box30654_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram33_run0 0 0 6 7 (85784143489685) false).map Grid.toRows)
private def box30654_8_gram33_left : Option (Grid 12) := box30654_8_gram33_leftRows.map Grid.ofRows
private theorem box30654_8_gram33_left_eq : splitChild? row30654Orientation.signs box30654_8_gram33_run0 0 0 6 7 (85784143489685) false = box30654_8_gram33_left := by decide +kernel

private def box30654_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram33_run0 0 0 6 7 (85784143489685) true).map Grid.toRows)
private def box30654_8_gram33_right : Option (Grid 12) := box30654_8_gram33_rightRows.map Grid.ofRows
private theorem box30654_8_gram33_right_eq : splitChild? row30654Orientation.signs box30654_8_gram33_run0 0 0 6 7 (85784143489685) true = box30654_8_gram33_right := by decide +kernel

private def box30654_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram33_left.bind (run row30654Orientation.signs 28 0x8042405154a6847680b350b3b082b072b0527032a4b9b3a932b864b742b764a742a75287a2b6b5a6ba86a78675867386ba76b876b2768276))).map Grid.toRows)
private def box30654_8_gram34_run0 : Option (Grid 12) := box30654_8_gram34_run0Rows.map Grid.ofRows
private theorem box30654_8_gram34_run0_eq : (box30654_8_gram33_left.bind (run row30654Orientation.signs 28 0x8042405154a6847680b350b3b082b072b0527032a4b9b3a932b864b742b764a742a75287a2b6b5a6ba86a78675867386ba76b876b2768276)) = box30654_8_gram34_run0 := by decide +kernel

private theorem box30654_8_gram34_run : box30654_8_gram33_left.bind (run row30654Orientation.signs 28 0x8042405154a6847680b350b3b082b072b0527032a4b9b3a932b864b742b764a742a75287a2b6b5a6ba86a78675867386ba76b876b2768276) = box30654_8_gram34_run0 :=
  box30654_8_gram34_run0_eq

def box30654_8_gram34 : Tree 12 := .close 28 0x8042405154a6847680b350b3b082b072b0527032a4b9b3a932b864b742b764a742a75287a2b6b5a6ba86a78675867386ba76b876b2768276
private theorem box30654_8_gram34_checked : box30654_8_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram34_run (by decide +kernel)

private def box30654_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram33_right.bind (run row30654Orientation.signs 17 0x80424051847680b350b354a2b082b0728032a4b9b3a932b85286ba76b876b2768276))).map Grid.toRows)
private def box30654_8_gram35_run0 : Option (Grid 12) := box30654_8_gram35_run0Rows.map Grid.ofRows
private theorem box30654_8_gram35_run0_eq : (box30654_8_gram33_right.bind (run row30654Orientation.signs 17 0x80424051847680b350b354a2b082b0728032a4b9b3a932b85286ba76b876b2768276)) = box30654_8_gram35_run0 := by decide +kernel

private theorem box30654_8_gram35_run : box30654_8_gram33_right.bind (run row30654Orientation.signs 17 0x80424051847680b350b354a2b082b0728032a4b9b3a932b85286ba76b876b2768276) = box30654_8_gram35_run0 :=
  box30654_8_gram35_run0_eq

def box30654_8_gram35 : Tree 12 := .close 17 0x80424051847680b350b354a2b082b0728032a4b9b3a932b85286ba76b876b2768276
private theorem box30654_8_gram35_checked : box30654_8_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram35_run (by decide +kernel)

def box30654_8_gram33 : Tree 12 := .split 4 0x805363b853b8b876 6 7 (85784143489685) box30654_8_gram34 box30654_8_gram35
private theorem box30654_8_gram33_checked : box30654_8_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram33_run box30654_8_gram33_left_eq box30654_8_gram33_right_eq box30654_8_gram34_checked box30654_8_gram35_checked

def box30654_8_gram31 : Tree 12 := .split 11 0xa4b9b3a964b742b764a7a3b6a2b682b675a6ba76b276 6 8 (-80006588117722) box30654_8_gram32 box30654_8_gram33
private theorem box30654_8_gram31_checked : box30654_8_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram31_run box30654_8_gram31_left_eq box30654_8_gram31_right_eq box30654_8_gram32_checked box30654_8_gram33_checked

def box30654_8_gram23 : Tree 12 := .split 3 0xa786a5866385 6 7 (80006588117722) box30654_8_gram24 box30654_8_gram31
private theorem box30654_8_gram23_checked : box30654_8_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram23_run box30654_8_gram23_left_eq box30654_8_gram23_right_eq box30654_8_gram24_checked box30654_8_gram31_checked

def box30654_8_gram15 : Tree 12 := .split 4 0xba72b462b2766472 6 8 (-91561698861648) box30654_8_gram16 box30654_8_gram23
private theorem box30654_8_gram15_checked : box30654_8_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram15_run box30654_8_gram15_left_eq box30654_8_gram15_right_eq box30654_8_gram16_checked box30654_8_gram23_checked

private def box30654_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram14_right.bind (run row30654Orientation.signs 11 0xba4296a7976464b742b796a7ba72b46264b764a7b276))).map Grid.toRows)
private def box30654_8_gram36_run0 : Option (Grid 12) := box30654_8_gram36_run0Rows.map Grid.ofRows
private theorem box30654_8_gram36_run0_eq : (box30654_8_gram14_right.bind (run row30654Orientation.signs 11 0xba4296a7976464b742b796a7ba72b46264b764a7b276)) = box30654_8_gram36_run0 := by decide +kernel

private theorem box30654_8_gram36_run : box30654_8_gram14_right.bind (run row30654Orientation.signs 11 0xba4296a7976464b742b796a7ba72b46264b764a7b276) = box30654_8_gram36_run0 :=
  box30654_8_gram36_run0_eq

private def box30654_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram36_run0 0 0 6 8 (-91561698861648) false).map Grid.toRows)
private def box30654_8_gram36_left : Option (Grid 12) := box30654_8_gram36_leftRows.map Grid.ofRows
private theorem box30654_8_gram36_left_eq : splitChild? row30654Orientation.signs box30654_8_gram36_run0 0 0 6 8 (-91561698861648) false = box30654_8_gram36_left := by decide +kernel

private def box30654_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram36_run0 0 0 6 8 (-91561698861648) true).map Grid.toRows)
private def box30654_8_gram36_right : Option (Grid 12) := box30654_8_gram36_rightRows.map Grid.ofRows
private theorem box30654_8_gram36_right_eq : splitChild? row30654Orientation.signs box30654_8_gram36_run0 0 0 6 8 (-91561698861648) true = box30654_8_gram36_right := by decide +kernel

private def box30654_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram36_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586))).map Grid.toRows)
private def box30654_8_gram37_run0 : Option (Grid 12) := box30654_8_gram37_run0Rows.map Grid.ofRows
private theorem box30654_8_gram37_run0_eq : (box30654_8_gram36_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586)) = box30654_8_gram37_run0 := by decide +kernel

private theorem box30654_8_gram37_run : box30654_8_gram36_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586) = box30654_8_gram37_run0 :=
  box30654_8_gram37_run0_eq

private def box30654_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram37_run0 0 0 6 7 (103116809605574) false).map Grid.toRows)
private def box30654_8_gram37_left : Option (Grid 12) := box30654_8_gram37_leftRows.map Grid.ofRows
private theorem box30654_8_gram37_left_eq : splitChild? row30654Orientation.signs box30654_8_gram37_run0 0 0 6 7 (103116809605574) false = box30654_8_gram37_left := by decide +kernel

private def box30654_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram37_run0 0 0 6 7 (103116809605574) true).map Grid.toRows)
private def box30654_8_gram37_right : Option (Grid 12) := box30654_8_gram37_rightRows.map Grid.ofRows
private theorem box30654_8_gram37_right_eq : splitChild? row30654Orientation.signs box30654_8_gram37_run0 0 0 6 7 (103116809605574) true = box30654_8_gram37_right := by decide +kernel

private def box30654_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram37_left.bind (run row30654Orientation.signs 30 0x60436042405150b3b082b072504154a68073703242a732b67364a4b9b3a963b853b864a74387ba768476a764b86364b742b7b5a67386ba76b2768276))).map Grid.toRows)
private def box30654_8_gram38_run0 : Option (Grid 12) := box30654_8_gram38_run0Rows.map Grid.ofRows
private theorem box30654_8_gram38_run0_eq : (box30654_8_gram37_left.bind (run row30654Orientation.signs 30 0x60436042405150b3b082b072504154a68073703242a732b67364a4b9b3a963b853b864a74387ba768476a764b86364b742b7b5a67386ba76b2768276)) = box30654_8_gram38_run0 := by decide +kernel

private theorem box30654_8_gram38_run : box30654_8_gram37_left.bind (run row30654Orientation.signs 30 0x60436042405150b3b082b072504154a68073703242a732b67364a4b9b3a963b853b864a74387ba768476a764b86364b742b7b5a67386ba76b2768276) = box30654_8_gram38_run0 :=
  box30654_8_gram38_run0_eq

def box30654_8_gram38 : Tree 12 := .close 30 0x60436042405150b3b082b072504154a68073703242a732b67364a4b9b3a963b853b864a74387ba768476a764b86364b742b7b5a67386ba76b2768276
private theorem box30654_8_gram38_checked : box30654_8_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram38_run (by decide +kernel)

private def box30654_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram37_right.bind (run row30654Orientation.signs 32 0xa421213032b6a476a17631b5a175a16532a4b194715454b35463b14391436143b462a7423120a4b9b3a975a864b742b764a742a74387a2b632b6b5a675867386ba768476b276a764))).map Grid.toRows)
private def box30654_8_gram39_run0 : Option (Grid 12) := box30654_8_gram39_run0Rows.map Grid.ofRows
private theorem box30654_8_gram39_run0_eq : (box30654_8_gram37_right.bind (run row30654Orientation.signs 32 0xa421213032b6a476a17631b5a175a16532a4b194715454b35463b14391436143b462a7423120a4b9b3a975a864b742b764a742a74387a2b632b6b5a675867386ba768476b276a764)) = box30654_8_gram39_run0 := by decide +kernel

private def box30654_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram39_run0.bind (run row30654Orientation.signs 4 0xa421213032b6a476))).map Grid.toRows)
private def box30654_8_gram39_run32 : Option (Grid 12) := box30654_8_gram39_run32Rows.map Grid.ofRows
private theorem box30654_8_gram39_run32_eq : (box30654_8_gram39_run0.bind (run row30654Orientation.signs 4 0xa421213032b6a476)) = box30654_8_gram39_run32 := by decide +kernel

private theorem box30654_8_gram39_run : box30654_8_gram37_right.bind (run row30654Orientation.signs 36 0xa421213032b6a476a17631b5a175a16532a4b194715454b35463b14391436143b462a7423120a4b9b3a975a864b742b764a742a74387a2b632b6b5a675867386ba768476b276a764) = box30654_8_gram39_run32 :=
  run_from_eq row30654Orientation.signs 32 4 0xa421213032b6a476a17631b5a175a16532a4b194715454b35463b14391436143b462a7423120a4b9b3a975a864b742b764a742a74387a2b632b6b5a675867386ba768476b276a764 box30654_8_gram39_run0_eq (box30654_8_gram39_run32_eq)

def box30654_8_gram39 : Tree 12 := .close 36 0xa421213032b6a476a17631b5a175a16532a4b194715454b35463b14391436143b462a7423120a4b9b3a975a864b742b764a742a74387a2b632b6b5a675867386ba768476b276a764
private theorem box30654_8_gram39_checked : box30654_8_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram39_run (by decide +kernel)

def box30654_8_gram37 : Tree 12 := .split 5 0x63a8a36563b863a8a586 6 7 (103116809605574) box30654_8_gram38 box30654_8_gram39
private theorem box30654_8_gram37_checked : box30654_8_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram37_run box30654_8_gram37_left_eq box30654_8_gram37_right_eq box30654_8_gram38_checked box30654_8_gram39_checked

private def box30654_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram36_right.bind (run row30654Orientation.signs 3 0xa16563a8a586))).map Grid.toRows)
private def box30654_8_gram40_run0 : Option (Grid 12) := box30654_8_gram40_run0Rows.map Grid.ofRows
private theorem box30654_8_gram40_run0_eq : (box30654_8_gram36_right.bind (run row30654Orientation.signs 3 0xa16563a8a586)) = box30654_8_gram40_run0 := by decide +kernel

private theorem box30654_8_gram40_run : box30654_8_gram36_right.bind (run row30654Orientation.signs 3 0xa16563a8a586) = box30654_8_gram40_run0 :=
  box30654_8_gram40_run0_eq

private def box30654_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram40_run0 0 0 6 7 (103116809605574) false).map Grid.toRows)
private def box30654_8_gram40_left : Option (Grid 12) := box30654_8_gram40_leftRows.map Grid.ofRows
private theorem box30654_8_gram40_left_eq : splitChild? row30654Orientation.signs box30654_8_gram40_run0 0 0 6 7 (103116809605574) false = box30654_8_gram40_left := by decide +kernel

private def box30654_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram40_run0 0 0 6 7 (103116809605574) true).map Grid.toRows)
private def box30654_8_gram40_right : Option (Grid 12) := box30654_8_gram40_rightRows.map Grid.ofRows
private theorem box30654_8_gram40_right_eq : splitChild? row30654Orientation.signs box30654_8_gram40_run0 0 0 6 7 (103116809605574) true = box30654_8_gram40_right := by decide +kernel

private def box30654_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram40_left.bind (run row30654Orientation.signs 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276))).map Grid.toRows)
private def box30654_8_gram41_run0 : Option (Grid 12) := box30654_8_gram41_run0Rows.map Grid.ofRows
private theorem box30654_8_gram41_run0_eq : (box30654_8_gram40_left.bind (run row30654Orientation.signs 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276)) = box30654_8_gram41_run0 := by decide +kernel

private theorem box30654_8_gram41_run : box30654_8_gram40_left.bind (run row30654Orientation.signs 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276) = box30654_8_gram41_run0 :=
  box30654_8_gram41_run0_eq

private def box30654_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram41_run0 0 0 6 8 (-80006588117722) false).map Grid.toRows)
private def box30654_8_gram41_left : Option (Grid 12) := box30654_8_gram41_leftRows.map Grid.ofRows
private theorem box30654_8_gram41_left_eq : splitChild? row30654Orientation.signs box30654_8_gram41_run0 0 0 6 8 (-80006588117722) false = box30654_8_gram41_left := by decide +kernel

private def box30654_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram41_run0 0 0 6 8 (-80006588117722) true).map Grid.toRows)
private def box30654_8_gram41_right : Option (Grid 12) := box30654_8_gram41_rightRows.map Grid.ofRows
private theorem box30654_8_gram41_right_eq : splitChild? row30654Orientation.signs box30654_8_gram41_run0 0 0 6 8 (-80006588117722) true = box30654_8_gram41_right := by decide +kernel

private def box30654_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram41_left.bind (run row30654Orientation.signs 22 0x543131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586))).map Grid.toRows)
private def box30654_8_gram42_run0 : Option (Grid 12) := box30654_8_gram42_run0Rows.map Grid.ofRows
private theorem box30654_8_gram42_run0_eq : (box30654_8_gram41_left.bind (run row30654Orientation.signs 22 0x543131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586)) = box30654_8_gram42_run0 := by decide +kernel

private theorem box30654_8_gram42_run : box30654_8_gram41_left.bind (run row30654Orientation.signs 22 0x543131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586) = box30654_8_gram42_run0 :=
  box30654_8_gram42_run0_eq

def box30654_8_gram42 : Tree 12 := .close 22 0x543131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586
private theorem box30654_8_gram42_checked : box30654_8_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram42_run (by decide +kernel)

private def box30654_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram41_right.bind (run row30654Orientation.signs 25 0x534131203210317571a421a432b654a67586738643868476a175a165715463b853b863a864a775a654a6a786a5867586b876))).map Grid.toRows)
private def box30654_8_gram43_run0 : Option (Grid 12) := box30654_8_gram43_run0Rows.map Grid.ofRows
private theorem box30654_8_gram43_run0_eq : (box30654_8_gram41_right.bind (run row30654Orientation.signs 25 0x534131203210317571a421a432b654a67586738643868476a175a165715463b853b863a864a775a654a6a786a5867586b876)) = box30654_8_gram43_run0 := by decide +kernel

private theorem box30654_8_gram43_run : box30654_8_gram41_right.bind (run row30654Orientation.signs 25 0x534131203210317571a421a432b654a67586738643868476a175a165715463b853b863a864a775a654a6a786a5867586b876) = box30654_8_gram43_run0 :=
  box30654_8_gram43_run0_eq

def box30654_8_gram43 : Tree 12 := .close 25 0x534131203210317571a421a432b654a67586738643868476a175a165715463b853b863a864a775a654a6a786a5867586b876
private theorem box30654_8_gram43_checked : box30654_8_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram43_run (by decide +kernel)

def box30654_8_gram41 : Tree 12 := .split 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276 6 8 (-80006588117722) box30654_8_gram42 box30654_8_gram43
private theorem box30654_8_gram41_checked : box30654_8_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram41_run box30654_8_gram41_left_eq box30654_8_gram41_right_eq box30654_8_gram42_checked box30654_8_gram43_checked

private def box30654_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram40_right.bind (run row30654Orientation.signs 32 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b792b796a742a797b6976496b796a764a797b6a7649764a4b9b3a996b764b742b796a7a3b6a2b6b5a67586ba76b276a7649764))).map Grid.toRows)
private def box30654_8_gram44_run0 : Option (Grid 12) := box30654_8_gram44_run0Rows.map Grid.ofRows
private theorem box30654_8_gram44_run0_eq : (box30654_8_gram40_right.bind (run row30654Orientation.signs 32 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b792b796a742a797b6976496b796a764a797b6a7649764a4b9b3a996b764b742b796a7a3b6a2b6b5a67586ba76b276a7649764)) = box30654_8_gram44_run0 := by decide +kernel

private def box30654_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram44_run0.bind (run row30654Orientation.signs 32 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b6))).map Grid.toRows)
private def box30654_8_gram44_run32 : Option (Grid 12) := box30654_8_gram44_run32Rows.map Grid.ofRows
private theorem box30654_8_gram44_run32_eq : (box30654_8_gram44_run0.bind (run row30654Orientation.signs 32 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b6)) = box30654_8_gram44_run32 := by decide +kernel

private def box30654_8_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram44_run32.bind (run row30654Orientation.signs 4 0x321032a992a792b6))).map Grid.toRows)
private def box30654_8_gram44_run64 : Option (Grid 12) := box30654_8_gram44_run64Rows.map Grid.ofRows
private theorem box30654_8_gram44_run64_eq : (box30654_8_gram44_run32.bind (run row30654Orientation.signs 4 0x321032a992a792b6)) = box30654_8_gram44_run64 := by decide +kernel

private theorem box30654_8_gram44_run : box30654_8_gram40_right.bind (run row30654Orientation.signs 68 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b792b796a742a797b6976496b796a764a797b6a7649764a4b9b3a996b764b742b796a7a3b6a2b6b5a67586ba76b276a7649764) = box30654_8_gram44_run64 :=
  run_from_eq row30654Orientation.signs 32 36 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b792b796a742a797b6976496b796a764a797b6a7649764a4b9b3a996b764b742b796a7a3b6a2b6b5a67586ba76b276a7649764 box30654_8_gram44_run0_eq (run_from_eq row30654Orientation.signs 32 4 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b6 box30654_8_gram44_run32_eq (box30654_8_gram44_run64_eq))

def box30654_8_gram44 : Tree 12 := .close 68 0x321032a992a792b631b521a4b194976491a2a492b4622130312032a996b796a764a792a742a797b692b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b792b796a742a797b6976496b796a764a797b6a7649764a4b9b3a996b764b742b796a7a3b6a2b6b5a67586ba76b276a7649764
private theorem box30654_8_gram44_checked : box30654_8_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram44_run (by decide +kernel)

def box30654_8_gram40 : Tree 12 := .split 3 0xa16563a8a586 6 7 (103116809605574) box30654_8_gram41 box30654_8_gram44
private theorem box30654_8_gram40_checked : box30654_8_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram40_run box30654_8_gram40_left_eq box30654_8_gram40_right_eq box30654_8_gram41_checked box30654_8_gram44_checked

def box30654_8_gram36 : Tree 12 := .split 11 0xba4296a7976464b742b796a7ba72b46264b764a7b276 6 8 (-91561698861648) box30654_8_gram37 box30654_8_gram40
private theorem box30654_8_gram36_checked : box30654_8_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram36_run box30654_8_gram36_left_eq box30654_8_gram36_right_eq box30654_8_gram37_checked box30654_8_gram40_checked

def box30654_8_gram14 : Tree 12 := .split 1 0x63b8 6 7 (91561698861648) box30654_8_gram15 box30654_8_gram36
private theorem box30654_8_gram14_checked : box30654_8_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram14_run box30654_8_gram14_left_eq box30654_8_gram14_right_eq box30654_8_gram15_checked box30654_8_gram36_checked

private def box30654_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram13_right.bind (run row30654Orientation.signs 17 0xa58686a5a58686a5a58686a5a58686a5a36563b864b782b6a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_8_gram45_run0 : Option (Grid 12) := box30654_8_gram45_run0Rows.map Grid.ofRows
private theorem box30654_8_gram45_run0_eq : (box30654_8_gram13_right.bind (run row30654Orientation.signs 17 0xa58686a5a58686a5a58686a5a58686a5a36563b864b782b6a58686a5ba85a5866385)) = box30654_8_gram45_run0 := by decide +kernel

private theorem box30654_8_gram45_run : box30654_8_gram13_right.bind (run row30654Orientation.signs 17 0xa58686a5a58686a5a58686a5a58686a5a36563b864b782b6a58686a5ba85a5866385) = box30654_8_gram45_run0 :=
  box30654_8_gram45_run0_eq

private def box30654_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram45_run0 0 0 6 7 (91561698861648) false).map Grid.toRows)
private def box30654_8_gram45_left : Option (Grid 12) := box30654_8_gram45_leftRows.map Grid.ofRows
private theorem box30654_8_gram45_left_eq : splitChild? row30654Orientation.signs box30654_8_gram45_run0 0 0 6 7 (91561698861648) false = box30654_8_gram45_left := by decide +kernel

private def box30654_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram45_run0 0 0 6 7 (91561698861648) true).map Grid.toRows)
private def box30654_8_gram45_right : Option (Grid 12) := box30654_8_gram45_rightRows.map Grid.ofRows
private theorem box30654_8_gram45_right_eq : splitChild? row30654Orientation.signs box30654_8_gram45_run0 0 0 6 7 (91561698861648) true = box30654_8_gram45_right := by decide +kernel

private def box30654_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram45_left.bind (run row30654Orientation.signs 32 0x5431542143212130312032104386847632b5317571a421a4a4b964a754a75287ba86a7867586738686a5a175a165715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b2768276))).map Grid.toRows)
private def box30654_8_gram46_run0 : Option (Grid 12) := box30654_8_gram46_run0Rows.map Grid.ofRows
private theorem box30654_8_gram46_run0_eq : (box30654_8_gram45_left.bind (run row30654Orientation.signs 32 0x5431542143212130312032104386847632b5317571a421a4a4b964a754a75287ba86a7867586738686a5a175a165715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b2768276)) = box30654_8_gram46_run0 := by decide +kernel

private def box30654_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram46_run0.bind (run row30654Orientation.signs 9 0x5431542143212130312032104386847632b5))).map Grid.toRows)
private def box30654_8_gram46_run32 : Option (Grid 12) := box30654_8_gram46_run32Rows.map Grid.ofRows
private theorem box30654_8_gram46_run32_eq : (box30654_8_gram46_run0.bind (run row30654Orientation.signs 9 0x5431542143212130312032104386847632b5)) = box30654_8_gram46_run32 := by decide +kernel

private theorem box30654_8_gram46_run : box30654_8_gram45_left.bind (run row30654Orientation.signs 41 0x5431542143212130312032104386847632b5317571a421a4a4b964a754a75287ba86a7867586738686a5a175a165715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b2768276) = box30654_8_gram46_run32 :=
  run_from_eq row30654Orientation.signs 32 9 0x5431542143212130312032104386847632b5317571a421a4a4b964a754a75287ba86a7867586738686a5a175a165715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b2768276 box30654_8_gram46_run0_eq (box30654_8_gram46_run32_eq)

def box30654_8_gram46 : Tree 12 := .close 41 0x5431542143212130312032104386847632b5317571a421a4a4b964a754a75287ba86a7867586738686a5a175a165715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b2768276
private theorem box30654_8_gram46_checked : box30654_8_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram46_run (by decide +kernel)

private def box30654_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram45_right.bind (run row30654Orientation.signs 29 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b742a7a2b652b6b5a675a6b4a6ba86a78675865286b876b276827686a5))).map Grid.toRows)
private def box30654_8_gram47_run0 : Option (Grid 12) := box30654_8_gram47_run0Rows.map Grid.ofRows
private theorem box30654_8_gram47_run0_eq : (box30654_8_gram45_right.bind (run row30654Orientation.signs 29 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b742a7a2b652b6b5a675a6b4a6ba86a78675865286b876b276827686a5)) = box30654_8_gram47_run0 := by decide +kernel

private theorem box30654_8_gram47_run : box30654_8_gram45_right.bind (run row30654Orientation.signs 29 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b742a7a2b652b6b5a675a6b4a6ba86a78675865286b876b276827686a5) = box30654_8_gram47_run0 :=
  box30654_8_gram47_run0_eq

def box30654_8_gram47 : Tree 12 := .close 29 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b742a7a2b652b6b5a675a6b4a6ba86a78675865286b876b276827686a5
private theorem box30654_8_gram47_checked : box30654_8_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram47_run (by decide +kernel)

def box30654_8_gram45 : Tree 12 := .split 17 0xa58686a5a58686a5a58686a5a58686a5a36563b864b782b6a58686a5ba85a5866385 6 7 (91561698861648) box30654_8_gram46 box30654_8_gram47
private theorem box30654_8_gram45_checked : box30654_8_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram45_run box30654_8_gram45_left_eq box30654_8_gram45_right_eq box30654_8_gram46_checked box30654_8_gram47_checked

def box30654_8_gram13 : Tree 12 := .split 2 0x64a7b276 6 8 (-68451477373796) box30654_8_gram14 box30654_8_gram45
theorem box30654_8_gram13_checked : box30654_8_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram13_run box30654_8_gram13_left_eq box30654_8_gram13_right_eq box30654_8_gram14_checked box30654_8_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
