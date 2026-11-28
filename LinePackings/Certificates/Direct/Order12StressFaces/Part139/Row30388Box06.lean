module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30388 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30388_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30388Pattern row30388Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30388_6_start : Option (Grid 12) := box30388_6_startRows.map Grid.ofRows
private theorem box30388_6_start_eq : (some (angleStart row30388Pattern row30388Cuts (208959985835573, 209329421742506))) = box30388_6_start := by decide +kernel

private def box30388_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_start.bind (run row30388Orientation.signs 32 0x42952195a194918471a390a38143a0434081534131a0a04380434081421061a99276b394a1949184318440a3a09381439043804386b976b965b963a943a943a891a831a8b597b596a7957695b894a793a0839273b0724081))).map Grid.toRows)
private def box30388_6_gram0_run0 : Option (Grid 12) := box30388_6_gram0_run0Rows.map Grid.ofRows
private theorem box30388_6_gram0_run0_eq : (box30388_6_start.bind (run row30388Orientation.signs 32 0x42952195a194918471a390a38143a0434081534131a0a04380434081421061a99276b394a1949184318440a3a09381439043804386b976b965b963a943a943a891a831a8b597b596a7957695b894a793a0839273b0724081)) = box30388_6_gram0_run0 := by decide +kernel

private def box30388_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram0_run0.bind (run row30388Orientation.signs 12 0x42952195a194918471a390a38143a0434081534131a0a043))).map Grid.toRows)
private def box30388_6_gram0_run32 : Option (Grid 12) := box30388_6_gram0_run32Rows.map Grid.ofRows
private theorem box30388_6_gram0_run32_eq : (box30388_6_gram0_run0.bind (run row30388Orientation.signs 12 0x42952195a194918471a390a38143a0434081534131a0a043)) = box30388_6_gram0_run32 := by decide +kernel

private theorem box30388_6_gram0_run : box30388_6_start.bind (run row30388Orientation.signs 44 0x42952195a194918471a390a38143a0434081534131a0a04380434081421061a99276b394a1949184318440a3a09381439043804386b976b965b963a943a943a891a831a8b597b596a7957695b894a793a0839273b0724081) = box30388_6_gram0_run32 :=
  run_from_eq row30388Orientation.signs 32 12 0x42952195a194918471a390a38143a0434081534131a0a04380434081421061a99276b394a1949184318440a3a09381439043804386b976b965b963a943a943a891a831a8b597b596a7957695b894a793a0839273b0724081 box30388_6_gram0_run0_eq (box30388_6_gram0_run32_eq)

private def box30388_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram0_run32 0 0 1 6 (8362015581320) false).map Grid.toRows)
private def box30388_6_gram0_left : Option (Grid 12) := box30388_6_gram0_leftRows.map Grid.ofRows
private theorem box30388_6_gram0_left_eq : splitChild? row30388Orientation.signs box30388_6_gram0_run32 0 0 1 6 (8362015581320) false = box30388_6_gram0_left := by decide +kernel

private def box30388_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram0_run32 0 0 1 6 (8362015581320) true).map Grid.toRows)
private def box30388_6_gram0_right : Option (Grid 12) := box30388_6_gram0_rightRows.map Grid.ofRows
private theorem box30388_6_gram0_right_eq : splitChild? row30388Orientation.signs box30388_6_gram0_run32 0 0 1 6 (8362015581320) true = box30388_6_gram0_right := by decide +kernel

private def box30388_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram0_left.bind (run row30388Orientation.signs 20 0xb1a6ba7661b4ba84b17474a371a37483ba7376a1a761b341a73171a6b8968796b196618486a16431))).map Grid.toRows)
private def box30388_6_gram1_run0 : Option (Grid 12) := box30388_6_gram1_run0Rows.map Grid.ofRows
private theorem box30388_6_gram1_run0_eq : (box30388_6_gram0_left.bind (run row30388Orientation.signs 20 0xb1a6ba7661b4ba84b17474a371a37483ba7376a1a761b341a73171a6b8968796b196618486a16431)) = box30388_6_gram1_run0 := by decide +kernel

private theorem box30388_6_gram1_run : box30388_6_gram0_left.bind (run row30388Orientation.signs 20 0xb1a6ba7661b4ba84b17474a371a37483ba7376a1a761b341a73171a6b8968796b196618486a16431) = box30388_6_gram1_run0 :=
  box30388_6_gram1_run0_eq

def box30388_6_gram1 : Tree 12 := .close 20 0xb1a6ba7661b4ba84b17474a371a37483ba7376a1a761b341a73171a6b8968796b196618486a16431
private theorem box30388_6_gram1_checked : box30388_6_gram1.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box30388_6_gram1_run (by decide +kernel)

private def box30388_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram0_right.bind (run row30388Orientation.signs 2 0x32709210))).map Grid.toRows)
private def box30388_6_gram2_run0 : Option (Grid 12) := box30388_6_gram2_run0Rows.map Grid.ofRows
private theorem box30388_6_gram2_run0_eq : (box30388_6_gram0_right.bind (run row30388Orientation.signs 2 0x32709210)) = box30388_6_gram2_run0 := by decide +kernel

private theorem box30388_6_gram2_run : box30388_6_gram0_right.bind (run row30388Orientation.signs 2 0x32709210) = box30388_6_gram2_run0 :=
  box30388_6_gram2_run0_eq

private def box30388_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram2_run0 0 0 0 11 (-53841226460293) false).map Grid.toRows)
private def box30388_6_gram2_left : Option (Grid 12) := box30388_6_gram2_leftRows.map Grid.ofRows
private theorem box30388_6_gram2_left_eq : splitChild? row30388Orientation.signs box30388_6_gram2_run0 0 0 0 11 (-53841226460293) false = box30388_6_gram2_left := by decide +kernel

private def box30388_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram2_run0 0 0 0 11 (-53841226460293) true).map Grid.toRows)
private def box30388_6_gram2_right : Option (Grid 12) := box30388_6_gram2_rightRows.map Grid.ofRows
private theorem box30388_6_gram2_right_eq : splitChild? row30388Orientation.signs box30388_6_gram2_run0 0 0 0 11 (-53841226460293) true = box30388_6_gram2_right := by decide +kernel

private theorem box30388_6_gram3_run : box30388_6_gram2_left.bind (run row30388Orientation.signs 0 0x0) = box30388_6_gram2_left :=
  run_from_zero row30388Orientation.signs 0 box30388_6_gram2_left

private def box30388_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram2_left 0 0 2 4 (-17595675269699) false).map Grid.toRows)
private def box30388_6_gram3_left : Option (Grid 12) := box30388_6_gram3_leftRows.map Grid.ofRows
private theorem box30388_6_gram3_left_eq : splitChild? row30388Orientation.signs box30388_6_gram2_left 0 0 2 4 (-17595675269699) false = box30388_6_gram3_left := by decide +kernel

private def box30388_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram2_left 0 0 2 4 (-17595675269699) true).map Grid.toRows)
private def box30388_6_gram3_right : Option (Grid 12) := box30388_6_gram3_rightRows.map Grid.ofRows
private theorem box30388_6_gram3_right_eq : splitChild? row30388Orientation.signs box30388_6_gram2_left 0 0 2 4 (-17595675269699) true = box30388_6_gram3_right := by decide +kernel

private def box30388_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram3_left.bind (run row30388Orientation.signs 11 0x874374b2749242b7b296928474838753538482545492))).map Grid.toRows)
private def box30388_6_gram4_run0 : Option (Grid 12) := box30388_6_gram4_run0Rows.map Grid.ofRows
private theorem box30388_6_gram4_run0_eq : (box30388_6_gram3_left.bind (run row30388Orientation.signs 11 0x874374b2749242b7b296928474838753538482545492)) = box30388_6_gram4_run0 := by decide +kernel

private theorem box30388_6_gram4_run : box30388_6_gram3_left.bind (run row30388Orientation.signs 11 0x874374b2749242b7b296928474838753538482545492) = box30388_6_gram4_run0 :=
  box30388_6_gram4_run0_eq

def box30388_6_gram4 : Tree 12 := .close 11 0x874374b2749242b7b296928474838753538482545492
private theorem box30388_6_gram4_checked : box30388_6_gram4.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30388_6_gram4_run (by decide +kernel)

private def box30388_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram3_right.bind (run row30388Orientation.signs 21 0xb174748387a371a3a783b8968796506286a160a1615270a321436592a7624231a2109210a24321433240))).map Grid.toRows)
private def box30388_6_gram5_run0 : Option (Grid 12) := box30388_6_gram5_run0Rows.map Grid.ofRows
private theorem box30388_6_gram5_run0_eq : (box30388_6_gram3_right.bind (run row30388Orientation.signs 21 0xb174748387a371a3a783b8968796506286a160a1615270a321436592a7624231a2109210a24321433240)) = box30388_6_gram5_run0 := by decide +kernel

private theorem box30388_6_gram5_run : box30388_6_gram3_right.bind (run row30388Orientation.signs 21 0xb174748387a371a3a783b8968796506286a160a1615270a321436592a7624231a2109210a24321433240) = box30388_6_gram5_run0 :=
  box30388_6_gram5_run0_eq

private def box30388_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram5_run0 0 0 8 11 (-49093518937604) false).map Grid.toRows)
private def box30388_6_gram5_left : Option (Grid 12) := box30388_6_gram5_leftRows.map Grid.ofRows
private theorem box30388_6_gram5_left_eq : splitChild? row30388Orientation.signs box30388_6_gram5_run0 0 0 8 11 (-49093518937604) false = box30388_6_gram5_left := by decide +kernel

private def box30388_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram5_run0 0 0 8 11 (-49093518937604) true).map Grid.toRows)
private def box30388_6_gram5_right : Option (Grid 12) := box30388_6_gram5_rightRows.map Grid.ofRows
private theorem box30388_6_gram5_right_eq : splitChild? row30388Orientation.signs box30388_6_gram5_run0 0 0 8 11 (-49093518937604) true = box30388_6_gram5_right := by decide +kernel

private def box30388_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram5_left.bind (run row30388Orientation.signs 31 0x408540a3a06250626052a21065b954b850b860a7b597a276a7b4b9a4ba849783b873a04370a14081ba71b051b341a7b087b0b87050b871b4b0a4ba84b184))).map Grid.toRows)
private def box30388_6_gram6_run0 : Option (Grid 12) := box30388_6_gram6_run0Rows.map Grid.ofRows
private theorem box30388_6_gram6_run0_eq : (box30388_6_gram5_left.bind (run row30388Orientation.signs 31 0x408540a3a06250626052a21065b954b850b860a7b597a276a7b4b9a4ba849783b873a04370a14081ba71b051b341a7b087b0b87050b871b4b0a4ba84b184)) = box30388_6_gram6_run0 := by decide +kernel

private theorem box30388_6_gram6_run : box30388_6_gram5_left.bind (run row30388Orientation.signs 31 0x408540a3a06250626052a21065b954b850b860a7b597a276a7b4b9a4ba849783b873a04370a14081ba71b051b341a7b087b0b87050b871b4b0a4ba84b184) = box30388_6_gram6_run0 :=
  box30388_6_gram6_run0_eq

def box30388_6_gram6 : Tree 12 := .close 31 0x408540a3a06250626052a21065b954b850b860a7b597a276a7b4b9a4ba849783b873a04370a14081ba71b051b341a7b087b0b87050b871b4b0a4ba84b184
private theorem box30388_6_gram6_checked : box30388_6_gram6.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30388_6_gram6_run (by decide +kernel)

private def box30388_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram5_right.bind (run row30388Orientation.signs 21 0x74b24231324042b7b2a67285ba84b87387438243214374b24231324042b7a2b6b2a6b3a4ba84ba81b180))).map Grid.toRows)
private def box30388_6_gram7_run0 : Option (Grid 12) := box30388_6_gram7_run0Rows.map Grid.ofRows
private theorem box30388_6_gram7_run0_eq : (box30388_6_gram5_right.bind (run row30388Orientation.signs 21 0x74b24231324042b7b2a67285ba84b87387438243214374b24231324042b7a2b6b2a6b3a4ba84ba81b180)) = box30388_6_gram7_run0 := by decide +kernel

private theorem box30388_6_gram7_run : box30388_6_gram5_right.bind (run row30388Orientation.signs 21 0x74b24231324042b7b2a67285ba84b87387438243214374b24231324042b7a2b6b2a6b3a4ba84ba81b180) = box30388_6_gram7_run0 :=
  box30388_6_gram7_run0_eq

def box30388_6_gram7 : Tree 12 := .close 21 0x74b24231324042b7b2a67285ba84b87387438243214374b24231324042b7a2b6b2a6b3a4ba84ba81b180
private theorem box30388_6_gram7_checked : box30388_6_gram7.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30388_6_gram7_run (by decide +kernel)

def box30388_6_gram5 : Tree 12 := .split 21 0xb174748387a371a3a783b8968796506286a160a1615270a321436592a7624231a2109210a24321433240 8 11 (-49093518937604) box30388_6_gram6 box30388_6_gram7
private theorem box30388_6_gram5_checked : box30388_6_gram5.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30388_6_gram5_run box30388_6_gram5_left_eq box30388_6_gram5_right_eq box30388_6_gram6_checked box30388_6_gram7_checked

def box30388_6_gram3 : Tree 12 := .split 0 0x0 2 4 (-17595675269699) box30388_6_gram4 box30388_6_gram5
private theorem box30388_6_gram3_checked : box30388_6_gram3.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30388_6_gram3_run box30388_6_gram3_left_eq box30388_6_gram3_right_eq box30388_6_gram4_checked box30388_6_gram5_checked

private def box30388_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram2_right.bind (run row30388Orientation.signs 4 0x7483873171b5b1a0))).map Grid.toRows)
private def box30388_6_gram8_run0 : Option (Grid 12) := box30388_6_gram8_run0Rows.map Grid.ofRows
private theorem box30388_6_gram8_run0_eq : (box30388_6_gram2_right.bind (run row30388Orientation.signs 4 0x7483873171b5b1a0)) = box30388_6_gram8_run0 := by decide +kernel

private theorem box30388_6_gram8_run : box30388_6_gram2_right.bind (run row30388Orientation.signs 4 0x7483873171b5b1a0) = box30388_6_gram8_run0 :=
  box30388_6_gram8_run0_eq

private def box30388_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram8_run0 0 0 2 4 (-18205590204095) false).map Grid.toRows)
private def box30388_6_gram8_left : Option (Grid 12) := box30388_6_gram8_leftRows.map Grid.ofRows
private theorem box30388_6_gram8_left_eq : splitChild? row30388Orientation.signs box30388_6_gram8_run0 0 0 2 4 (-18205590204095) false = box30388_6_gram8_left := by decide +kernel

private def box30388_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram8_run0 0 0 2 4 (-18205590204095) true).map Grid.toRows)
private def box30388_6_gram8_right : Option (Grid 12) := box30388_6_gram8_rightRows.map Grid.ofRows
private theorem box30388_6_gram8_right_eq : splitChild? row30388Orientation.signs box30388_6_gram8_run0 0 0 2 4 (-18205590204095) true = box30388_6_gram8_right := by decide +kernel

private def box30388_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram8_left.bind (run row30388Orientation.signs 8 0x8374874374b2749242b7b29692848254))).map Grid.toRows)
private def box30388_6_gram9_run0 : Option (Grid 12) := box30388_6_gram9_run0Rows.map Grid.ofRows
private theorem box30388_6_gram9_run0_eq : (box30388_6_gram8_left.bind (run row30388Orientation.signs 8 0x8374874374b2749242b7b29692848254)) = box30388_6_gram9_run0 := by decide +kernel

private theorem box30388_6_gram9_run : box30388_6_gram8_left.bind (run row30388Orientation.signs 8 0x8374874374b2749242b7b29692848254) = box30388_6_gram9_run0 :=
  box30388_6_gram9_run0_eq

def box30388_6_gram9 : Tree 12 := .close 8 0x8374874374b2749242b7b29692848254
private theorem box30388_6_gram9_checked : box30388_6_gram9.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30388_6_gram9_run (by decide +kernel)

private def box30388_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram8_right.bind (run row30388Orientation.signs 19 0xb174748387a371a3b8408796b054506286a160a1548361526592a762a2109210a24321433240))).map Grid.toRows)
private def box30388_6_gram10_run0 : Option (Grid 12) := box30388_6_gram10_run0Rows.map Grid.ofRows
private theorem box30388_6_gram10_run0_eq : (box30388_6_gram8_right.bind (run row30388Orientation.signs 19 0xb174748387a371a3b8408796b054506286a160a1548361526592a762a2109210a24321433240)) = box30388_6_gram10_run0 := by decide +kernel

private theorem box30388_6_gram10_run : box30388_6_gram8_right.bind (run row30388Orientation.signs 19 0xb174748387a371a3b8408796b054506286a160a1548361526592a762a2109210a24321433240) = box30388_6_gram10_run0 :=
  box30388_6_gram10_run0_eq

private def box30388_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram10_run0 0 0 8 11 (-50747605726045) false).map Grid.toRows)
private def box30388_6_gram10_left : Option (Grid 12) := box30388_6_gram10_leftRows.map Grid.ofRows
private theorem box30388_6_gram10_left_eq : splitChild? row30388Orientation.signs box30388_6_gram10_run0 0 0 8 11 (-50747605726045) false = box30388_6_gram10_left := by decide +kernel

private def box30388_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_6_gram10_run0 0 0 8 11 (-50747605726045) true).map Grid.toRows)
private def box30388_6_gram10_right : Option (Grid 12) := box30388_6_gram10_rightRows.map Grid.ofRows
private theorem box30388_6_gram10_right_eq : splitChild? row30388Orientation.signs box30388_6_gram10_run0 0 0 8 11 (-50747605726045) true = box30388_6_gram10_right := by decide +kernel

private def box30388_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram10_left.bind (run row30388Orientation.signs 14 0xb085b873506265b9b597b9a4b3a4ba84b084ba73b873b341b1a0ba80))).map Grid.toRows)
private def box30388_6_gram11_run0 : Option (Grid 12) := box30388_6_gram11_run0Rows.map Grid.ofRows
private theorem box30388_6_gram11_run0_eq : (box30388_6_gram10_left.bind (run row30388Orientation.signs 14 0xb085b873506265b9b597b9a4b3a4ba84b084ba73b873b341b1a0ba80)) = box30388_6_gram11_run0 := by decide +kernel

private theorem box30388_6_gram11_run : box30388_6_gram10_left.bind (run row30388Orientation.signs 14 0xb085b873506265b9b597b9a4b3a4ba84b084ba73b873b341b1a0ba80) = box30388_6_gram11_run0 :=
  box30388_6_gram11_run0_eq

def box30388_6_gram11 : Tree 12 := .close 14 0xb085b873506265b9b597b9a4b3a4ba84b084ba73b873b341b1a0ba80
private theorem box30388_6_gram11_checked : box30388_6_gram11.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30388_6_gram11_run (by decide +kernel)

private def box30388_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_6_gram10_right.bind (run row30388Orientation.signs 24 0xb2a6a276b2857285ba84a243b852b841423182b021b032402140b120421040b842b7b597b2a6b9a4ba84b184b084ba80))).map Grid.toRows)
private def box30388_6_gram12_run0 : Option (Grid 12) := box30388_6_gram12_run0Rows.map Grid.ofRows
private theorem box30388_6_gram12_run0_eq : (box30388_6_gram10_right.bind (run row30388Orientation.signs 24 0xb2a6a276b2857285ba84a243b852b841423182b021b032402140b120421040b842b7b597b2a6b9a4ba84b184b084ba80)) = box30388_6_gram12_run0 := by decide +kernel

private theorem box30388_6_gram12_run : box30388_6_gram10_right.bind (run row30388Orientation.signs 24 0xb2a6a276b2857285ba84a243b852b841423182b021b032402140b120421040b842b7b597b2a6b9a4ba84b184b084ba80) = box30388_6_gram12_run0 :=
  box30388_6_gram12_run0_eq

def box30388_6_gram12 : Tree 12 := .close 24 0xb2a6a276b2857285ba84a243b852b841423182b021b032402140b120421040b842b7b597b2a6b9a4ba84b184b084ba80
private theorem box30388_6_gram12_checked : box30388_6_gram12.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30388_6_gram12_run (by decide +kernel)

def box30388_6_gram10 : Tree 12 := .split 19 0xb174748387a371a3b8408796b054506286a160a1548361526592a762a2109210a24321433240 8 11 (-50747605726045) box30388_6_gram11 box30388_6_gram12
private theorem box30388_6_gram10_checked : box30388_6_gram10.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30388_6_gram10_run box30388_6_gram10_left_eq box30388_6_gram10_right_eq box30388_6_gram11_checked box30388_6_gram12_checked

def box30388_6_gram8 : Tree 12 := .split 4 0x7483873171b5b1a0 2 4 (-18205590204095) box30388_6_gram9 box30388_6_gram10
private theorem box30388_6_gram8_checked : box30388_6_gram8.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30388_6_gram8_run box30388_6_gram8_left_eq box30388_6_gram8_right_eq box30388_6_gram9_checked box30388_6_gram10_checked

def box30388_6_gram2 : Tree 12 := .split 2 0x32709210 0 11 (-53841226460293) box30388_6_gram3 box30388_6_gram8
private theorem box30388_6_gram2_checked : box30388_6_gram2.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30388_6_gram2_run box30388_6_gram2_left_eq box30388_6_gram2_right_eq box30388_6_gram3_checked box30388_6_gram8_checked

def box30388_6_gram0 : Tree 12 := .split 44 0x42952195a194918471a390a38143a0434081534131a0a04380434081421061a99276b394a1949184318440a3a09381439043804386b976b965b963a943a943a891a831a8b597b596a7957695b894a793a0839273b0724081 1 6 (8362015581320) box30388_6_gram1 box30388_6_gram2
private theorem box30388_6_gram0_checked : box30388_6_gram0.checkToFrom row30388Orientation.signs (fun _ => false) box30388_6_start = true :=
  Tree.checkToFrom_split_eq box30388_6_gram0_run box30388_6_gram0_left_eq box30388_6_gram0_right_eq box30388_6_gram1_checked box30388_6_gram2_checked

def box30388_6 : CoherenceTree 12 := .box box30388_6_gram0

theorem box30388_6_checked : box30388_6.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30388Pattern) (s := row30388Orientation.signs) (cuts := row30388Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30388_6_gram0)
    box30388_6_start_eq box30388_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
