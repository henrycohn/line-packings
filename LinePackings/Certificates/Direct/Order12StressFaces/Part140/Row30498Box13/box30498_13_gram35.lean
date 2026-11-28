module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram34_left.bind (run row30498Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30498_13_gram35_run0 : Option (Grid 12) := box30498_13_gram35_run0Rows.map Grid.ofRows
private theorem box30498_13_gram35_run0_eq : (box30498_13_gram34_left.bind (run row30498Orientation.signs 1 0xa072)) = box30498_13_gram35_run0 := by decide +kernel

private theorem box30498_13_gram35_run : box30498_13_gram34_left.bind (run row30498Orientation.signs 1 0xa072) = box30498_13_gram35_run0 :=
  box30498_13_gram35_run0_eq

private def box30498_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram35_run0 0 0 5 10 (79697591578851) false).map Grid.toRows)
private def box30498_13_gram35_left : Option (Grid 12) := box30498_13_gram35_leftRows.map Grid.ofRows
private theorem box30498_13_gram35_left_eq : splitChild? row30498Orientation.signs box30498_13_gram35_run0 0 0 5 10 (79697591578851) false = box30498_13_gram35_left := by decide +kernel

private def box30498_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram35_run0 0 0 5 10 (79697591578851) true).map Grid.toRows)
private def box30498_13_gram35_right : Option (Grid 12) := box30498_13_gram35_rightRows.map Grid.ofRows
private theorem box30498_13_gram35_right_eq : splitChild? row30498Orientation.signs box30498_13_gram35_run0 0 0 5 10 (79697591578851) true = box30498_13_gram35_right := by decide +kernel

private def box30498_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram35_left.bind (run row30498Orientation.signs 4 0x65a0a382a08250a8))).map Grid.toRows)
private def box30498_13_gram36_run0 : Option (Grid 12) := box30498_13_gram36_run0Rows.map Grid.ofRows
private theorem box30498_13_gram36_run0_eq : (box30498_13_gram35_left.bind (run row30498Orientation.signs 4 0x65a0a382a08250a8)) = box30498_13_gram36_run0 := by decide +kernel

private theorem box30498_13_gram36_run : box30498_13_gram35_left.bind (run row30498Orientation.signs 4 0x65a0a382a08250a8) = box30498_13_gram36_run0 :=
  box30498_13_gram36_run0_eq

private def box30498_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram36_run0 0 0 2 10 (-104269197212973) false).map Grid.toRows)
private def box30498_13_gram36_left : Option (Grid 12) := box30498_13_gram36_leftRows.map Grid.ofRows
private theorem box30498_13_gram36_left_eq : splitChild? row30498Orientation.signs box30498_13_gram36_run0 0 0 2 10 (-104269197212973) false = box30498_13_gram36_left := by decide +kernel

private def box30498_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram36_run0 0 0 2 10 (-104269197212973) true).map Grid.toRows)
private def box30498_13_gram36_right : Option (Grid 12) := box30498_13_gram36_rightRows.map Grid.ofRows
private theorem box30498_13_gram36_right_eq : splitChild? row30498Orientation.signs box30498_13_gram36_run0 0 0 2 10 (-104269197212973) true = box30498_13_gram36_right := by decide +kernel

private def box30498_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram36_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0))).map Grid.toRows)
private def box30498_13_gram37_run0 : Option (Grid 12) := box30498_13_gram37_run0Rows.map Grid.ofRows
private theorem box30498_13_gram37_run0_eq : (box30498_13_gram36_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0)) = box30498_13_gram37_run0 := by decide +kernel

private theorem box30498_13_gram37_run : box30498_13_gram36_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0) = box30498_13_gram37_run0 :=
  box30498_13_gram37_run0_eq

def box30498_13_gram37 : Tree 12 := .close 9 0x732032a7a382703232a032a7a382a07232a0
private theorem box30498_13_gram37_checked : box30498_13_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram37_run (by decide +kernel)

private def box30498_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram36_right.bind (run row30498Orientation.signs 7 0x7120215050a876a270a250a2a072))).map Grid.toRows)
private def box30498_13_gram38_run0 : Option (Grid 12) := box30498_13_gram38_run0Rows.map Grid.ofRows
private theorem box30498_13_gram38_run0_eq : (box30498_13_gram36_right.bind (run row30498Orientation.signs 7 0x7120215050a876a270a250a2a072)) = box30498_13_gram38_run0 := by decide +kernel

private theorem box30498_13_gram38_run : box30498_13_gram36_right.bind (run row30498Orientation.signs 7 0x7120215050a876a270a250a2a072) = box30498_13_gram38_run0 :=
  box30498_13_gram38_run0_eq

private def box30498_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram38_run0 0 0 5 10 (71028374999430) false).map Grid.toRows)
private def box30498_13_gram38_left : Option (Grid 12) := box30498_13_gram38_leftRows.map Grid.ofRows
private theorem box30498_13_gram38_left_eq : splitChild? row30498Orientation.signs box30498_13_gram38_run0 0 0 5 10 (71028374999430) false = box30498_13_gram38_left := by decide +kernel

private def box30498_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram38_run0 0 0 5 10 (71028374999430) true).map Grid.toRows)
private def box30498_13_gram38_right : Option (Grid 12) := box30498_13_gram38_rightRows.map Grid.ofRows
private theorem box30498_13_gram38_right_eq : splitChild? row30498Orientation.signs box30498_13_gram38_run0 0 0 5 10 (71028374999430) true = box30498_13_gram38_right := by decide +kernel

private def box30498_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram38_left.bind (run row30498Orientation.signs 32 0xa05454714051504154b7b49774a540a5b795b47595745471504195b754b7b49797a574a571a540a5b795a1b4b7949574a9545471b497549797a574a571a5b475b175a1b4a1947194a95454714051b497549774a5a975b475b17591755471712095b774a570a2a082ba62b76275625471215050a8b7a5b2a582a5b26565a2))).map Grid.toRows)
private def box30498_13_gram39_run0 : Option (Grid 12) := box30498_13_gram39_run0Rows.map Grid.ofRows
private theorem box30498_13_gram39_run0_eq : (box30498_13_gram38_left.bind (run row30498Orientation.signs 32 0xa05454714051504154b7b49774a540a5b795b47595745471504195b754b7b49797a574a571a540a5b795a1b4b7949574a9545471b497549797a574a571a5b475b175a1b4a1947194a95454714051b497549774a5a975b475b17591755471712095b774a570a2a082ba62b76275625471215050a8b7a5b2a582a5b26565a2)) = box30498_13_gram39_run0 := by decide +kernel

private def box30498_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram39_run0.bind (run row30498Orientation.signs 31 0xa05454714051504154b7b49774a540a5b795b47595745471504195b754b7b49797a574a571a540a5b795a1b4b7949574a9545471b497549797a574a571a5))).map Grid.toRows)
private def box30498_13_gram39_run32 : Option (Grid 12) := box30498_13_gram39_run32Rows.map Grid.ofRows
private theorem box30498_13_gram39_run32_eq : (box30498_13_gram39_run0.bind (run row30498Orientation.signs 31 0xa05454714051504154b7b49774a540a5b795b47595745471504195b754b7b49797a574a571a540a5b795a1b4b7949574a9545471b497549797a574a571a5)) = box30498_13_gram39_run32 := by decide +kernel

private theorem box30498_13_gram39_run : box30498_13_gram38_left.bind (run row30498Orientation.signs 63 0xa05454714051504154b7b49774a540a5b795b47595745471504195b754b7b49797a574a571a540a5b795a1b4b7949574a9545471b497549797a574a571a5b475b175a1b4a1947194a95454714051b497549774a5a975b475b17591755471712095b774a570a2a082ba62b76275625471215050a8b7a5b2a582a5b26565a2) = box30498_13_gram39_run32 :=
  run_from_eq row30498Orientation.signs 32 31 0xa05454714051504154b7b49774a540a5b795b47595745471504195b754b7b49797a574a571a540a5b795a1b4b7949574a9545471b497549797a574a571a5b475b175a1b4a1947194a95454714051b497549774a5a975b475b17591755471712095b774a570a2a082ba62b76275625471215050a8b7a5b2a582a5b26565a2 box30498_13_gram39_run0_eq (box30498_13_gram39_run32_eq)

def box30498_13_gram39 : Tree 12 := .close 63 0xa05454714051504154b7b49774a540a5b795b47595745471504195b754b7b49797a574a571a540a5b795a1b4b7949574a9545471b497549797a574a571a5b475b175a1b4a1947194a95454714051b497549774a5a975b475b17591755471712095b774a570a2a082ba62b76275625471215050a8b7a5b2a582a5b26565a2
private theorem box30498_13_gram39_checked : box30498_13_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram39_run (by decide +kernel)

private def box30498_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram38_right.bind (run row30498Orientation.signs 18 0xa382547132a0712095b770a2a082b7627562215050a832a7b7a5b2a582a5b26565a250a2))).map Grid.toRows)
private def box30498_13_gram40_run0 : Option (Grid 12) := box30498_13_gram40_run0Rows.map Grid.ofRows
private theorem box30498_13_gram40_run0_eq : (box30498_13_gram38_right.bind (run row30498Orientation.signs 18 0xa382547132a0712095b770a2a082b7627562215050a832a7b7a5b2a582a5b26565a250a2)) = box30498_13_gram40_run0 := by decide +kernel

private theorem box30498_13_gram40_run : box30498_13_gram38_right.bind (run row30498Orientation.signs 18 0xa382547132a0712095b770a2a082b7627562215050a832a7b7a5b2a582a5b26565a250a2) = box30498_13_gram40_run0 :=
  box30498_13_gram40_run0_eq

private def box30498_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram40_run0 0 0 2 10 (-98798703990784) false).map Grid.toRows)
private def box30498_13_gram40_left : Option (Grid 12) := box30498_13_gram40_leftRows.map Grid.ofRows
private theorem box30498_13_gram40_left_eq : splitChild? row30498Orientation.signs box30498_13_gram40_run0 0 0 2 10 (-98798703990784) false = box30498_13_gram40_left := by decide +kernel

private def box30498_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram40_run0 0 0 2 10 (-98798703990784) true).map Grid.toRows)
private def box30498_13_gram40_right : Option (Grid 12) := box30498_13_gram40_rightRows.map Grid.ofRows
private theorem box30498_13_gram40_right_eq : splitChild? row30498Orientation.signs box30498_13_gram40_run0 0 0 2 10 (-98798703990784) true = box30498_13_gram40_right := by decide +kernel

private def box30498_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram40_left.bind (run row30498Orientation.signs 32 0xa054547140515041712054b7b49740a674a571a521a5a1b4a194a95360826072ba62b762756254712150a320712053a850a895b754b791b732a7b49774a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a382a082a372a07232a0))).map Grid.toRows)
private def box30498_13_gram41_run0 : Option (Grid 12) := box30498_13_gram41_run0Rows.map Grid.ofRows
private theorem box30498_13_gram41_run0_eq : (box30498_13_gram40_left.bind (run row30498Orientation.signs 32 0xa054547140515041712054b7b49740a674a571a521a5a1b4a194a95360826072ba62b762756254712150a320712053a850a895b754b791b732a7b49774a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a382a082a372a07232a0)) = box30498_13_gram41_run0 := by decide +kernel

private def box30498_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram41_run0.bind (run row30498Orientation.signs 17 0xa054547140515041712054b7b49740a674a571a521a5a1b4a194a95360826072ba62))).map Grid.toRows)
private def box30498_13_gram41_run32 : Option (Grid 12) := box30498_13_gram41_run32Rows.map Grid.ofRows
private theorem box30498_13_gram41_run32_eq : (box30498_13_gram41_run0.bind (run row30498Orientation.signs 17 0xa054547140515041712054b7b49740a674a571a521a5a1b4a194a95360826072ba62)) = box30498_13_gram41_run32 := by decide +kernel

private theorem box30498_13_gram41_run : box30498_13_gram40_left.bind (run row30498Orientation.signs 49 0xa054547140515041712054b7b49740a674a571a521a5a1b4a194a95360826072ba62b762756254712150a320712053a850a895b754b791b732a7b49774a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a382a082a372a07232a0) = box30498_13_gram41_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0xa054547140515041712054b7b49740a674a571a521a5a1b4a194a95360826072ba62b762756254712150a320712053a850a895b754b791b732a7b49774a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a382a082a372a07232a0 box30498_13_gram41_run0_eq (box30498_13_gram41_run32_eq)

def box30498_13_gram41 : Tree 12 := .close 49 0xa054547140515041712054b7b49740a674a571a521a5a1b4a194a95360826072ba62b762756254712150a320712053a850a895b754b791b732a7b49774a5b2a521a5b4756475b175a175b765b26576a275a265a270a250a2a382a082a372a07232a0
private theorem box30498_13_gram41_checked : box30498_13_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram41_run (by decide +kernel)

private def box30498_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram40_right.bind (run row30498Orientation.signs 32 0x541040ba54b7b49750b674a5b7957495b47595a4b0a4a95454714051ba41b0415041712095b754b7b49740a674a571a5a9756475b175a175a1b471b4a19460826072ba62b7627562b052547140512150712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_13_gram42_run0 : Option (Grid 12) := box30498_13_gram42_run0Rows.map Grid.ofRows
private theorem box30498_13_gram42_run0_eq : (box30498_13_gram40_right.bind (run row30498Orientation.signs 32 0x541040ba54b7b49750b674a5b7957495b47595a4b0a4a95454714051ba41b0415041712095b754b7b49740a674a571a5a9756475b175a175a1b471b4a19460826072ba62b7627562b052547140512150712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a250a2a072)) = box30498_13_gram42_run0 := by decide +kernel

private def box30498_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram42_run0.bind (run row30498Orientation.signs 26 0x541040ba54b7b49750b674a5b7957495b47595a4b0a4a95454714051ba41b0415041712095b754b7b49740a674a571a5a9756475))).map Grid.toRows)
private def box30498_13_gram42_run32 : Option (Grid 12) := box30498_13_gram42_run32Rows.map Grid.ofRows
private theorem box30498_13_gram42_run32_eq : (box30498_13_gram42_run0.bind (run row30498Orientation.signs 26 0x541040ba54b7b49750b674a5b7957495b47595a4b0a4a95454714051ba41b0415041712095b754b7b49740a674a571a5a9756475)) = box30498_13_gram42_run32 := by decide +kernel

private theorem box30498_13_gram42_run : box30498_13_gram40_right.bind (run row30498Orientation.signs 58 0x541040ba54b7b49750b674a5b7957495b47595a4b0a4a95454714051ba41b0415041712095b754b7b49740a674a571a5a9756475b175a175a1b471b4a19460826072ba62b7627562b052547140512150712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a250a2a072) = box30498_13_gram42_run32 :=
  run_from_eq row30498Orientation.signs 32 26 0x541040ba54b7b49750b674a5b7957495b47595a4b0a4a95454714051ba41b0415041712095b754b7b49740a674a571a5a9756475b175a175a1b471b4a19460826072ba62b7627562b052547140512150712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a250a2a072 box30498_13_gram42_run0_eq (box30498_13_gram42_run32_eq)

def box30498_13_gram42 : Tree 12 := .close 58 0x541040ba54b7b49750b674a5b7957495b47595a4b0a4a95454714051ba41b0415041712095b754b7b49740a674a571a5a9756475b175a175a1b471b4a19460826072ba62b7627562b052547140512150712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a250a2a072
private theorem box30498_13_gram42_checked : box30498_13_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram42_run (by decide +kernel)

def box30498_13_gram40 : Tree 12 := .split 18 0xa382547132a0712095b770a2a082b7627562215050a832a7b7a5b2a582a5b26565a250a2 2 10 (-98798703990784) box30498_13_gram41 box30498_13_gram42
private theorem box30498_13_gram40_checked : box30498_13_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram40_run box30498_13_gram40_left_eq box30498_13_gram40_right_eq box30498_13_gram41_checked box30498_13_gram42_checked

def box30498_13_gram38 : Tree 12 := .split 7 0x7120215050a876a270a250a2a072 5 10 (71028374999430) box30498_13_gram39 box30498_13_gram40
private theorem box30498_13_gram38_checked : box30498_13_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram38_run box30498_13_gram38_left_eq box30498_13_gram38_right_eq box30498_13_gram39_checked box30498_13_gram40_checked

def box30498_13_gram36 : Tree 12 := .split 4 0x65a0a382a08250a8 2 10 (-104269197212973) box30498_13_gram37 box30498_13_gram38
private theorem box30498_13_gram36_checked : box30498_13_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram36_run box30498_13_gram36_left_eq box30498_13_gram36_right_eq box30498_13_gram37_checked box30498_13_gram38_checked

private def box30498_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram35_right.bind (run row30498Orientation.signs 1 0xa382))).map Grid.toRows)
private def box30498_13_gram43_run0 : Option (Grid 12) := box30498_13_gram43_run0Rows.map Grid.ofRows
private theorem box30498_13_gram43_run0_eq : (box30498_13_gram35_right.bind (run row30498Orientation.signs 1 0xa382)) = box30498_13_gram43_run0 := by decide +kernel

private theorem box30498_13_gram43_run : box30498_13_gram35_right.bind (run row30498Orientation.signs 1 0xa382) = box30498_13_gram43_run0 :=
  box30498_13_gram43_run0_eq

private def box30498_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram43_run0 0 0 2 10 (-104269197212973) false).map Grid.toRows)
private def box30498_13_gram43_left : Option (Grid 12) := box30498_13_gram43_leftRows.map Grid.ofRows
private theorem box30498_13_gram43_left_eq : splitChild? row30498Orientation.signs box30498_13_gram43_run0 0 0 2 10 (-104269197212973) false = box30498_13_gram43_left := by decide +kernel

private def box30498_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram43_run0 0 0 2 10 (-104269197212973) true).map Grid.toRows)
private def box30498_13_gram43_right : Option (Grid 12) := box30498_13_gram43_rightRows.map Grid.ofRows
private theorem box30498_13_gram43_right_eq : splitChild? row30498Orientation.signs box30498_13_gram43_run0 0 0 2 10 (-104269197212973) true = box30498_13_gram43_right := by decide +kernel

private def box30498_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram43_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0))).map Grid.toRows)
private def box30498_13_gram44_run0 : Option (Grid 12) := box30498_13_gram44_run0Rows.map Grid.ofRows
private theorem box30498_13_gram44_run0_eq : (box30498_13_gram43_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0)) = box30498_13_gram44_run0 := by decide +kernel

private theorem box30498_13_gram44_run : box30498_13_gram43_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0) = box30498_13_gram44_run0 :=
  box30498_13_gram44_run0_eq

def box30498_13_gram44 : Tree 12 := .close 9 0x732032a7a382703232a032a7a382a07232a0
private theorem box30498_13_gram44_checked : box30498_13_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram44_run (by decide +kernel)

private def box30498_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram43_right.bind (run row30498Orientation.signs 7 0x70a2a0826072876250a876a2a072))).map Grid.toRows)
private def box30498_13_gram45_run0 : Option (Grid 12) := box30498_13_gram45_run0Rows.map Grid.ofRows
private theorem box30498_13_gram45_run0_eq : (box30498_13_gram43_right.bind (run row30498Orientation.signs 7 0x70a2a0826072876250a876a2a072)) = box30498_13_gram45_run0 := by decide +kernel

private theorem box30498_13_gram45_run : box30498_13_gram43_right.bind (run row30498Orientation.signs 7 0x70a2a0826072876250a876a2a072) = box30498_13_gram45_run0 :=
  box30498_13_gram45_run0_eq

private def box30498_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram45_run0 0 0 5 10 (88366808158271) false).map Grid.toRows)
private def box30498_13_gram45_left : Option (Grid 12) := box30498_13_gram45_leftRows.map Grid.ofRows
private theorem box30498_13_gram45_left_eq : splitChild? row30498Orientation.signs box30498_13_gram45_run0 0 0 5 10 (88366808158271) false = box30498_13_gram45_left := by decide +kernel

private def box30498_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram45_run0 0 0 5 10 (88366808158271) true).map Grid.toRows)
private def box30498_13_gram45_right : Option (Grid 12) := box30498_13_gram45_rightRows.map Grid.ofRows
private theorem box30498_13_gram45_right_eq : splitChild? row30498Orientation.signs box30498_13_gram45_run0 0 0 5 10 (88366808158271) true = box30498_13_gram45_right := by decide +kernel

private def box30498_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram45_left.bind (run row30498Orientation.signs 14 0x6475a382547132a07120215050a8b7a5b2a575a265a2a38265a032a0))).map Grid.toRows)
private def box30498_13_gram46_run0 : Option (Grid 12) := box30498_13_gram46_run0Rows.map Grid.ofRows
private theorem box30498_13_gram46_run0_eq : (box30498_13_gram45_left.bind (run row30498Orientation.signs 14 0x6475a382547132a07120215050a8b7a5b2a575a265a2a38265a032a0)) = box30498_13_gram46_run0 := by decide +kernel

private theorem box30498_13_gram46_run : box30498_13_gram45_left.bind (run row30498Orientation.signs 14 0x6475a382547132a07120215050a8b7a5b2a575a265a2a38265a032a0) = box30498_13_gram46_run0 :=
  box30498_13_gram46_run0_eq

private def box30498_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram46_run0 0 0 2 10 (-98798703990784) false).map Grid.toRows)
private def box30498_13_gram46_left : Option (Grid 12) := box30498_13_gram46_leftRows.map Grid.ofRows
private theorem box30498_13_gram46_left_eq : splitChild? row30498Orientation.signs box30498_13_gram46_run0 0 0 2 10 (-98798703990784) false = box30498_13_gram46_left := by decide +kernel

private def box30498_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram46_run0 0 0 2 10 (-98798703990784) true).map Grid.toRows)
private def box30498_13_gram46_right : Option (Grid 12) := box30498_13_gram46_rightRows.map Grid.ofRows
private theorem box30498_13_gram46_right_eq : splitChild? row30498Orientation.signs box30498_13_gram46_run0 0 0 2 10 (-98798703990784) true = box30498_13_gram46_right := by decide +kernel

private def box30498_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram46_left.bind (run row30498Orientation.signs 29 0xa594a953a382547132a0a320712053a895b732a7a382b7627562703232a02150a32050a832a7b2a5b26576a265a250a2a382a082a07282a032a0))).map Grid.toRows)
private def box30498_13_gram47_run0 : Option (Grid 12) := box30498_13_gram47_run0Rows.map Grid.ofRows
private theorem box30498_13_gram47_run0_eq : (box30498_13_gram46_left.bind (run row30498Orientation.signs 29 0xa594a953a382547132a0a320712053a895b732a7a382b7627562703232a02150a32050a832a7b2a5b26576a265a250a2a382a082a07282a032a0)) = box30498_13_gram47_run0 := by decide +kernel

private theorem box30498_13_gram47_run : box30498_13_gram46_left.bind (run row30498Orientation.signs 29 0xa594a953a382547132a0a320712053a895b732a7a382b7627562703232a02150a32050a832a7b2a5b26576a265a250a2a382a082a07282a032a0) = box30498_13_gram47_run0 :=
  box30498_13_gram47_run0_eq

def box30498_13_gram47 : Tree 12 := .close 29 0xa594a953a382547132a0a320712053a895b732a7a382b7627562703232a02150a32050a832a7b2a5b26576a265a250a2a382a082a07282a032a0
private theorem box30498_13_gram47_checked : box30498_13_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram47_run (by decide +kernel)

private def box30498_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram46_right.bind (run row30498Orientation.signs 32 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063a382638232a063a75497a975a1759175a38232a0a320712095b732a7b49770a2a382a08260826072b762756232a0215050a842a682a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_13_gram48_run0 : Option (Grid 12) := box30498_13_gram48_run0Rows.map Grid.ofRows
private theorem box30498_13_gram48_run0_eq : (box30498_13_gram46_right.bind (run row30498Orientation.signs 32 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063a382638232a063a75497a975a1759175a38232a0a320712095b732a7b49770a2a382a08260826072b762756232a0215050a842a682a5b26576a265a250a2a072)) = box30498_13_gram48_run0 := by decide +kernel

private def box30498_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram48_run0.bind (run row30498Orientation.signs 32 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063))).map Grid.toRows)
private def box30498_13_gram48_run32 : Option (Grid 12) := box30498_13_gram48_run32Rows.map Grid.ofRows
private theorem box30498_13_gram48_run32_eq : (box30498_13_gram48_run0.bind (run row30498Orientation.signs 32 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063)) = box30498_13_gram48_run32 := by decide +kernel

private def box30498_13_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram48_run32.bind (run row30498Orientation.signs 1 0x71a5))).map Grid.toRows)
private def box30498_13_gram48_run64 : Option (Grid 12) := box30498_13_gram48_run64Rows.map Grid.ofRows
private theorem box30498_13_gram48_run64_eq : (box30498_13_gram48_run32.bind (run row30498Orientation.signs 1 0x71a5)) = box30498_13_gram48_run64 := by decide +kernel

private theorem box30498_13_gram48_run : box30498_13_gram46_right.bind (run row30498Orientation.signs 65 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063a382638232a063a75497a975a1759175a38232a0a320712095b732a7b49770a2a382a08260826072b762756232a0215050a842a682a5b26576a265a250a2a072) = box30498_13_gram48_run64 :=
  run_from_eq row30498Orientation.signs 32 33 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063a382638232a063a75497a975a1759175a38232a0a320712095b732a7b49770a2a382a08260826072b762756232a0215050a842a682a5b26576a265a250a2a072 box30498_13_gram48_run0_eq (run_from_eq row30498Orientation.signs 32 1 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063 box30498_13_gram48_run32_eq (box30498_13_gram48_run64_eq))

private def box30498_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram48_run64 0 0 5 10 (84032199868561) false).map Grid.toRows)
private def box30498_13_gram48_left : Option (Grid 12) := box30498_13_gram48_leftRows.map Grid.ofRows
private theorem box30498_13_gram48_left_eq : splitChild? row30498Orientation.signs box30498_13_gram48_run64 0 0 5 10 (84032199868561) false = box30498_13_gram48_left := by decide +kernel

private def box30498_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram48_run64 0 0 5 10 (84032199868561) true).map Grid.toRows)
private def box30498_13_gram48_right : Option (Grid 12) := box30498_13_gram48_rightRows.map Grid.ofRows
private theorem box30498_13_gram48_right_eq : splitChild? row30498Orientation.signs box30498_13_gram48_run64 0 0 5 10 (84032199868561) true = box30498_13_gram48_right := by decide +kernel

private def box30498_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram48_left.bind (run row30498Orientation.signs 32 0x917697b596b576b571a5b79596756175a1b461a4a194957491749783b762984274b1b4715471712092ba95b791b792a7b49797a587a584a574a592a582a542a571a521a5a975b175a175b765b265a95475a265a254717120))).map Grid.toRows)
private def box30498_13_gram49_run0 : Option (Grid 12) := box30498_13_gram49_run0Rows.map Grid.ofRows
private theorem box30498_13_gram49_run0_eq : (box30498_13_gram48_left.bind (run row30498Orientation.signs 32 0x917697b596b576b571a5b79596756175a1b461a4a194957491749783b762984274b1b4715471712092ba95b791b792a7b49797a587a584a574a592a582a542a571a521a5a975b175a175b765b265a95475a265a254717120)) = box30498_13_gram49_run0 := by decide +kernel

private def box30498_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram49_run0.bind (run row30498Orientation.signs 12 0x917697b596b576b571a5b79596756175a1b461a4a1949574))).map Grid.toRows)
private def box30498_13_gram49_run32 : Option (Grid 12) := box30498_13_gram49_run32Rows.map Grid.ofRows
private theorem box30498_13_gram49_run32_eq : (box30498_13_gram49_run0.bind (run row30498Orientation.signs 12 0x917697b596b576b571a5b79596756175a1b461a4a1949574)) = box30498_13_gram49_run32 := by decide +kernel

private theorem box30498_13_gram49_run : box30498_13_gram48_left.bind (run row30498Orientation.signs 44 0x917697b596b576b571a5b79596756175a1b461a4a194957491749783b762984274b1b4715471712092ba95b791b792a7b49797a587a584a574a592a582a542a571a521a5a975b175a175b765b265a95475a265a254717120) = box30498_13_gram49_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x917697b596b576b571a5b79596756175a1b461a4a194957491749783b762984274b1b4715471712092ba95b791b792a7b49797a587a584a574a592a582a542a571a521a5a975b175a175b765b265a95475a265a254717120 box30498_13_gram49_run0_eq (box30498_13_gram49_run32_eq)

def box30498_13_gram49 : Tree 12 := .close 44 0x917697b596b576b571a5b79596756175a1b461a4a194957491749783b762984274b1b4715471712092ba95b791b792a7b49797a587a584a574a592a582a542a571a521a5a975b175a175b765b265a95475a265a254717120
private theorem box30498_13_gram49_checked : box30498_13_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram49_run (by decide +kernel)

private def box30498_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram48_right.bind (run row30498Orientation.signs 32 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320712092ba53a895b792a732a7b4975497b7a587a584a574a5b2a592a582a542a571a521a5a975b175a175b765b265a95475a265a254a2a382547132a0ba607120))).map Grid.toRows)
private def box30498_13_gram50_run0 : Option (Grid 12) := box30498_13_gram50_run0Rows.map Grid.ofRows
private theorem box30498_13_gram50_run0_eq : (box30498_13_gram48_right.bind (run row30498Orientation.signs 32 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320712092ba53a895b792a732a7b4975497b7a587a584a574a5b2a592a582a542a571a521a5a975b175a175b765b265a95475a265a254a2a382547132a0ba607120)) = box30498_13_gram50_run0 := by decide +kernel

private def box30498_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram50_run0.bind (run row30498Orientation.signs 32 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320))).map Grid.toRows)
private def box30498_13_gram50_run32 : Option (Grid 12) := box30498_13_gram50_run32Rows.map Grid.ofRows
private theorem box30498_13_gram50_run32_eq : (box30498_13_gram50_run0.bind (run row30498Orientation.signs 32 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320)) = box30498_13_gram50_run32 := by decide +kernel

private def box30498_13_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram50_run32.bind (run row30498Orientation.signs 5 0x7431316074ba43b971b9))).map Grid.toRows)
private def box30498_13_gram50_run64 : Option (Grid 12) := box30498_13_gram50_run64Rows.map Grid.ofRows
private theorem box30498_13_gram50_run64_eq : (box30498_13_gram50_run32.bind (run row30498Orientation.signs 5 0x7431316074ba43b971b9)) = box30498_13_gram50_run64 := by decide +kernel

private theorem box30498_13_gram50_run : box30498_13_gram48_right.bind (run row30498Orientation.signs 69 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320712092ba53a895b792a732a7b4975497b7a587a584a574a5b2a592a582a542a571a521a5a975b175a175b765b265a95475a265a254a2a382547132a0ba607120) = box30498_13_gram50_run64 :=
  run_from_eq row30498Orientation.signs 32 37 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320712092ba53a895b792a732a7b4975497b7a587a584a574a5b2a592a582a542a571a521a5a975b175a175b765b265a95475a265a254a2a382547132a0ba607120 box30498_13_gram50_run0_eq (run_from_eq row30498Orientation.signs 32 5 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320 box30498_13_gram50_run32_eq (box30498_13_gram50_run64_eq))

def box30498_13_gram50 : Tree 12 := .close 69 0x7431316074ba43b971b961b931b991b7b3a763a7ba97b497318696b597a574a581a571a5b795a3959675b475b1756175a1b461a4b79495749174a95497836082b7629842b4715471a320712092ba53a895b792a732a7b4975497b7a587a584a574a5b2a592a582a542a571a521a5a975b175a175b765b265a95475a265a254a2a382547132a0ba607120
private theorem box30498_13_gram50_checked : box30498_13_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram50_run (by decide +kernel)

def box30498_13_gram48 : Tree 12 := .split 65 0x71a521a5a1b470a2a082b052ba60215050a8b1758063712063a721a5b475a194917570a2a3826382a0826082b052547132a02150a320712050a832a721a5a1948063a382638232a063a75497a975a1759175a38232a0a320712095b732a7b49770a2a382a08260826072b762756232a0215050a842a682a5b26576a265a250a2a072 5 10 (84032199868561) box30498_13_gram49 box30498_13_gram50
private theorem box30498_13_gram48_checked : box30498_13_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram48_run box30498_13_gram48_left_eq box30498_13_gram48_right_eq box30498_13_gram49_checked box30498_13_gram50_checked

def box30498_13_gram46 : Tree 12 := .split 14 0x6475a382547132a07120215050a8b7a5b2a575a265a2a38265a032a0 2 10 (-98798703990784) box30498_13_gram47 box30498_13_gram48
private theorem box30498_13_gram46_checked : box30498_13_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram46_run box30498_13_gram46_left_eq box30498_13_gram46_right_eq box30498_13_gram47_checked box30498_13_gram48_checked

private def box30498_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram45_right.bind (run row30498Orientation.signs 32 0x215032a7a382b0524051504132a040a664a254a2a082608282a042a642a56475547171b07120a382b762b05265a032a0215050a8b7a5b2a5a97550a2a38232a0))).map Grid.toRows)
private def box30498_13_gram51_run0 : Option (Grid 12) := box30498_13_gram51_run0Rows.map Grid.ofRows
private theorem box30498_13_gram51_run0_eq : (box30498_13_gram45_right.bind (run row30498Orientation.signs 32 0x215032a7a382b0524051504132a040a664a254a2a082608282a042a642a56475547171b07120a382b762b05265a032a0215050a8b7a5b2a5a97550a2a38232a0)) = box30498_13_gram51_run0 := by decide +kernel

private theorem box30498_13_gram51_run : box30498_13_gram45_right.bind (run row30498Orientation.signs 32 0x215032a7a382b0524051504132a040a664a254a2a082608282a042a642a56475547171b07120a382b762b05265a032a0215050a8b7a5b2a5a97550a2a38232a0) = box30498_13_gram51_run0 :=
  box30498_13_gram51_run0_eq

private def box30498_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram51_run0 0 0 2 10 (-98798703990784) false).map Grid.toRows)
private def box30498_13_gram51_left : Option (Grid 12) := box30498_13_gram51_leftRows.map Grid.ofRows
private theorem box30498_13_gram51_left_eq : splitChild? row30498Orientation.signs box30498_13_gram51_run0 0 0 2 10 (-98798703990784) false = box30498_13_gram51_left := by decide +kernel

private def box30498_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram51_run0 0 0 2 10 (-98798703990784) true).map Grid.toRows)
private def box30498_13_gram51_right : Option (Grid 12) := box30498_13_gram51_rightRows.map Grid.ofRows
private theorem box30498_13_gram51_right_eq : splitChild? row30498Orientation.signs box30498_13_gram51_run0 0 0 2 10 (-98798703990784) true = box30498_13_gram51_right := by decide +kernel

private def box30498_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram51_left.bind (run row30498Orientation.signs 3 0x504154a250a2))).map Grid.toRows)
private def box30498_13_gram52_run0 : Option (Grid 12) := box30498_13_gram52_run0Rows.map Grid.ofRows
private theorem box30498_13_gram52_run0_eq : (box30498_13_gram51_left.bind (run row30498Orientation.signs 3 0x504154a250a2)) = box30498_13_gram52_run0 := by decide +kernel

private theorem box30498_13_gram52_run : box30498_13_gram51_left.bind (run row30498Orientation.signs 3 0x504154a250a2) = box30498_13_gram52_run0 :=
  box30498_13_gram52_run0_eq

def box30498_13_gram52 : Tree 12 := .close 3 0x504154a250a2
private theorem box30498_13_gram52_checked : box30498_13_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram52_run (by decide +kernel)

private def box30498_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram51_right.bind (run row30498Orientation.signs 32 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b175807387a254a270a2a382a08260826072b762b0524051504171b064a082a032a021502140a320712042a640a6b175807387a276a275a265a264a254a270a250a2a072))).map Grid.toRows)
private def box30498_13_gram53_run0 : Option (Grid 12) := box30498_13_gram53_run0Rows.map Grid.ofRows
private theorem box30498_13_gram53_run0_eq : (box30498_13_gram51_right.bind (run row30498Orientation.signs 32 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b175807387a254a270a2a382a08260826072b762b0524051504171b064a082a032a021502140a320712042a640a6b175807387a276a275a265a264a254a270a250a2a072)) = box30498_13_gram53_run0 := by decide +kernel

private def box30498_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram53_run0.bind (run row30498Orientation.signs 32 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b1758073))).map Grid.toRows)
private def box30498_13_gram53_run32 : Option (Grid 12) := box30498_13_gram53_run32Rows.map Grid.ofRows
private theorem box30498_13_gram53_run32_eq : (box30498_13_gram53_run0.bind (run row30498Orientation.signs 32 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b1758073)) = box30498_13_gram53_run32 := by decide +kernel

private def box30498_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram53_run32.bind (run row30498Orientation.signs 32 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b1757165))).map Grid.toRows)
private def box30498_13_gram53_run64 : Option (Grid 12) := box30498_13_gram53_run64Rows.map Grid.ofRows
private theorem box30498_13_gram53_run64_eq : (box30498_13_gram53_run32.bind (run row30498Orientation.signs 32 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b1757165)) = box30498_13_gram53_run64 := by decide +kernel

private def box30498_13_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram53_run64.bind (run row30498Orientation.signs 8 0xb391b371b741312071b931b991b732a7))).map Grid.toRows)
private def box30498_13_gram53_run96 : Option (Grid 12) := box30498_13_gram53_run96Rows.map Grid.ofRows
private theorem box30498_13_gram53_run96_eq : (box30498_13_gram53_run64.bind (run row30498Orientation.signs 8 0xb391b371b741312071b931b991b732a7)) = box30498_13_gram53_run96 := by decide +kernel

private theorem box30498_13_gram53_run : box30498_13_gram51_right.bind (run row30498Orientation.signs 104 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b175807387a254a270a2a382a08260826072b762b0524051504171b064a082a032a021502140a320712042a640a6b175807387a276a275a265a264a254a270a250a2a072) = box30498_13_gram53_run96 :=
  run_from_eq row30498Orientation.signs 32 72 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b175807387a254a270a2a382a08260826072b762b0524051504171b064a082a032a021502140a320712042a640a6b175807387a276a275a265a264a254a270a250a2a072 box30498_13_gram53_run0_eq (run_from_eq row30498Orientation.signs 32 40 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b1758073 box30498_13_gram53_run32_eq (run_from_eq row30498Orientation.signs 32 8 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b1757165 box30498_13_gram53_run64_eq (box30498_13_gram53_run96_eq)))

def box30498_13_gram53 : Tree 12 := .close 104 0xb391b371b741312071b931b991b732a7b497b17591747154978387a274a29842b761b36184a0b3a082a042a032a061502150314074307120541092ba43b9b3a763a792a740a684a543a5b475b175716561a4a9549254a1548073806387a274a2a3826382a0826052547140515041a1b064a082a042a032a0ba6021502140a320712053a895b763a732a740a6b175807387a254a270a2a382a08260826072b762b0524051504171b064a082a032a021502140a320712042a640a6b175807387a276a275a265a264a254a270a250a2a072
private theorem box30498_13_gram53_checked : box30498_13_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram53_run (by decide +kernel)

def box30498_13_gram51 : Tree 12 := .split 32 0x215032a7a382b0524051504132a040a664a254a2a082608282a042a642a56475547171b07120a382b762b05265a032a0215050a8b7a5b2a5a97550a2a38232a0 2 10 (-98798703990784) box30498_13_gram52 box30498_13_gram53
private theorem box30498_13_gram51_checked : box30498_13_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram51_run box30498_13_gram51_left_eq box30498_13_gram51_right_eq box30498_13_gram52_checked box30498_13_gram53_checked

def box30498_13_gram45 : Tree 12 := .split 7 0x70a2a0826072876250a876a2a072 5 10 (88366808158271) box30498_13_gram46 box30498_13_gram51
private theorem box30498_13_gram45_checked : box30498_13_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram45_run box30498_13_gram45_left_eq box30498_13_gram45_right_eq box30498_13_gram46_checked box30498_13_gram51_checked

def box30498_13_gram43 : Tree 12 := .split 1 0xa382 2 10 (-104269197212973) box30498_13_gram44 box30498_13_gram45
private theorem box30498_13_gram43_checked : box30498_13_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram43_run box30498_13_gram43_left_eq box30498_13_gram43_right_eq box30498_13_gram44_checked box30498_13_gram45_checked

def box30498_13_gram35 : Tree 12 := .split 1 0xa072 5 10 (79697591578851) box30498_13_gram36 box30498_13_gram43
theorem box30498_13_gram35_checked : box30498_13_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram35_run box30498_13_gram35_left_eq box30498_13_gram35_right_eq box30498_13_gram36_checked box30498_13_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
