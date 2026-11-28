module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1762_run : box17503_10_gram1761_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1761_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1761_left

private def box17503_10_gram1762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1761_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1762_left : Option (Grid 11) := box17503_10_gram1762_leftRows.map Grid.ofRows
private theorem box17503_10_gram1762_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1761_left 0 0 1 8 (126034387028458) false = box17503_10_gram1762_left := by decide +kernel

private def box17503_10_gram1762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1761_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1762_right : Option (Grid 11) := box17503_10_gram1762_rightRows.map Grid.ofRows
private theorem box17503_10_gram1762_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1761_left 0 0 1 8 (126034387028458) true = box17503_10_gram1762_right := by decide +kernel

private def box17503_10_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1762_left.bind (run row17503Orientation.signs 8 0xa285904182a0a285918482a0a285408184a082a0a28582a0a08140818031))).map Grid.toRows)
private def box17503_10_gram1763_run0 : Option (Grid 11) := box17503_10_gram1763_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1763_run0_eq : (box17503_10_gram1762_left.bind (run row17503Orientation.signs 8 0xa285904182a0a285918482a0a285408184a082a0a28582a0a08140818031)) = box17503_10_gram1763_run0 := by decide +kernel

private def box17503_10_gram1763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1763_run0.bind (run row17503Orientation.signs 7 0xa285904182a0a285918482a0a285))).map Grid.toRows)
private def box17503_10_gram1763_run8 : Option (Grid 11) := box17503_10_gram1763_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1763_run8_eq : (box17503_10_gram1763_run0.bind (run row17503Orientation.signs 7 0xa285904182a0a285918482a0a285)) = box17503_10_gram1763_run8 := by decide +kernel

private theorem box17503_10_gram1763_run : box17503_10_gram1762_left.bind (run row17503Orientation.signs 15 0xa285904182a0a285918482a0a285408184a082a0a28582a0a08140818031) = box17503_10_gram1763_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa285904182a0a285918482a0a285408184a082a0a28582a0a08140818031 box17503_10_gram1763_run0_eq (box17503_10_gram1763_run8_eq)

private def box17503_10_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1763_run8 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1763_left : Option (Grid 11) := box17503_10_gram1763_leftRows.map Grid.ofRows
private theorem box17503_10_gram1763_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1763_run8 0 0 1 10 (186420925855643) false = box17503_10_gram1763_left := by decide +kernel

private def box17503_10_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1763_run8 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1763_right : Option (Grid 11) := box17503_10_gram1763_rightRows.map Grid.ofRows
private theorem box17503_10_gram1763_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1763_run8 0 0 1 10 (186420925855643) true = box17503_10_gram1763_right := by decide +kernel

private def box17503_10_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1763_left.bind (run row17503Orientation.signs 8 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580431050a850a49184908484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1764_run0 : Option (Grid 11) := box17503_10_gram1764_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1764_run0_eq : (box17503_10_gram1763_left.bind (run row17503Orientation.signs 8 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580431050a850a49184908484a140a1a081)) = box17503_10_gram1764_run0 := by decide +kernel

private def box17503_10_gram1764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1764_run0.bind (run row17503Orientation.signs 8 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580))).map Grid.toRows)
private def box17503_10_gram1764_run8 : Option (Grid 11) := box17503_10_gram1764_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1764_run8_eq : (box17503_10_gram1764_run0.bind (run row17503Orientation.signs 8 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580)) = box17503_10_gram1764_run8 := by decide +kernel

private def box17503_10_gram1764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1764_run8.bind (run row17503Orientation.signs 8 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285))).map Grid.toRows)
private def box17503_10_gram1764_run16 : Option (Grid 11) := box17503_10_gram1764_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1764_run16_eq : (box17503_10_gram1764_run8.bind (run row17503Orientation.signs 8 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285)) = box17503_10_gram1764_run16 := by decide +kernel

private def box17503_10_gram1764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1764_run16.bind (run row17503Orientation.signs 8 0x843084104310409890529580924395829381))).map Grid.toRows)
private def box17503_10_gram1764_run24 : Option (Grid 11) := box17503_10_gram1764_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1764_run24_eq : (box17503_10_gram1764_run16.bind (run row17503Orientation.signs 8 0x843084104310409890529580924395829381)) = box17503_10_gram1764_run24 := by decide +kernel

private def box17503_10_gram1764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1764_run24.bind (run row17503Orientation.signs 1 0x8430))).map Grid.toRows)
private def box17503_10_gram1764_run32 : Option (Grid 11) := box17503_10_gram1764_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1764_run32_eq : (box17503_10_gram1764_run24.bind (run row17503Orientation.signs 1 0x8430)) = box17503_10_gram1764_run32 := by decide +kernel

private theorem box17503_10_gram1764_run : box17503_10_gram1763_left.bind (run row17503Orientation.signs 33 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580431050a850a49184908484a140a1a081) = box17503_10_gram1764_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580431050a850a49184908484a140a1a081 box17503_10_gram1764_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580 box17503_10_gram1764_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285 box17503_10_gram1764_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x843084104310409890529580924395829381 box17503_10_gram1764_run24_eq (box17503_10_gram1764_run32_eq))))

def box17503_10_gram1764 : Tree 11 := .close 33 0x8430841043104098905295809243958293819081923142a021a0324032a84298a285928591849381438184a082a042a09580431050a850a49184908484a140a1a081
private theorem box17503_10_gram1764_checked : box17503_10_gram1764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1763_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1764_run (by decide +kernel)

private def box17503_10_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1763_right.bind (run row17503Orientation.signs 8 0x328091849084904184a082a0a310431040a1a041))).map Grid.toRows)
private def box17503_10_gram1765_run0 : Option (Grid 11) := box17503_10_gram1765_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1765_run0_eq : (box17503_10_gram1763_right.bind (run row17503Orientation.signs 8 0x328091849084904184a082a0a310431040a1a041)) = box17503_10_gram1765_run0 := by decide +kernel

private def box17503_10_gram1765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1765_run0.bind (run row17503Orientation.signs 2 0x32809184))).map Grid.toRows)
private def box17503_10_gram1765_run8 : Option (Grid 11) := box17503_10_gram1765_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1765_run8_eq : (box17503_10_gram1765_run0.bind (run row17503Orientation.signs 2 0x32809184)) = box17503_10_gram1765_run8 := by decide +kernel

private theorem box17503_10_gram1765_run : box17503_10_gram1763_right.bind (run row17503Orientation.signs 10 0x328091849084904184a082a0a310431040a1a041) = box17503_10_gram1765_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x328091849084904184a082a0a310431040a1a041 box17503_10_gram1765_run0_eq (box17503_10_gram1765_run8_eq)

private def box17503_10_gram1765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1765_run8 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1765_left : Option (Grid 11) := box17503_10_gram1765_leftRows.map Grid.ofRows
private theorem box17503_10_gram1765_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1765_run8 0 0 8 10 (-36117040247765) false = box17503_10_gram1765_left := by decide +kernel

private def box17503_10_gram1765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1765_run8 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1765_right : Option (Grid 11) := box17503_10_gram1765_rightRows.map Grid.ofRows
private theorem box17503_10_gram1765_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1765_run8 0 0 8 10 (-36117040247765) true = box17503_10_gram1765_right := by decide +kernel

private def box17503_10_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1765_left.bind (run row17503Orientation.signs 3 0x53a8a285a980))).map Grid.toRows)
private def box17503_10_gram1766_run0 : Option (Grid 11) := box17503_10_gram1766_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1766_run0_eq : (box17503_10_gram1765_left.bind (run row17503Orientation.signs 3 0x53a8a285a980)) = box17503_10_gram1766_run0 := by decide +kernel

private theorem box17503_10_gram1766_run : box17503_10_gram1765_left.bind (run row17503Orientation.signs 3 0x53a8a285a980) = box17503_10_gram1766_run0 :=
  box17503_10_gram1766_run0_eq

private def box17503_10_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1766_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1766_left : Option (Grid 11) := box17503_10_gram1766_leftRows.map Grid.ofRows
private theorem box17503_10_gram1766_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1766_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1766_left := by decide +kernel

private def box17503_10_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1766_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1766_right : Option (Grid 11) := box17503_10_gram1766_rightRows.map Grid.ofRows
private theorem box17503_10_gram1766_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1766_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1766_right := by decide +kernel

private def box17503_10_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1766_left.bind (run row17503Orientation.signs 8 0x803282919231932132a0213032a993a89184a94384a1a38193814381a081))).map Grid.toRows)
private def box17503_10_gram1767_run0 : Option (Grid 11) := box17503_10_gram1767_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1767_run0_eq : (box17503_10_gram1766_left.bind (run row17503Orientation.signs 8 0x803282919231932132a0213032a993a89184a94384a1a38193814381a081)) = box17503_10_gram1767_run0 := by decide +kernel

private def box17503_10_gram1767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1767_run0.bind (run row17503Orientation.signs 7 0x803282919231932132a0213032a9))).map Grid.toRows)
private def box17503_10_gram1767_run8 : Option (Grid 11) := box17503_10_gram1767_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1767_run8_eq : (box17503_10_gram1767_run0.bind (run row17503Orientation.signs 7 0x803282919231932132a0213032a9)) = box17503_10_gram1767_run8 := by decide +kernel

private theorem box17503_10_gram1767_run : box17503_10_gram1766_left.bind (run row17503Orientation.signs 15 0x803282919231932132a0213032a993a89184a94384a1a38193814381a081) = box17503_10_gram1767_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x803282919231932132a0213032a993a89184a94384a1a38193814381a081 box17503_10_gram1767_run0_eq (box17503_10_gram1767_run8_eq)

def box17503_10_gram1767 : Tree 11 := .close 15 0x803282919231932132a0213032a993a89184a94384a1a38193814381a081
private theorem box17503_10_gram1767_checked : box17503_10_gram1767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1766_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1767_run (by decide +kernel)

private def box17503_10_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1766_right.bind (run row17503Orientation.signs 8 0x1053509295829052823182a0213032a993a892a890a850a8928595a3a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1768_run0 : Option (Grid 11) := box17503_10_gram1768_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1768_run0_eq : (box17503_10_gram1766_right.bind (run row17503Orientation.signs 8 0x1053509295829052823182a0213032a993a892a890a850a8928595a3a943a981a38193814381a0818031)) = box17503_10_gram1768_run0 := by decide +kernel

private def box17503_10_gram1768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1768_run0.bind (run row17503Orientation.signs 8 0x1053509295829052823182a0213032a993a892a890a850a89285))).map Grid.toRows)
private def box17503_10_gram1768_run8 : Option (Grid 11) := box17503_10_gram1768_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1768_run8_eq : (box17503_10_gram1768_run0.bind (run row17503Orientation.signs 8 0x1053509295829052823182a0213032a993a892a890a850a89285)) = box17503_10_gram1768_run8 := by decide +kernel

private def box17503_10_gram1768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1768_run8.bind (run row17503Orientation.signs 5 0x10535092958290528231))).map Grid.toRows)
private def box17503_10_gram1768_run16 : Option (Grid 11) := box17503_10_gram1768_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1768_run16_eq : (box17503_10_gram1768_run8.bind (run row17503Orientation.signs 5 0x10535092958290528231)) = box17503_10_gram1768_run16 := by decide +kernel

private theorem box17503_10_gram1768_run : box17503_10_gram1766_right.bind (run row17503Orientation.signs 21 0x1053509295829052823182a0213032a993a892a890a850a8928595a3a943a981a38193814381a0818031) = box17503_10_gram1768_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x1053509295829052823182a0213032a993a892a890a850a8928595a3a943a981a38193814381a0818031 box17503_10_gram1768_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x1053509295829052823182a0213032a993a892a890a850a89285 box17503_10_gram1768_run8_eq (box17503_10_gram1768_run16_eq))

def box17503_10_gram1768 : Tree 11 := .close 21 0x1053509295829052823182a0213032a993a892a890a850a8928595a3a943a981a38193814381a0818031
private theorem box17503_10_gram1768_checked : box17503_10_gram1768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1766_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1768_run (by decide +kernel)

def box17503_10_gram1766 : Tree 11 := .split 3 0x53a8a285a980 1 8 (113882409923818) box17503_10_gram1767 box17503_10_gram1768
private theorem box17503_10_gram1766_checked : box17503_10_gram1766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1765_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1766_run box17503_10_gram1766_left_eq box17503_10_gram1766_right_eq box17503_10_gram1767_checked box17503_10_gram1768_checked

private def box17503_10_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1765_right.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a298a28592a3a943a9819381438182a0a3104310918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1769_run0 : Option (Grid 11) := box17503_10_gram1769_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1769_run0_eq : (box17503_10_gram1765_right.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a298a28592a3a943a9819381438182a0a3104310918484a140a1a081)) = box17503_10_gram1769_run0 := by decide +kernel

private def box17503_10_gram1769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1769_run0.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a298a28592a3a943a9819381))).map Grid.toRows)
private def box17503_10_gram1769_run8 : Option (Grid 11) := box17503_10_gram1769_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1769_run8_eq : (box17503_10_gram1769_run0.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a298a28592a3a943a9819381)) = box17503_10_gram1769_run8 := by decide +kernel

private def box17503_10_gram1769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1769_run8.bind (run row17503Orientation.signs 3 0x832082a932a9))).map Grid.toRows)
private def box17503_10_gram1769_run16 : Option (Grid 11) := box17503_10_gram1769_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1769_run16_eq : (box17503_10_gram1769_run8.bind (run row17503Orientation.signs 3 0x832082a932a9)) = box17503_10_gram1769_run16 := by decide +kernel

private theorem box17503_10_gram1769_run : box17503_10_gram1765_right.bind (run row17503Orientation.signs 19 0x832082a932a993a892a8a298a28592a3a943a9819381438182a0a3104310918484a140a1a081) = box17503_10_gram1769_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x832082a932a993a892a8a298a28592a3a943a9819381438182a0a3104310918484a140a1a081 box17503_10_gram1769_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x832082a932a993a892a8a298a28592a3a943a9819381 box17503_10_gram1769_run8_eq (box17503_10_gram1769_run16_eq))

def box17503_10_gram1769 : Tree 11 := .close 19 0x832082a932a993a892a8a298a28592a3a943a9819381438182a0a3104310918484a140a1a081
private theorem box17503_10_gram1769_checked : box17503_10_gram1769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1765_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1769_run (by decide +kernel)

def box17503_10_gram1765 : Tree 11 := .split 10 0x328091849084904184a082a0a310431040a1a041 8 10 (-36117040247765) box17503_10_gram1766 box17503_10_gram1769
private theorem box17503_10_gram1765_checked : box17503_10_gram1765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1763_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1765_run box17503_10_gram1765_left_eq box17503_10_gram1765_right_eq box17503_10_gram1766_checked box17503_10_gram1769_checked

def box17503_10_gram1763 : Tree 11 := .split 15 0xa285904182a0a285918482a0a285408184a082a0a28582a0a08140818031 1 10 (186420925855643) box17503_10_gram1764 box17503_10_gram1765
private theorem box17503_10_gram1763_checked : box17503_10_gram1763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1762_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1763_run box17503_10_gram1763_left_eq box17503_10_gram1763_right_eq box17503_10_gram1764_checked box17503_10_gram1765_checked

private def box17503_10_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1762_right.bind (run row17503Orientation.signs 3 0x84a0a0838031))).map Grid.toRows)
private def box17503_10_gram1770_run0 : Option (Grid 11) := box17503_10_gram1770_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1770_run0_eq : (box17503_10_gram1762_right.bind (run row17503Orientation.signs 3 0x84a0a0838031)) = box17503_10_gram1770_run0 := by decide +kernel

private theorem box17503_10_gram1770_run : box17503_10_gram1762_right.bind (run row17503Orientation.signs 3 0x84a0a0838031) = box17503_10_gram1770_run0 :=
  box17503_10_gram1770_run0_eq

private def box17503_10_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1770_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1770_left : Option (Grid 11) := box17503_10_gram1770_leftRows.map Grid.ofRows
private theorem box17503_10_gram1770_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1770_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1770_left := by decide +kernel

private def box17503_10_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1770_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1770_right : Option (Grid 11) := box17503_10_gram1770_rightRows.map Grid.ofRows
private theorem box17503_10_gram1770_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1770_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1770_right := by decide +kernel

private def box17503_10_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1770_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081))).map Grid.toRows)
private def box17503_10_gram1771_run0 : Option (Grid 11) := box17503_10_gram1771_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1771_run0_eq : (box17503_10_gram1770_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081)) = box17503_10_gram1771_run0 := by decide +kernel

private theorem box17503_10_gram1771_run : box17503_10_gram1770_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081) = box17503_10_gram1771_run0 :=
  box17503_10_gram1771_run0_eq

private def box17503_10_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1771_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1771_left : Option (Grid 11) := box17503_10_gram1771_leftRows.map Grid.ofRows
private theorem box17503_10_gram1771_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1771_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1771_left := by decide +kernel

private def box17503_10_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1771_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1771_right : Option (Grid 11) := box17503_10_gram1771_rightRows.map Grid.ofRows
private theorem box17503_10_gram1771_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1771_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1771_right := by decide +kernel

private def box17503_10_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1771_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a050a1a25151a8))).map Grid.toRows)
private def box17503_10_gram1772_run0 : Option (Grid 11) := box17503_10_gram1772_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1772_run0_eq : (box17503_10_gram1771_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a050a1a25151a8)) = box17503_10_gram1772_run0 := by decide +kernel

private def box17503_10_gram1772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1772_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_10_gram1772_run8 : Option (Grid 11) := box17503_10_gram1772_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1772_run8_eq : (box17503_10_gram1772_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_10_gram1772_run8 := by decide +kernel

private theorem box17503_10_gram1772_run : box17503_10_gram1771_left.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a0a28582a050a1a25151a8) = box17503_10_gram1772_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a050a1a25151a8 box17503_10_gram1772_run0_eq (box17503_10_gram1772_run8_eq)

private def box17503_10_gram1772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1772_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1772_left : Option (Grid 11) := box17503_10_gram1772_leftRows.map Grid.ofRows
private theorem box17503_10_gram1772_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1772_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1772_left := by decide +kernel

private def box17503_10_gram1772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1772_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1772_right : Option (Grid 11) := box17503_10_gram1772_rightRows.map Grid.ofRows
private theorem box17503_10_gram1772_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1772_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1772_right := by decide +kernel

private def box17503_10_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1772_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1773_run0 : Option (Grid 11) := box17503_10_gram1773_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1773_run0_eq : (box17503_10_gram1772_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_10_gram1773_run0 := by decide +kernel

private def box17503_10_gram1773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1773_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_10_gram1773_run8 : Option (Grid 11) := box17503_10_gram1773_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1773_run8_eq : (box17503_10_gram1773_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_10_gram1773_run8 := by decide +kernel

private def box17503_10_gram1773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1773_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_10_gram1773_run16 : Option (Grid 11) := box17503_10_gram1773_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1773_run16_eq : (box17503_10_gram1773_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_10_gram1773_run16 := by decide +kernel

private theorem box17503_10_gram1773_run : box17503_10_gram1772_left.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_10_gram1773_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_10_gram1773_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_10_gram1773_run8_eq (box17503_10_gram1773_run16_eq))

def box17503_10_gram1773 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_10_gram1773_checked : box17503_10_gram1773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1772_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1773_run (by decide +kernel)

private def box17503_10_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1772_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a850a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1774_run0 : Option (Grid 11) := box17503_10_gram1774_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1774_run0_eq : (box17503_10_gram1772_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a850a8918484a140a1a3819381a0818031)) = box17503_10_gram1774_run0 := by decide +kernel

private def box17503_10_gram1774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1774_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a8))).map Grid.toRows)
private def box17503_10_gram1774_run8 : Option (Grid 11) := box17503_10_gram1774_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1774_run8_eq : (box17503_10_gram1774_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a8)) = box17503_10_gram1774_run8 := by decide +kernel

private def box17503_10_gram1774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1774_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a9439543))).map Grid.toRows)
private def box17503_10_gram1774_run16 : Option (Grid 11) := box17503_10_gram1774_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1774_run16_eq : (box17503_10_gram1774_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a9439543)) = box17503_10_gram1774_run16 := by decide +kernel

private theorem box17503_10_gram1774_run : box17503_10_gram1772_right.bind (run row17503Orientation.signs 24 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a850a8918484a140a1a3819381a0818031) = box17503_10_gram1774_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a850a8918484a140a1a3819381a0818031 box17503_10_gram1774_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a8 box17503_10_gram1774_run8_eq (box17503_10_gram1774_run16_eq))

def box17503_10_gram1774 : Tree 11 := .close 24 0x84104098905292a8a2859285a943954354a1a98193814381903182a053a891a850a8918484a140a1a3819381a0818031
private theorem box17503_10_gram1774_checked : box17503_10_gram1774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1772_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1774_run (by decide +kernel)

def box17503_10_gram1772 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a0a28582a050a1a25151a8 1 8 (138186364133098) box17503_10_gram1773 box17503_10_gram1774
private theorem box17503_10_gram1772_checked : box17503_10_gram1772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1771_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1772_run box17503_10_gram1772_left_eq box17503_10_gram1772_right_eq box17503_10_gram1773_checked box17503_10_gram1774_checked

private def box17503_10_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1771_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a050a1a251904151a840a1a081))).map Grid.toRows)
private def box17503_10_gram1775_run0 : Option (Grid 11) := box17503_10_gram1775_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1775_run0_eq : (box17503_10_gram1771_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a050a1a251904151a840a1a081)) = box17503_10_gram1775_run0 := by decide +kernel

private def box17503_10_gram1775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1775_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1775_run8 : Option (Grid 11) := box17503_10_gram1775_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1775_run8_eq : (box17503_10_gram1775_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_10_gram1775_run8 := by decide +kernel

private theorem box17503_10_gram1775_run : box17503_10_gram1771_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a050a1a251904151a840a1a081) = box17503_10_gram1775_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a050a1a251904151a840a1a081 box17503_10_gram1775_run0_eq (box17503_10_gram1775_run8_eq)

private def box17503_10_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1775_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1775_left : Option (Grid 11) := box17503_10_gram1775_leftRows.map Grid.ofRows
private theorem box17503_10_gram1775_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1775_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1775_left := by decide +kernel

private def box17503_10_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1775_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1775_right : Option (Grid 11) := box17503_10_gram1775_rightRows.map Grid.ofRows
private theorem box17503_10_gram1775_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1775_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1775_right := by decide +kernel

private def box17503_10_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1775_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1776_run0 : Option (Grid 11) := box17503_10_gram1776_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1776_run0_eq : (box17503_10_gram1775_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a851a850a8918484a140a1a381a0818031)) = box17503_10_gram1776_run0 := by decide +kernel

private def box17503_10_gram1776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1776_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a8))).map Grid.toRows)
private def box17503_10_gram1776_run8 : Option (Grid 11) := box17503_10_gram1776_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1776_run8_eq : (box17503_10_gram1776_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a8)) = box17503_10_gram1776_run8 := by decide +kernel

private def box17503_10_gram1776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1776_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a9439543))).map Grid.toRows)
private def box17503_10_gram1776_run16 : Option (Grid 11) := box17503_10_gram1776_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1776_run16_eq : (box17503_10_gram1776_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a9439543)) = box17503_10_gram1776_run16 := by decide +kernel

private def box17503_10_gram1776_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1776_run16.bind (run row17503Orientation.signs 7 0x90a2a0929052a932324093a892a8))).map Grid.toRows)
private def box17503_10_gram1776_run24 : Option (Grid 11) := box17503_10_gram1776_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1776_run24_eq : (box17503_10_gram1776_run16.bind (run row17503Orientation.signs 7 0x90a2a0929052a932324093a892a8)) = box17503_10_gram1776_run24 := by decide +kernel

private theorem box17503_10_gram1776_run : box17503_10_gram1775_left.bind (run row17503Orientation.signs 31 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a851a850a8918484a140a1a381a0818031) = box17503_10_gram1776_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a851a850a8918484a140a1a381a0818031 box17503_10_gram1776_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a8 box17503_10_gram1776_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a9439543 box17503_10_gram1776_run16_eq (box17503_10_gram1776_run24_eq)))

def box17503_10_gram1776 : Tree 11 := .close 31 0x90a2a0929052a932324093a892a832a890a8a2984298a2859285a943954354a1a9819381438182a042a0431053a851a850a8918484a140a1a381a0818031
private theorem box17503_10_gram1776_checked : box17503_10_gram1776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1775_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1776_run (by decide +kernel)

private def box17503_10_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1775_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0328053a851a850a8918484a1a3818031))).map Grid.toRows)
private def box17503_10_gram1777_run0 : Option (Grid 11) := box17503_10_gram1777_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1777_run0_eq : (box17503_10_gram1775_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0328053a851a850a8918484a1a3818031)) = box17503_10_gram1777_run0 := by decide +kernel

private def box17503_10_gram1777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1777_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1777_run8 : Option (Grid 11) := box17503_10_gram1777_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1777_run8_eq : (box17503_10_gram1777_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0)) = box17503_10_gram1777_run8 := by decide +kernel

private def box17503_10_gram1777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1777_run8.bind (run row17503Orientation.signs 7 0x80944093905293a892a890a892a3))).map Grid.toRows)
private def box17503_10_gram1777_run16 : Option (Grid 11) := box17503_10_gram1777_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1777_run16_eq : (box17503_10_gram1777_run8.bind (run row17503Orientation.signs 7 0x80944093905293a892a890a892a3)) = box17503_10_gram1777_run16 := by decide +kernel

private theorem box17503_10_gram1777_run : box17503_10_gram1775_right.bind (run row17503Orientation.signs 23 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0328053a851a850a8918484a1a3818031) = box17503_10_gram1777_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0328053a851a850a8918484a1a3818031 box17503_10_gram1777_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0 box17503_10_gram1777_run8_eq (box17503_10_gram1777_run16_eq))

def box17503_10_gram1777 : Tree 11 := .close 23 0x80944093905293a892a890a892a3a943954354a1a98193814381408182a0328053a851a850a8918484a1a3818031
private theorem box17503_10_gram1777_checked : box17503_10_gram1777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1775_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1777_run (by decide +kernel)

def box17503_10_gram1775 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a050a1a251904151a840a1a081 1 8 (138186364133098) box17503_10_gram1776 box17503_10_gram1777
private theorem box17503_10_gram1775_checked : box17503_10_gram1775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1771_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1775_run box17503_10_gram1775_left_eq box17503_10_gram1775_right_eq box17503_10_gram1776_checked box17503_10_gram1777_checked

def box17503_10_gram1771 : Tree 11 := .split 4 0x51a454a151a4a081 8 10 (-36117040247765) box17503_10_gram1772 box17503_10_gram1775
private theorem box17503_10_gram1771_checked : box17503_10_gram1771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1770_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1771_run box17503_10_gram1771_left_eq box17503_10_gram1771_right_eq box17503_10_gram1772_checked box17503_10_gram1775_checked

private def box17503_10_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1770_right.bind (run row17503Orientation.signs 7 0xa371a27151a4718387a1a041a031))).map Grid.toRows)
private def box17503_10_gram1778_run0 : Option (Grid 11) := box17503_10_gram1778_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1778_run0_eq : (box17503_10_gram1770_right.bind (run row17503Orientation.signs 7 0xa371a27151a4718387a1a041a031)) = box17503_10_gram1778_run0 := by decide +kernel

private theorem box17503_10_gram1778_run : box17503_10_gram1770_right.bind (run row17503Orientation.signs 7 0xa371a27151a4718387a1a041a031) = box17503_10_gram1778_run0 :=
  box17503_10_gram1778_run0_eq

private def box17503_10_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1778_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1778_left : Option (Grid 11) := box17503_10_gram1778_leftRows.map Grid.ofRows
private theorem box17503_10_gram1778_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1778_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1778_left := by decide +kernel

private def box17503_10_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1778_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1778_right : Option (Grid 11) := box17503_10_gram1778_rightRows.map Grid.ofRows
private theorem box17503_10_gram1778_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1778_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1778_right := by decide +kernel

private def box17503_10_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1778_left.bind (run row17503Orientation.signs 8 0x91a4a285503182a053a8a28551a487a354a1a981a37182a051a891a4718387a1))).map Grid.toRows)
private def box17503_10_gram1779_run0 : Option (Grid 11) := box17503_10_gram1779_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1779_run0_eq : (box17503_10_gram1778_left.bind (run row17503Orientation.signs 8 0x91a4a285503182a053a8a28551a487a354a1a981a37182a051a891a4718387a1)) = box17503_10_gram1779_run0 := by decide +kernel

private def box17503_10_gram1779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1779_run0.bind (run row17503Orientation.signs 8 0x91a4a285503182a053a8a28551a487a3))).map Grid.toRows)
private def box17503_10_gram1779_run8 : Option (Grid 11) := box17503_10_gram1779_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1779_run8_eq : (box17503_10_gram1779_run0.bind (run row17503Orientation.signs 8 0x91a4a285503182a053a8a28551a487a3)) = box17503_10_gram1779_run8 := by decide +kernel

private theorem box17503_10_gram1779_run : box17503_10_gram1778_left.bind (run row17503Orientation.signs 16 0x91a4a285503182a053a8a28551a487a354a1a981a37182a051a891a4718387a1) = box17503_10_gram1779_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x91a4a285503182a053a8a28551a487a354a1a981a37182a051a891a4718387a1 box17503_10_gram1779_run0_eq (box17503_10_gram1779_run8_eq)

private def box17503_10_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1779_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1779_left : Option (Grid 11) := box17503_10_gram1779_leftRows.map Grid.ofRows
private theorem box17503_10_gram1779_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1779_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1779_left := by decide +kernel

private def box17503_10_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1779_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1779_right : Option (Grid 11) := box17503_10_gram1779_rightRows.map Grid.ofRows
private theorem box17503_10_gram1779_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1779_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1779_right := by decide +kernel

private def box17503_10_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1779_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928595a3a943a98193814381408182a050a8918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram1780_run0 : Option (Grid 11) := box17503_10_gram1780_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1780_run0_eq : (box17503_10_gram1779_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928595a3a943a98193814381408182a050a8918484a1a0818031)) = box17503_10_gram1780_run0 := by decide +kernel

private def box17503_10_gram1780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1780_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928595a3a943a9819381))).map Grid.toRows)
private def box17503_10_gram1780_run8 : Option (Grid 11) := box17503_10_gram1780_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1780_run8_eq : (box17503_10_gram1780_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928595a3a943a9819381)) = box17503_10_gram1780_run8 := by decide +kernel

private def box17503_10_gram1780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1780_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_10_gram1780_run16 : Option (Grid 11) := box17503_10_gram1780_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1780_run16_eq : (box17503_10_gram1780_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_10_gram1780_run16 := by decide +kernel

private theorem box17503_10_gram1780_run : box17503_10_gram1779_left.bind (run row17503Orientation.signs 18 0x84104098905292a8a285928595a3a943a98193814381408182a050a8918484a1a0818031) = box17503_10_gram1780_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x84104098905292a8a285928595a3a943a98193814381408182a050a8918484a1a0818031 box17503_10_gram1780_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098905292a8a285928595a3a943a9819381 box17503_10_gram1780_run8_eq (box17503_10_gram1780_run16_eq))

def box17503_10_gram1780 : Tree 11 := .close 18 0x84104098905292a8a285928595a3a943a98193814381408182a050a8918484a1a0818031
private theorem box17503_10_gram1780_checked : box17503_10_gram1780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1779_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1780_run (by decide +kernel)

private def box17503_10_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1779_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a981938143818031))).map Grid.toRows)
private def box17503_10_gram1781_run0 : Option (Grid 11) := box17503_10_gram1781_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1781_run0_eq : (box17503_10_gram1779_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a981938143818031)) = box17503_10_gram1781_run0 := by decide +kernel

private def box17503_10_gram1781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1781_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a8))).map Grid.toRows)
private def box17503_10_gram1781_run8 : Option (Grid 11) := box17503_10_gram1781_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1781_run8_eq : (box17503_10_gram1781_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a8)) = box17503_10_gram1781_run8 := by decide +kernel

private def box17503_10_gram1781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1781_run8.bind (run row17503Orientation.signs 7 0x321032a993a821988295a2859285))).map Grid.toRows)
private def box17503_10_gram1781_run16 : Option (Grid 11) := box17503_10_gram1781_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1781_run16_eq : (box17503_10_gram1781_run8.bind (run row17503Orientation.signs 7 0x321032a993a821988295a2859285)) = box17503_10_gram1781_run16 := by decide +kernel

private theorem box17503_10_gram1781_run : box17503_10_gram1779_right.bind (run row17503Orientation.signs 23 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a981938143818031) = box17503_10_gram1781_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a981938143818031 box17503_10_gram1781_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a8 box17503_10_gram1781_run8_eq (box17503_10_gram1781_run16_eq))

def box17503_10_gram1781 : Tree 11 := .close 23 0x321032a993a821988295a285928591a495a3a9434381a37182a093a891a87183a94387a184a1a981938143818031
private theorem box17503_10_gram1781_checked : box17503_10_gram1781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1779_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1781_run (by decide +kernel)

def box17503_10_gram1779 : Tree 11 := .split 16 0x91a4a285503182a053a8a28551a487a354a1a981a37182a051a891a4718387a1 1 8 (138186364133098) box17503_10_gram1780 box17503_10_gram1781
private theorem box17503_10_gram1779_checked : box17503_10_gram1779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1778_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1779_run box17503_10_gram1779_left_eq box17503_10_gram1779_right_eq box17503_10_gram1780_checked box17503_10_gram1781_checked

private def box17503_10_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1778_right.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28551a454a182a051a8a28587a382a0))).map Grid.toRows)
private def box17503_10_gram1782_run0 : Option (Grid 11) := box17503_10_gram1782_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1782_run0_eq : (box17503_10_gram1778_right.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28551a454a182a051a8a28587a382a0)) = box17503_10_gram1782_run0 := by decide +kernel

private def box17503_10_gram1782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1782_run0.bind (run row17503Orientation.signs 4 0xa28551a454a182a0))).map Grid.toRows)
private def box17503_10_gram1782_run8 : Option (Grid 11) := box17503_10_gram1782_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1782_run8_eq : (box17503_10_gram1782_run0.bind (run row17503Orientation.signs 4 0xa28551a454a182a0)) = box17503_10_gram1782_run8 := by decide +kernel

private theorem box17503_10_gram1782_run : box17503_10_gram1778_right.bind (run row17503Orientation.signs 12 0xa28551a454a182a0a28551a454a182a051a8a28587a382a0) = box17503_10_gram1782_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28551a454a182a0a28551a454a182a051a8a28587a382a0 box17503_10_gram1782_run0_eq (box17503_10_gram1782_run8_eq)

private def box17503_10_gram1782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1782_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1782_left : Option (Grid 11) := box17503_10_gram1782_leftRows.map Grid.ofRows
private theorem box17503_10_gram1782_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1782_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1782_left := by decide +kernel

private def box17503_10_gram1782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1782_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1782_right : Option (Grid 11) := box17503_10_gram1782_rightRows.map Grid.ofRows
private theorem box17503_10_gram1782_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1782_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1782_right := by decide +kernel

private def box17503_10_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1782_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a053a850a850a4918484a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1783_run0 : Option (Grid 11) := box17503_10_gram1783_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1783_run0_eq : (box17503_10_gram1782_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a053a850a850a4918484a140a1a381a081)) = box17503_10_gram1783_run0 := by decide +kernel

private def box17503_10_gram1783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1783_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a0))).map Grid.toRows)
private def box17503_10_gram1783_run8 : Option (Grid 11) := box17503_10_gram1783_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1783_run8_eq : (box17503_10_gram1783_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a0)) = box17503_10_gram1783_run8 := by decide +kernel

private def box17503_10_gram1783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1783_run8.bind (run row17503Orientation.signs 7 0x80944093905293a892a890a8a285))).map Grid.toRows)
private def box17503_10_gram1783_run16 : Option (Grid 11) := box17503_10_gram1783_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1783_run16_eq : (box17503_10_gram1783_run8.bind (run row17503Orientation.signs 7 0x80944093905293a892a890a8a285)) = box17503_10_gram1783_run16 := by decide +kernel

private theorem box17503_10_gram1783_run : box17503_10_gram1782_left.bind (run row17503Orientation.signs 23 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a053a850a850a4918484a140a1a381a081) = box17503_10_gram1783_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a053a850a850a4918484a140a1a381a081 box17503_10_gram1783_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a0 box17503_10_gram1783_run8_eq (box17503_10_gram1783_run16_eq))

def box17503_10_gram1783 : Tree 11 := .close 23 0x80944093905293a892a890a8a285928595a3a943a98193814381904182a053a850a850a4918484a140a1a381a081
private theorem box17503_10_gram1783_checked : box17503_10_gram1783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1782_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1783_run (by decide +kernel)

private def box17503_10_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1782_right.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a891847183a08387a184a1a08150818031))).map Grid.toRows)
private def box17503_10_gram1784_run0 : Option (Grid 11) := box17503_10_gram1784_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1784_run0_eq : (box17503_10_gram1782_right.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a891847183a08387a184a1a08150818031)) = box17503_10_gram1784_run0 := by decide +kernel

private def box17503_10_gram1784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1784_run0.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a8))).map Grid.toRows)
private def box17503_10_gram1784_run8 : Option (Grid 11) := box17503_10_gram1784_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1784_run8_eq : (box17503_10_gram1784_run0.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a8)) = box17503_10_gram1784_run8 := by decide +kernel

private def box17503_10_gram1784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1784_run8.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a140a1a981))).map Grid.toRows)
private def box17503_10_gram1784_run16 : Option (Grid 11) := box17503_10_gram1784_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1784_run16_eq : (box17503_10_gram1784_run8.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a140a1a981)) = box17503_10_gram1784_run16 := by decide +kernel

private def box17503_10_gram1784_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1784_run16.bind (run row17503Orientation.signs 4 0x8410409890839052))).map Grid.toRows)
private def box17503_10_gram1784_run24 : Option (Grid 11) := box17503_10_gram1784_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1784_run24_eq : (box17503_10_gram1784_run16.bind (run row17503Orientation.signs 4 0x8410409890839052)) = box17503_10_gram1784_run24 := by decide +kernel

private theorem box17503_10_gram1784_run : box17503_10_gram1782_right.bind (run row17503Orientation.signs 28 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a891847183a08387a184a1a08150818031) = box17503_10_gram1784_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a891847183a08387a184a1a08150818031 box17503_10_gram1784_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a8 box17503_10_gram1784_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x841040989083905292a8a2859285a943954354a140a1a981 box17503_10_gram1784_run16_eq (box17503_10_gram1784_run24_eq)))

def box17503_10_gram1784 : Tree 11 := .close 28 0x841040989083905292a8a2859285a943954354a140a1a98193814381a37182a053a891a851a850a891847183a08387a184a1a08150818031
private theorem box17503_10_gram1784_checked : box17503_10_gram1784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1782_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1784_run (by decide +kernel)

def box17503_10_gram1782 : Tree 11 := .split 12 0xa28551a454a182a0a28551a454a182a051a8a28587a382a0 1 8 (138186364133098) box17503_10_gram1783 box17503_10_gram1784
private theorem box17503_10_gram1782_checked : box17503_10_gram1782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1778_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1782_run box17503_10_gram1782_left_eq box17503_10_gram1782_right_eq box17503_10_gram1783_checked box17503_10_gram1784_checked

def box17503_10_gram1778 : Tree 11 := .split 7 0xa371a27151a4718387a1a041a031 8 10 (-36117040247765) box17503_10_gram1779 box17503_10_gram1782
private theorem box17503_10_gram1778_checked : box17503_10_gram1778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1770_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1778_run box17503_10_gram1778_left_eq box17503_10_gram1778_right_eq box17503_10_gram1779_checked box17503_10_gram1782_checked

def box17503_10_gram1770 : Tree 11 := .split 3 0x84a0a0838031 1 10 (186420925855643) box17503_10_gram1771 box17503_10_gram1778
private theorem box17503_10_gram1770_checked : box17503_10_gram1770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1762_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1770_run box17503_10_gram1770_left_eq box17503_10_gram1770_right_eq box17503_10_gram1771_checked box17503_10_gram1778_checked

def box17503_10_gram1762 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1763 box17503_10_gram1770
theorem box17503_10_gram1762_checked : box17503_10_gram1762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1761_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1762_run box17503_10_gram1762_left_eq box17503_10_gram1762_right_eq box17503_10_gram1763_checked box17503_10_gram1770_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
