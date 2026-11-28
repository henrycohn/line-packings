module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1744_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471))).map Grid.toRows)
private def box27686_26_gram1745_run0 : Option (Grid 12) := box27686_26_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1745_run0_eq : (box27686_26_gram1744_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471)) = box27686_26_gram1745_run0 := by decide +kernel

private theorem box27686_26_gram1745_run : box27686_26_gram1744_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471) = box27686_26_gram1745_run0 :=
  box27686_26_gram1745_run0_eq

private def box27686_26_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1745_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram1745_left : Option (Grid 12) := box27686_26_gram1745_leftRows.map Grid.ofRows
private theorem box27686_26_gram1745_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1745_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1745_left := by decide +kernel

private def box27686_26_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1745_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram1745_right : Option (Grid 12) := box27686_26_gram1745_rightRows.map Grid.ofRows
private theorem box27686_26_gram1745_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1745_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1745_right := by decide +kernel

private def box27686_26_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1745_left.bind (run row27686Orientation.signs 7 0x9740974140315073914343717031))).map Grid.toRows)
private def box27686_26_gram1746_run0 : Option (Grid 12) := box27686_26_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1746_run0_eq : (box27686_26_gram1745_left.bind (run row27686Orientation.signs 7 0x9740974140315073914343717031)) = box27686_26_gram1746_run0 := by decide +kernel

private theorem box27686_26_gram1746_run : box27686_26_gram1745_left.bind (run row27686Orientation.signs 7 0x9740974140315073914343717031) = box27686_26_gram1746_run0 :=
  box27686_26_gram1746_run0_eq

private def box27686_26_gram1746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1746_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1746_left : Option (Grid 12) := box27686_26_gram1746_leftRows.map Grid.ofRows
private theorem box27686_26_gram1746_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1746_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1746_left := by decide +kernel

private def box27686_26_gram1746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1746_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1746_right : Option (Grid 12) := box27686_26_gram1746_rightRows.map Grid.ofRows
private theorem box27686_26_gram1746_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1746_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1746_right := by decide +kernel

private def box27686_26_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1746_left.bind (run row27686Orientation.signs 32 0xa981a9719731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a18193917391749783987398a0a9838073987187a3a341a940a471a051))).map Grid.toRows)
private def box27686_26_gram1747_run0 : Option (Grid 12) := box27686_26_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1747_run0_eq : (box27686_26_gram1746_left.bind (run row27686Orientation.signs 32 0xa981a9719731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a18193917391749783987398a0a9838073987187a3a341a940a471a051)) = box27686_26_gram1747_run0 := by decide +kernel

private def box27686_26_gram1747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1747_run0.bind (run row27686Orientation.signs 5 0xa981a971973181909810))).map Grid.toRows)
private def box27686_26_gram1747_run32 : Option (Grid 12) := box27686_26_gram1747_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1747_run32_eq : (box27686_26_gram1747_run0.bind (run row27686Orientation.signs 5 0xa981a971973181909810)) = box27686_26_gram1747_run32 := by decide +kernel

private theorem box27686_26_gram1747_run : box27686_26_gram1746_left.bind (run row27686Orientation.signs 37 0xa981a9719731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a18193917391749783987398a0a9838073987187a3a341a940a471a051) = box27686_26_gram1747_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa981a9719731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a18193917391749783987398a0a9838073987187a3a341a940a471a051 box27686_26_gram1747_run0_eq (box27686_26_gram1747_run32_eq)

def box27686_26_gram1747 : Tree 12 := .close 37 0xa981a9719731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a18193917391749783987398a0a9838073987187a3a341a940a471a051
private theorem box27686_26_gram1747_checked : box27686_26_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1746_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1747_run (by decide +kernel)

private def box27686_26_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1746_right.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_26_gram1748_run0 : Option (Grid 12) := box27686_26_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1748_run0_eq : (box27686_26_gram1746_right.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_26_gram1748_run0 := by decide +kernel

private theorem box27686_26_gram1748_run : box27686_26_gram1746_right.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_26_gram1748_run0 :=
  box27686_26_gram1748_run0_eq

private def box27686_26_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1748_run0 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1748_left : Option (Grid 12) := box27686_26_gram1748_leftRows.map Grid.ofRows
private theorem box27686_26_gram1748_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1748_run0 0 0 1 7 (-106530594058021) false = box27686_26_gram1748_left := by decide +kernel

private def box27686_26_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1748_run0 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1748_right : Option (Grid 12) := box27686_26_gram1748_rightRows.map Grid.ofRows
private theorem box27686_26_gram1748_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1748_run0 0 0 1 7 (-106530594058021) true = box27686_26_gram1748_right := by decide +kernel

private def box27686_26_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1748_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a9409810a07380739143a47143717031))).map Grid.toRows)
private def box27686_26_gram1749_run0 : Option (Grid 12) := box27686_26_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1749_run0_eq : (box27686_26_gram1748_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a9409810a07380739143a47143717031)) = box27686_26_gram1749_run0 := by decide +kernel

private theorem box27686_26_gram1749_run : box27686_26_gram1748_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a9409810a07380739143a47143717031) = box27686_26_gram1749_run0 :=
  box27686_26_gram1749_run0_eq

def box27686_26_gram1749 : Tree 12 := .close 12 0xa09490a3a983a341a9409810a07380739143a47143717031
private theorem box27686_26_gram1749_checked : box27686_26_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1748_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1749_run (by decide +kernel)

private def box27686_26_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1748_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba81b781b7a8b398b19898a3b1938193ba83a341a490a940b398917498a390a38793a98397839873a940984097409140981084a787a35273a07380735371a34140313270914375a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1750_run0 : Option (Grid 12) := box27686_26_gram1750_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1750_run0_eq : (box27686_26_gram1748_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba81b781b7a8b398b19898a3b1938193ba83a341a490a940b398917498a390a38793a98397839873a940984097409140981084a787a35273a07380735371a34140313270914375a1a47143717031)) = box27686_26_gram1750_run0 := by decide +kernel

private def box27686_26_gram1750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1750_run0.bind (run row27686Orientation.signs 12 0x52b6b265b2a3b573a273ba81b781b7a8b398b19898a3b193))).map Grid.toRows)
private def box27686_26_gram1750_run32 : Option (Grid 12) := box27686_26_gram1750_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1750_run32_eq : (box27686_26_gram1750_run0.bind (run row27686Orientation.signs 12 0x52b6b265b2a3b573a273ba81b781b7a8b398b19898a3b193)) = box27686_26_gram1750_run32 := by decide +kernel

private theorem box27686_26_gram1750_run : box27686_26_gram1748_right.bind (run row27686Orientation.signs 44 0x52b6b265b2a3b573a273ba81b781b7a8b398b19898a3b1938193ba83a341a490a940b398917498a390a38793a98397839873a940984097409140981084a787a35273a07380735371a34140313270914375a1a47143717031) = box27686_26_gram1750_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b265b2a3b573a273ba81b781b7a8b398b19898a3b1938193ba83a341a490a940b398917498a390a38793a98397839873a940984097409140981084a787a35273a07380735371a34140313270914375a1a47143717031 box27686_26_gram1750_run0_eq (box27686_26_gram1750_run32_eq)

def box27686_26_gram1750 : Tree 12 := .close 44 0x52b6b265b2a3b573a273ba81b781b7a8b398b19898a3b1938193ba83a341a490a940b398917498a390a38793a98397839873a940984097409140981084a787a35273a07380735371a34140313270914375a1a47143717031
private theorem box27686_26_gram1750_checked : box27686_26_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1748_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1750_run (by decide +kernel)

def box27686_26_gram1748 : Tree 12 := .split 3 0x87a3a051a341 1 7 (-106530594058021) box27686_26_gram1749 box27686_26_gram1750
private theorem box27686_26_gram1748_checked : box27686_26_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1746_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1748_run box27686_26_gram1748_left_eq box27686_26_gram1748_right_eq box27686_26_gram1749_checked box27686_26_gram1750_checked

def box27686_26_gram1746 : Tree 12 := .split 7 0x9740974140315073914343717031 1 10 (129547090978453) box27686_26_gram1747 box27686_26_gram1748
private theorem box27686_26_gram1746_checked : box27686_26_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1745_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1746_run box27686_26_gram1746_left_eq box27686_26_gram1746_right_eq box27686_26_gram1747_checked box27686_26_gram1748_checked

private def box27686_26_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1745_right.bind (run row27686Orientation.signs 6 0x917397404031507343717031))).map Grid.toRows)
private def box27686_26_gram1751_run0 : Option (Grid 12) := box27686_26_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1751_run0_eq : (box27686_26_gram1745_right.bind (run row27686Orientation.signs 6 0x917397404031507343717031)) = box27686_26_gram1751_run0 := by decide +kernel

private theorem box27686_26_gram1751_run : box27686_26_gram1745_right.bind (run row27686Orientation.signs 6 0x917397404031507343717031) = box27686_26_gram1751_run0 :=
  box27686_26_gram1751_run0_eq

private def box27686_26_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1751_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1751_left : Option (Grid 12) := box27686_26_gram1751_leftRows.map Grid.ofRows
private theorem box27686_26_gram1751_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1751_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1751_left := by decide +kernel

private def box27686_26_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1751_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1751_right : Option (Grid 12) := box27686_26_gram1751_rightRows.map Grid.ofRows
private theorem box27686_26_gram1751_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1751_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1751_right := by decide +kernel

private def box27686_26_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1751_left.bind (run row27686Orientation.signs 24 0x91749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram1752_run0 : Option (Grid 12) := box27686_26_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1752_run0_eq : (box27686_26_gram1751_left.bind (run row27686Orientation.signs 24 0x91749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a471a051a341)) = box27686_26_gram1752_run0 := by decide +kernel

private theorem box27686_26_gram1752_run : box27686_26_gram1751_left.bind (run row27686Orientation.signs 24 0x91749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a471a051a341) = box27686_26_gram1752_run0 :=
  box27686_26_gram1752_run0_eq

def box27686_26_gram1752 : Tree 12 := .close 24 0x91749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a471a051a341
private theorem box27686_26_gram1752_checked : box27686_26_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1751_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1752_run (by decide +kernel)

private def box27686_26_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1751_right.bind (run row27686Orientation.signs 15 0x90a3a98398a0a940984084a78493a983a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram1753_run0 : Option (Grid 12) := box27686_26_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1753_run0_eq : (box27686_26_gram1751_right.bind (run row27686Orientation.signs 15 0x90a3a98398a0a940984084a78493a983a0738073a34187a3a471a051a341)) = box27686_26_gram1753_run0 := by decide +kernel

private theorem box27686_26_gram1753_run : box27686_26_gram1751_right.bind (run row27686Orientation.signs 15 0x90a3a98398a0a940984084a78493a983a0738073a34187a3a471a051a341) = box27686_26_gram1753_run0 :=
  box27686_26_gram1753_run0_eq

private def box27686_26_gram1753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1753_run0 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1753_left : Option (Grid 12) := box27686_26_gram1753_leftRows.map Grid.ofRows
private theorem box27686_26_gram1753_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1753_run0 0 0 1 7 (-106530594058021) false = box27686_26_gram1753_left := by decide +kernel

private def box27686_26_gram1753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1753_run0 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1753_right : Option (Grid 12) := box27686_26_gram1753_rightRows.map Grid.ofRows
private theorem box27686_26_gram1753_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1753_run0 0 0 1 7 (-106530594058021) true = box27686_26_gram1753_right := by decide +kernel

private def box27686_26_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1753_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a073a47143717031))).map Grid.toRows)
private def box27686_26_gram1754_run0 : Option (Grid 12) := box27686_26_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1754_run0_eq : (box27686_26_gram1753_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a073a47143717031)) = box27686_26_gram1754_run0 := by decide +kernel

private theorem box27686_26_gram1754_run : box27686_26_gram1753_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a073a47143717031) = box27686_26_gram1754_run0 :=
  box27686_26_gram1754_run0_eq

def box27686_26_gram1754 : Tree 12 := .close 8 0xa983a341a490a940a073a47143717031
private theorem box27686_26_gram1754_checked : box27686_26_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1753_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1754_run (by decide +kernel)

private def box27686_26_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1753_right.bind (run row27686Orientation.signs 13 0x10a991a490a4a094917497a390a3a983a3414031a940a4714371))).map Grid.toRows)
private def box27686_26_gram1755_run0 : Option (Grid 12) := box27686_26_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1755_run0_eq : (box27686_26_gram1753_right.bind (run row27686Orientation.signs 13 0x10a991a490a4a094917497a390a3a983a3414031a940a4714371)) = box27686_26_gram1755_run0 := by decide +kernel

private theorem box27686_26_gram1755_run : box27686_26_gram1753_right.bind (run row27686Orientation.signs 13 0x10a991a490a4a094917497a390a3a983a3414031a940a4714371) = box27686_26_gram1755_run0 :=
  box27686_26_gram1755_run0_eq

def box27686_26_gram1755 : Tree 12 := .close 13 0x10a991a490a4a094917497a390a3a983a3414031a940a4714371
private theorem box27686_26_gram1755_checked : box27686_26_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1753_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1755_run (by decide +kernel)

def box27686_26_gram1753 : Tree 12 := .split 15 0x90a3a98398a0a940984084a78493a983a0738073a34187a3a471a051a341 1 7 (-106530594058021) box27686_26_gram1754 box27686_26_gram1755
private theorem box27686_26_gram1753_checked : box27686_26_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1751_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1753_run box27686_26_gram1753_left_eq box27686_26_gram1753_right_eq box27686_26_gram1754_checked box27686_26_gram1755_checked

def box27686_26_gram1751 : Tree 12 := .split 6 0x917397404031507343717031 1 10 (129547090978453) box27686_26_gram1752 box27686_26_gram1753
private theorem box27686_26_gram1751_checked : box27686_26_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1745_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1751_run box27686_26_gram1751_left_eq box27686_26_gram1751_right_eq box27686_26_gram1752_checked box27686_26_gram1753_checked

def box27686_26_gram1745 : Tree 12 := .split 4 0x9741917375a1a471 3 7 (31898843939491) box27686_26_gram1746 box27686_26_gram1751
theorem box27686_26_gram1745_checked : box27686_26_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1744_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1745_run box27686_26_gram1745_left_eq box27686_26_gram1745_right_eq box27686_26_gram1746_checked box27686_26_gram1751_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
