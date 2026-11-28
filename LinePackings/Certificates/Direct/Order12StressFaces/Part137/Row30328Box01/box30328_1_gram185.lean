module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram87_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7))).map Grid.toRows)
private def box30328_1_gram185_run0 : Option (Grid 12) := box30328_1_gram185_run0Rows.map Grid.ofRows
private theorem box30328_1_gram185_run0_eq : (box30328_1_gram87_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7)) = box30328_1_gram185_run0 := by decide +kernel

private theorem box30328_1_gram185_run : box30328_1_gram87_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7) = box30328_1_gram185_run0 :=
  box30328_1_gram185_run0_eq

private def box30328_1_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram185_run0 0 0 0 5 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram185_left : Option (Grid 12) := box30328_1_gram185_leftRows.map Grid.ofRows
private theorem box30328_1_gram185_left_eq : splitChild? row30328Orientation.signs box30328_1_gram185_run0 0 0 0 5 (156654255211450) false = box30328_1_gram185_left := by decide +kernel

private def box30328_1_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram185_run0 0 0 0 5 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram185_right : Option (Grid 12) := box30328_1_gram185_rightRows.map Grid.ofRows
private theorem box30328_1_gram185_right_eq : splitChild? row30328Orientation.signs box30328_1_gram185_run0 0 0 0 5 (156654255211450) true = box30328_1_gram185_right := by decide +kernel

private def box30328_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram185_left.bind (run row30328Orientation.signs 18 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba757065a0626052a05165702150))).map Grid.toRows)
private def box30328_1_gram186_run0 : Option (Grid 12) := box30328_1_gram186_run0Rows.map Grid.ofRows
private theorem box30328_1_gram186_run0_eq : (box30328_1_gram185_left.bind (run row30328Orientation.signs 18 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba757065a0626052a05165702150)) = box30328_1_gram186_run0 := by decide +kernel

private theorem box30328_1_gram186_run : box30328_1_gram185_left.bind (run row30328Orientation.signs 18 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba757065a0626052a05165702150) = box30328_1_gram186_run0 :=
  box30328_1_gram186_run0_eq

def box30328_1_gram186 : Tree 12 := .close 18 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba757065a0626052a05165702150
private theorem box30328_1_gram186_checked : box30328_1_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram186_run (by decide +kernel)

private def box30328_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram185_right.bind (run row30328Orientation.signs 3 0xa0526052b051))).map Grid.toRows)
private def box30328_1_gram187_run0 : Option (Grid 12) := box30328_1_gram187_run0Rows.map Grid.ofRows
private theorem box30328_1_gram187_run0_eq : (box30328_1_gram185_right.bind (run row30328Orientation.signs 3 0xa0526052b051)) = box30328_1_gram187_run0 := by decide +kernel

private theorem box30328_1_gram187_run : box30328_1_gram185_right.bind (run row30328Orientation.signs 3 0xa0526052b051) = box30328_1_gram187_run0 :=
  box30328_1_gram187_run0_eq

private def box30328_1_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram187_run0 0 0 0 7 (61648127543458) false).map Grid.toRows)
private def box30328_1_gram187_left : Option (Grid 12) := box30328_1_gram187_leftRows.map Grid.ofRows
private theorem box30328_1_gram187_left_eq : splitChild? row30328Orientation.signs box30328_1_gram187_run0 0 0 0 7 (61648127543458) false = box30328_1_gram187_left := by decide +kernel

private def box30328_1_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram187_run0 0 0 0 7 (61648127543458) true).map Grid.toRows)
private def box30328_1_gram187_right : Option (Grid 12) := box30328_1_gram187_rightRows.map Grid.ofRows
private theorem box30328_1_gram187_right_eq : splitChild? row30328Orientation.signs box30328_1_gram187_run0 0 0 0 7 (61648127543458) true = box30328_1_gram187_right := by decide +kernel

private def box30328_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram187_left.bind (run row30328Orientation.signs 8 0x70655062657075606520506260526570))).map Grid.toRows)
private def box30328_1_gram188_run0 : Option (Grid 12) := box30328_1_gram188_run0Rows.map Grid.ofRows
private theorem box30328_1_gram188_run0_eq : (box30328_1_gram187_left.bind (run row30328Orientation.signs 8 0x70655062657075606520506260526570)) = box30328_1_gram188_run0 := by decide +kernel

private theorem box30328_1_gram188_run : box30328_1_gram187_left.bind (run row30328Orientation.signs 8 0x70655062657075606520506260526570) = box30328_1_gram188_run0 :=
  box30328_1_gram188_run0_eq

def box30328_1_gram188 : Tree 12 := .close 8 0x70655062657075606520506260526570
private theorem box30328_1_gram188_checked : box30328_1_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram187_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram188_run (by decide +kernel)

private def box30328_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram187_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_1_gram189_run0 : Option (Grid 12) := box30328_1_gram189_run0Rows.map Grid.ofRows
private theorem box30328_1_gram189_run0_eq : (box30328_1_gram187_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_1_gram189_run0 := by decide +kernel

private theorem box30328_1_gram189_run : box30328_1_gram187_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_1_gram189_run0 :=
  box30328_1_gram189_run0_eq

private def box30328_1_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram189_run0 0 0 5 7 (-69238149619916) false).map Grid.toRows)
private def box30328_1_gram189_left : Option (Grid 12) := box30328_1_gram189_leftRows.map Grid.ofRows
private theorem box30328_1_gram189_left_eq : splitChild? row30328Orientation.signs box30328_1_gram189_run0 0 0 5 7 (-69238149619916) false = box30328_1_gram189_left := by decide +kernel

private def box30328_1_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram189_run0 0 0 5 7 (-69238149619916) true).map Grid.toRows)
private def box30328_1_gram189_right : Option (Grid 12) := box30328_1_gram189_rightRows.map Grid.ofRows
private theorem box30328_1_gram189_right_eq : splitChild? row30328Orientation.signs box30328_1_gram189_run0 0 0 5 7 (-69238149619916) true = box30328_1_gram189_right := by decide +kernel

private def box30328_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram189_left.bind (run row30328Orientation.signs 4 0x807365b787b5ba75))).map Grid.toRows)
private def box30328_1_gram190_run0 : Option (Grid 12) := box30328_1_gram190_run0Rows.map Grid.ofRows
private theorem box30328_1_gram190_run0_eq : (box30328_1_gram189_left.bind (run row30328Orientation.signs 4 0x807365b787b5ba75)) = box30328_1_gram190_run0 := by decide +kernel

private theorem box30328_1_gram190_run : box30328_1_gram189_left.bind (run row30328Orientation.signs 4 0x807365b787b5ba75) = box30328_1_gram190_run0 :=
  box30328_1_gram190_run0_eq

private def box30328_1_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram190_run0 0 0 0 5 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram190_left : Option (Grid 12) := box30328_1_gram190_leftRows.map Grid.ofRows
private theorem box30328_1_gram190_left_eq : splitChild? row30328Orientation.signs box30328_1_gram190_run0 0 0 0 5 (180405787128448) false = box30328_1_gram190_left := by decide +kernel

private def box30328_1_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram190_run0 0 0 0 5 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram190_right : Option (Grid 12) := box30328_1_gram190_rightRows.map Grid.ofRows
private theorem box30328_1_gram190_right_eq : splitChild? row30328Orientation.signs box30328_1_gram190_run0 0 0 0 5 (180405787128448) true = box30328_1_gram190_right := by decide +kernel

private def box30328_1_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram190_left.bind (run row30328Orientation.signs 29 0x765272a07680658086708760856086508730652080b6a076b06580736052a0518670657087606520a120a076a6b58675b0626052657021506520))).map Grid.toRows)
private def box30328_1_gram191_run0 : Option (Grid 12) := box30328_1_gram191_run0Rows.map Grid.ofRows
private theorem box30328_1_gram191_run0_eq : (box30328_1_gram190_left.bind (run row30328Orientation.signs 29 0x765272a07680658086708760856086508730652080b6a076b06580736052a0518670657087606520a120a076a6b58675b0626052657021506520)) = box30328_1_gram191_run0 := by decide +kernel

private theorem box30328_1_gram191_run : box30328_1_gram190_left.bind (run row30328Orientation.signs 29 0x765272a07680658086708760856086508730652080b6a076b06580736052a0518670657087606520a120a076a6b58675b0626052657021506520) = box30328_1_gram191_run0 :=
  box30328_1_gram191_run0_eq

def box30328_1_gram191 : Tree 12 := .close 29 0x765272a07680658086708760856086508730652080b6a076b06580736052a0518670657087606520a120a076a6b58675b0626052657021506520
private theorem box30328_1_gram191_checked : box30328_1_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram190_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram191_run (by decide +kernel)

private def box30328_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram190_right.bind (run row30328Orientation.signs 32 0x852082b68073805282a0867087608210a8b782b680738760815080736052867087608073876080738760876580736520876560526520605265208675a0526052b25121506520))).map Grid.toRows)
private def box30328_1_gram192_run0 : Option (Grid 12) := box30328_1_gram192_run0Rows.map Grid.ofRows
private theorem box30328_1_gram192_run0_eq : (box30328_1_gram190_right.bind (run row30328Orientation.signs 32 0x852082b68073805282a0867087608210a8b782b680738760815080736052867087608073876080738760876580736520876560526520605265208675a0526052b25121506520)) = box30328_1_gram192_run0 := by decide +kernel

private def box30328_1_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram192_run0.bind (run row30328Orientation.signs 3 0x852082b68073))).map Grid.toRows)
private def box30328_1_gram192_run32 : Option (Grid 12) := box30328_1_gram192_run32Rows.map Grid.ofRows
private theorem box30328_1_gram192_run32_eq : (box30328_1_gram192_run0.bind (run row30328Orientation.signs 3 0x852082b68073)) = box30328_1_gram192_run32 := by decide +kernel

private theorem box30328_1_gram192_run : box30328_1_gram190_right.bind (run row30328Orientation.signs 35 0x852082b68073805282a0867087608210a8b782b680738760815080736052867087608073876080738760876580736520876560526520605265208675a0526052b25121506520) = box30328_1_gram192_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x852082b68073805282a0867087608210a8b782b680738760815080736052867087608073876080738760876580736520876560526520605265208675a0526052b25121506520 box30328_1_gram192_run0_eq (box30328_1_gram192_run32_eq)

def box30328_1_gram192 : Tree 12 := .close 35 0x852082b68073805282a0867087608210a8b782b680738760815080736052867087608073876080738760876580736520876560526520605265208675a0526052b25121506520
private theorem box30328_1_gram192_checked : box30328_1_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram190_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram192_run (by decide +kernel)

def box30328_1_gram190 : Tree 12 := .split 4 0x807365b787b5ba75 0 5 (180405787128448) box30328_1_gram191 box30328_1_gram192
private theorem box30328_1_gram190_checked : box30328_1_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram189_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram190_run box30328_1_gram190_left_eq box30328_1_gram190_right_eq box30328_1_gram191_checked box30328_1_gram192_checked

private def box30328_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram189_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_1_gram193_run0 : Option (Grid 12) := box30328_1_gram193_run0Rows.map Grid.ofRows
private theorem box30328_1_gram193_run0_eq : (box30328_1_gram189_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_1_gram193_run0 := by decide +kernel

private theorem box30328_1_gram193_run : box30328_1_gram189_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_1_gram193_run0 :=
  box30328_1_gram193_run0_eq

def box30328_1_gram193 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_1_gram193_checked : box30328_1_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram193_run (by decide +kernel)

def box30328_1_gram189 : Tree 12 := .split 1 0xa073 5 7 (-69238149619916) box30328_1_gram190 box30328_1_gram193
private theorem box30328_1_gram189_checked : box30328_1_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram189_run box30328_1_gram189_left_eq box30328_1_gram189_right_eq box30328_1_gram190_checked box30328_1_gram193_checked

def box30328_1_gram187 : Tree 12 := .split 3 0xa0526052b051 0 7 (61648127543458) box30328_1_gram188 box30328_1_gram189
private theorem box30328_1_gram187_checked : box30328_1_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram185_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram187_run box30328_1_gram187_left_eq box30328_1_gram187_right_eq box30328_1_gram188_checked box30328_1_gram189_checked

def box30328_1_gram185 : Tree 12 := .split 4 0x75a6605265b765a7 0 5 (156654255211450) box30328_1_gram186 box30328_1_gram187
theorem box30328_1_gram185_checked : box30328_1_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram185_run box30328_1_gram185_left_eq box30328_1_gram185_right_eq box30328_1_gram186_checked box30328_1_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
