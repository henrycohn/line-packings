module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram732_right.bind (run row27686Orientation.signs 7 0x954143a7a974a4715471a3717031))).map Grid.toRows)
private def box27686_9_gram744_run0 : Option (Grid 12) := box27686_9_gram744_run0Rows.map Grid.ofRows
private theorem box27686_9_gram744_run0_eq : (box27686_9_gram732_right.bind (run row27686Orientation.signs 7 0x954143a7a974a4715471a3717031)) = box27686_9_gram744_run0 := by decide +kernel

private theorem box27686_9_gram744_run : box27686_9_gram732_right.bind (run row27686Orientation.signs 7 0x954143a7a974a4715471a3717031) = box27686_9_gram744_run0 :=
  box27686_9_gram744_run0_eq

private def box27686_9_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram744_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram744_left : Option (Grid 12) := box27686_9_gram744_leftRows.map Grid.ofRows
private theorem box27686_9_gram744_left_eq : splitChild? row27686Orientation.signs box27686_9_gram744_run0 0 0 1 10 (135438415910916) false = box27686_9_gram744_left := by decide +kernel

private def box27686_9_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram744_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram744_right : Option (Grid 12) := box27686_9_gram744_rightRows.map Grid.ofRows
private theorem box27686_9_gram744_right_eq : splitChild? row27686Orientation.signs box27686_9_gram744_run0 0 0 1 10 (135438415910916) true = box27686_9_gram744_right := by decide +kernel

private def box27686_9_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram744_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_9_gram745_run0 : Option (Grid 12) := box27686_9_gram745_run0Rows.map Grid.ofRows
private theorem box27686_9_gram745_run0_eq : (box27686_9_gram744_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_9_gram745_run0 := by decide +kernel

private theorem box27686_9_gram745_run : box27686_9_gram744_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_9_gram745_run0 :=
  box27686_9_gram745_run0_eq

private def box27686_9_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram745_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram745_left : Option (Grid 12) := box27686_9_gram745_leftRows.map Grid.ofRows
private theorem box27686_9_gram745_left_eq : splitChild? row27686Orientation.signs box27686_9_gram745_run0 0 0 3 7 (49173824121917) false = box27686_9_gram745_left := by decide +kernel

private def box27686_9_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram745_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram745_right : Option (Grid 12) := box27686_9_gram745_rightRows.map Grid.ofRows
private theorem box27686_9_gram745_right_eq : splitChild? row27686Orientation.signs box27686_9_gram745_run0 0 0 3 7 (49173824121917) true = box27686_9_gram745_right := by decide +kernel

private def box27686_9_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram745_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_9_gram746_run0 : Option (Grid 12) := box27686_9_gram746_run0Rows.map Grid.ofRows
private theorem box27686_9_gram746_run0_eq : (box27686_9_gram745_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_9_gram746_run0 := by decide +kernel

private theorem box27686_9_gram746_run : box27686_9_gram745_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_9_gram746_run0 :=
  box27686_9_gram746_run0_eq

private def box27686_9_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram746_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram746_left : Option (Grid 12) := box27686_9_gram746_leftRows.map Grid.ofRows
private theorem box27686_9_gram746_left_eq : splitChild? row27686Orientation.signs box27686_9_gram746_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram746_left := by decide +kernel

private def box27686_9_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram746_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram746_right : Option (Grid 12) := box27686_9_gram746_rightRows.map Grid.ofRows
private theorem box27686_9_gram746_right_eq : splitChild? row27686Orientation.signs box27686_9_gram746_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram746_right := by decide +kernel

private def box27686_9_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram746_left.bind (run row27686Orientation.signs 22 0x93a8a39898a3a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_9_gram747_run0 : Option (Grid 12) := box27686_9_gram747_run0Rows.map Grid.ofRows
private theorem box27686_9_gram747_run0_eq : (box27686_9_gram746_left.bind (run row27686Orientation.signs 22 0x93a8a39898a3a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197317031)) = box27686_9_gram747_run0 := by decide +kernel

private theorem box27686_9_gram747_run : box27686_9_gram746_left.bind (run row27686Orientation.signs 22 0x93a8a39898a3a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197317031) = box27686_9_gram747_run0 :=
  box27686_9_gram747_run0_eq

def box27686_9_gram747 : Tree 12 := .close 22 0x93a8a39898a3a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197317031
private theorem box27686_9_gram747_checked : box27686_9_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram746_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram747_run (by decide +kernel)

private def box27686_9_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram746_right.bind (run row27686Orientation.signs 32 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031a490917498a384938193a983978398739871847184a0a94097409140843087a3a2735273a0738073a34197314031327087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_9_gram748_run0 : Option (Grid 12) := box27686_9_gram748_run0Rows.map Grid.ofRows
private theorem box27686_9_gram748_run0_eq : (box27686_9_gram746_right.bind (run row27686Orientation.signs 32 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031a490917498a384938193a983978398739871847184a0a94097409140843087a3a2735273a0738073a34197314031327087a3914375a1a471a371537143717031)) = box27686_9_gram748_run0 := by decide +kernel

private def box27686_9_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram748_run0.bind (run row27686Orientation.signs 32 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031))).map Grid.toRows)
private def box27686_9_gram748_run32 : Option (Grid 12) := box27686_9_gram748_run32Rows.map Grid.ofRows
private theorem box27686_9_gram748_run32_eq : (box27686_9_gram748_run0.bind (run row27686Orientation.signs 32 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031)) = box27686_9_gram748_run32 := by decide +kernel

private def box27686_9_gram748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram748_run32.bind (run row27686Orientation.signs 19 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573))).map Grid.toRows)
private def box27686_9_gram748_run64 : Option (Grid 12) := box27686_9_gram748_run64Rows.map Grid.ofRows
private theorem box27686_9_gram748_run64_eq : (box27686_9_gram748_run32.bind (run row27686Orientation.signs 19 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573)) = box27686_9_gram748_run64 := by decide +kernel

private theorem box27686_9_gram748_run : box27686_9_gram746_right.bind (run row27686Orientation.signs 83 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031a490917498a384938193a983978398739871847184a0a94097409140843087a3a2735273a0738073a34197314031327087a3914375a1a471a371537143717031) = box27686_9_gram748_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031a490917498a384938193a983978398739871847184a0a94097409140843087a3a2735273a0738073a34197314031327087a3914375a1a471a371537143717031 box27686_9_gram748_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031 box27686_9_gram748_run32_eq (box27686_9_gram748_run64_eq))

def box27686_9_gram748 : Tree 12 := .close 83 0xb273b763b7537653b562b3526352b5327532b78163b8b398b19852b6b2659174b2a39783b573637287a1ba81b7818741a341a4909840b398b19884a7b7949174b19397838173807387a187419031a490a9409840b39884a7917497838173807387a187419031a490917498a384938193a983978398739871847184a0a94097409140843087a3a2735273a0738073a34197314031327087a3914375a1a471a371537143717031
private theorem box27686_9_gram748_checked : box27686_9_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram748_run (by decide +kernel)

def box27686_9_gram746 : Tree 12 := .split 3 0x403191434371 1 7 (-76941210275702) box27686_9_gram747 box27686_9_gram748
private theorem box27686_9_gram746_checked : box27686_9_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram745_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram746_run box27686_9_gram746_left_eq box27686_9_gram746_right_eq box27686_9_gram747_checked box27686_9_gram748_checked

private def box27686_9_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram745_right.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_9_gram749_run0 : Option (Grid 12) := box27686_9_gram749_run0Rows.map Grid.ofRows
private theorem box27686_9_gram749_run0_eq : (box27686_9_gram745_right.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_9_gram749_run0 := by decide +kernel

private theorem box27686_9_gram749_run : box27686_9_gram745_right.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_9_gram749_run0 :=
  box27686_9_gram749_run0_eq

private def box27686_9_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram749_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram749_left : Option (Grid 12) := box27686_9_gram749_leftRows.map Grid.ofRows
private theorem box27686_9_gram749_left_eq : splitChild? row27686Orientation.signs box27686_9_gram749_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram749_left := by decide +kernel

private def box27686_9_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram749_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram749_right : Option (Grid 12) := box27686_9_gram749_rightRows.map Grid.ofRows
private theorem box27686_9_gram749_right_eq : splitChild? row27686Orientation.signs box27686_9_gram749_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram749_right := by decide +kernel

private def box27686_9_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram749_left.bind (run row27686Orientation.signs 24 0x913090a4a084917497a38493a98380739871a341403184a0a9409740843087a380a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_9_gram750_run0 : Option (Grid 12) := box27686_9_gram750_run0Rows.map Grid.ofRows
private theorem box27686_9_gram750_run0_eq : (box27686_9_gram749_left.bind (run row27686Orientation.signs 24 0x913090a4a084917497a38493a98380739871a341403184a0a9409740843087a380a3a0739143a471a371437197317031)) = box27686_9_gram750_run0 := by decide +kernel

private theorem box27686_9_gram750_run : box27686_9_gram749_left.bind (run row27686Orientation.signs 24 0x913090a4a084917497a38493a98380739871a341403184a0a9409740843087a380a3a0739143a471a371437197317031) = box27686_9_gram750_run0 :=
  box27686_9_gram750_run0_eq

def box27686_9_gram750 : Tree 12 := .close 24 0x913090a4a084917497a38493a98380739871a341403184a0a9409740843087a380a3a0739143a471a371437197317031
private theorem box27686_9_gram750_checked : box27686_9_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram750_run (by decide +kernel)

private def box27686_9_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram749_right.bind (run row27686Orientation.signs 32 0x7152753252b6b2a3b573a27352732173ba81b7813270b398b198a387b7949174b1939783987387a18741b398917498a384938193a98397839873847184a0a940974091408430981087a3a0738073a341403187a3914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_9_gram751_run0 : Option (Grid 12) := box27686_9_gram751_run0Rows.map Grid.ofRows
private theorem box27686_9_gram751_run0_eq : (box27686_9_gram749_right.bind (run row27686Orientation.signs 32 0x7152753252b6b2a3b573a27352732173ba81b7813270b398b198a387b7949174b1939783987387a18741b398917498a384938193a98397839873847184a0a940974091408430981087a3a0738073a341403187a3914375a1a471a371437197317031)) = box27686_9_gram751_run0 := by decide +kernel

private def box27686_9_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram751_run0.bind (run row27686Orientation.signs 17 0x7152753252b6b2a3b573a27352732173ba81b7813270b398b198a387b7949174b193))).map Grid.toRows)
private def box27686_9_gram751_run32 : Option (Grid 12) := box27686_9_gram751_run32Rows.map Grid.ofRows
private theorem box27686_9_gram751_run32_eq : (box27686_9_gram751_run0.bind (run row27686Orientation.signs 17 0x7152753252b6b2a3b573a27352732173ba81b7813270b398b198a387b7949174b193)) = box27686_9_gram751_run32 := by decide +kernel

private theorem box27686_9_gram751_run : box27686_9_gram749_right.bind (run row27686Orientation.signs 49 0x7152753252b6b2a3b573a27352732173ba81b7813270b398b198a387b7949174b1939783987387a18741b398917498a384938193a98397839873847184a0a940974091408430981087a3a0738073a341403187a3914375a1a471a371437197317031) = box27686_9_gram751_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x7152753252b6b2a3b573a27352732173ba81b7813270b398b198a387b7949174b1939783987387a18741b398917498a384938193a98397839873847184a0a940974091408430981087a3a0738073a341403187a3914375a1a471a371437197317031 box27686_9_gram751_run0_eq (box27686_9_gram751_run32_eq)

def box27686_9_gram751 : Tree 12 := .close 49 0x7152753252b6b2a3b573a27352732173ba81b7813270b398b198a387b7949174b1939783987387a18741b398917498a384938193a98397839873847184a0a940974091408430981087a3a0738073a341403187a3914375a1a471a371437197317031
private theorem box27686_9_gram751_checked : box27686_9_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram749_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram751_run (by decide +kernel)

def box27686_9_gram749 : Tree 12 := .split 3 0x403191434371 1 7 (-76941210275702) box27686_9_gram750 box27686_9_gram751
private theorem box27686_9_gram749_checked : box27686_9_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram745_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram749_run box27686_9_gram749_left_eq box27686_9_gram749_right_eq box27686_9_gram750_checked box27686_9_gram751_checked

def box27686_9_gram745 : Tree 12 := .split 3 0xa051507375a1 3 7 (49173824121917) box27686_9_gram746 box27686_9_gram749
private theorem box27686_9_gram745_checked : box27686_9_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram744_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram745_run box27686_9_gram745_left_eq box27686_9_gram745_right_eq box27686_9_gram746_checked box27686_9_gram749_checked

private theorem box27686_9_gram752_run : box27686_9_gram744_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram744_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram744_right

private def box27686_9_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram744_right 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram752_left : Option (Grid 12) := box27686_9_gram752_leftRows.map Grid.ofRows
private theorem box27686_9_gram752_left_eq : splitChild? row27686Orientation.signs box27686_9_gram744_right 0 0 3 7 (49173824121917) false = box27686_9_gram752_left := by decide +kernel

private def box27686_9_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram744_right 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram752_right : Option (Grid 12) := box27686_9_gram752_rightRows.map Grid.ofRows
private theorem box27686_9_gram752_right_eq : splitChild? row27686Orientation.signs box27686_9_gram744_right 0 0 3 7 (49173824121917) true = box27686_9_gram752_right := by decide +kernel

private def box27686_9_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram752_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_9_gram753_run0 : Option (Grid 12) := box27686_9_gram753_run0Rows.map Grid.ofRows
private theorem box27686_9_gram753_run0_eq : (box27686_9_gram752_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_9_gram753_run0 := by decide +kernel

private theorem box27686_9_gram753_run : box27686_9_gram752_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_9_gram753_run0 :=
  box27686_9_gram753_run0_eq

private def box27686_9_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram753_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram753_left : Option (Grid 12) := box27686_9_gram753_leftRows.map Grid.ofRows
private theorem box27686_9_gram753_left_eq : splitChild? row27686Orientation.signs box27686_9_gram753_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram753_left := by decide +kernel

private def box27686_9_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram753_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram753_right : Option (Grid 12) := box27686_9_gram753_rightRows.map Grid.ofRows
private theorem box27686_9_gram753_right_eq : splitChild? row27686Orientation.signs box27686_9_gram753_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram753_right := by decide +kernel

private def box27686_9_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram753_left.bind (run row27686Orientation.signs 25 0x879398408493a9409840974084a787a39273a073807363725371a3414031327087a38493507375a1a471a371437197317031))).map Grid.toRows)
private def box27686_9_gram754_run0 : Option (Grid 12) := box27686_9_gram754_run0Rows.map Grid.ofRows
private theorem box27686_9_gram754_run0_eq : (box27686_9_gram753_left.bind (run row27686Orientation.signs 25 0x879398408493a9409840974084a787a39273a073807363725371a3414031327087a38493507375a1a471a371437197317031)) = box27686_9_gram754_run0 := by decide +kernel

private theorem box27686_9_gram754_run : box27686_9_gram753_left.bind (run row27686Orientation.signs 25 0x879398408493a9409840974084a787a39273a073807363725371a3414031327087a38493507375a1a471a371437197317031) = box27686_9_gram754_run0 :=
  box27686_9_gram754_run0_eq

private def box27686_9_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram754_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram754_left : Option (Grid 12) := box27686_9_gram754_leftRows.map Grid.ofRows
private theorem box27686_9_gram754_left_eq : splitChild? row27686Orientation.signs box27686_9_gram754_run0 0 0 1 10 (147137857037959) false = box27686_9_gram754_left := by decide +kernel

private def box27686_9_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram754_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram754_right : Option (Grid 12) := box27686_9_gram754_rightRows.map Grid.ofRows
private theorem box27686_9_gram754_right_eq : splitChild? row27686Orientation.signs box27686_9_gram754_run0 0 0 1 10 (147137857037959) true = box27686_9_gram754_right := by decide +kernel

private def box27686_9_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram754_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a94087a390a3a983a471a371a051))).map Grid.toRows)
private def box27686_9_gram755_run0 : Option (Grid 12) := box27686_9_gram755_run0Rows.map Grid.ofRows
private theorem box27686_9_gram755_run0_eq : (box27686_9_gram754_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a94087a390a3a983a471a371a051)) = box27686_9_gram755_run0 := by decide +kernel

private theorem box27686_9_gram755_run : box27686_9_gram754_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a94087a390a3a983a471a371a051) = box27686_9_gram755_run0 :=
  box27686_9_gram755_run0_eq

def box27686_9_gram755 : Tree 12 := .close 12 0x93a898a3a9839873a341a94087a390a3a983a471a371a051
private theorem box27686_9_gram755_checked : box27686_9_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram755_run (by decide +kernel)

private def box27686_9_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram754_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a58193987395738273217396719571a621862132a0a9409740914061a597a387a390a38193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a787a392a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram756_run0 : Option (Grid 12) := box27686_9_gram756_run0Rows.map Grid.ofRows
private theorem box27686_9_gram756_run0_eq : (box27686_9_gram754_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a58193987395738273217396719571a621862132a0a9409740914061a597a387a390a38193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a787a392a390a3a983a2735273a07375a1a471a051a341)) = box27686_9_gram756_run0 := by decide +kernel

private def box27686_9_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram756_run0.bind (run row27686Orientation.signs 24 0x8162826186b996b896a561a58193987395738273217396719571a621862132a0a9409740914061a597a387a390a38193))).map Grid.toRows)
private def box27686_9_gram756_run32 : Option (Grid 12) := box27686_9_gram756_run32Rows.map Grid.ofRows
private theorem box27686_9_gram756_run32_eq : (box27686_9_gram756_run0.bind (run row27686Orientation.signs 24 0x8162826186b996b896a561a58193987395738273217396719571a621862132a0a9409740914061a597a387a390a38193)) = box27686_9_gram756_run32 := by decide +kernel

private theorem box27686_9_gram756_run : box27686_9_gram754_right.bind (run row27686Orientation.signs 56 0x8162826186b996b896a561a58193987395738273217396719571a621862132a0a9409740914061a597a387a390a38193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a787a392a390a3a983a2735273a07375a1a471a051a341) = box27686_9_gram756_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8162826186b996b896a561a58193987395738273217396719571a621862132a0a9409740914061a597a387a390a38193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a787a392a390a3a983a2735273a07375a1a471a051a341 box27686_9_gram756_run0_eq (box27686_9_gram756_run32_eq)

def box27686_9_gram756 : Tree 12 := .close 56 0x8162826186b996b896a561a58193987395738273217396719571a621862132a0a9409740914061a597a387a390a38193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a787a392a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_9_gram756_checked : box27686_9_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram754_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram756_run (by decide +kernel)

def box27686_9_gram754 : Tree 12 := .split 25 0x879398408493a9409840974084a787a39273a073807363725371a3414031327087a38493507375a1a471a371437197317031 1 10 (147137857037959) box27686_9_gram755 box27686_9_gram756
private theorem box27686_9_gram754_checked : box27686_9_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram753_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram754_run box27686_9_gram754_left_eq box27686_9_gram754_right_eq box27686_9_gram755_checked box27686_9_gram756_checked

private def box27686_9_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram753_right.bind (run row27686Orientation.signs 32 0x86b998b6967186b961a59671a6218621762161a5a6219840974061a5849376a29731a6219840914061a5a621a94061a5a62161a582738073a653635284a787a3a27352732173a07363725371a34140313270914375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram757_run0 : Option (Grid 12) := box27686_9_gram757_run0Rows.map Grid.ofRows
private theorem box27686_9_gram757_run0_eq : (box27686_9_gram753_right.bind (run row27686Orientation.signs 32 0x86b998b6967186b961a59671a6218621762161a5a6219840974061a5849376a29731a6219840914061a5a621a94061a5a62161a582738073a653635284a787a3a27352732173a07363725371a34140313270914375a1a471a37143717031)) = box27686_9_gram757_run0 := by decide +kernel

private def box27686_9_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram757_run0.bind (run row27686Orientation.signs 15 0x86b998b6967186b961a59671a6218621762161a5a6219840974061a58493))).map Grid.toRows)
private def box27686_9_gram757_run32 : Option (Grid 12) := box27686_9_gram757_run32Rows.map Grid.ofRows
private theorem box27686_9_gram757_run32_eq : (box27686_9_gram757_run0.bind (run row27686Orientation.signs 15 0x86b998b6967186b961a59671a6218621762161a5a6219840974061a58493)) = box27686_9_gram757_run32 := by decide +kernel

private theorem box27686_9_gram757_run : box27686_9_gram753_right.bind (run row27686Orientation.signs 47 0x86b998b6967186b961a59671a6218621762161a5a6219840974061a5849376a29731a6219840914061a5a621a94061a5a62161a582738073a653635284a787a3a27352732173a07363725371a34140313270914375a1a471a37143717031) = box27686_9_gram757_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b998b6967186b961a59671a6218621762161a5a6219840974061a5849376a29731a6219840914061a5a621a94061a5a62161a582738073a653635284a787a3a27352732173a07363725371a34140313270914375a1a471a37143717031 box27686_9_gram757_run0_eq (box27686_9_gram757_run32_eq)

private def box27686_9_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram757_run32 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram757_left : Option (Grid 12) := box27686_9_gram757_leftRows.map Grid.ofRows
private theorem box27686_9_gram757_left_eq : splitChild? row27686Orientation.signs box27686_9_gram757_run32 0 0 1 10 (147137857037959) false = box27686_9_gram757_left := by decide +kernel

private def box27686_9_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram757_run32 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram757_right : Option (Grid 12) := box27686_9_gram757_rightRows.map Grid.ofRows
private theorem box27686_9_gram757_right_eq : splitChild? row27686Orientation.signs box27686_9_gram757_run32 0 0 1 10 (147137857037959) true = box27686_9_gram757_right := by decide +kernel

private def box27686_9_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram757_left.bind (run row27686Orientation.signs 19 0x409898b698738073967186718471984086b984a798b661a597a387a380a3a983a371a341a621))).map Grid.toRows)
private def box27686_9_gram758_run0 : Option (Grid 12) := box27686_9_gram758_run0Rows.map Grid.ofRows
private theorem box27686_9_gram758_run0_eq : (box27686_9_gram757_left.bind (run row27686Orientation.signs 19 0x409898b698738073967186718471984086b984a798b661a597a387a380a3a983a371a341a621)) = box27686_9_gram758_run0 := by decide +kernel

private theorem box27686_9_gram758_run : box27686_9_gram757_left.bind (run row27686Orientation.signs 19 0x409898b698738073967186718471984086b984a798b661a597a387a380a3a983a371a341a621) = box27686_9_gram758_run0 :=
  box27686_9_gram758_run0_eq

def box27686_9_gram758 : Tree 12 := .close 19 0x409898b698738073967186718471984086b984a798b661a597a387a380a3a983a371a341a621
private theorem box27686_9_gram758_checked : box27686_9_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram757_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram758_run (by decide +kernel)

private def box27686_9_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram757_right.bind (run row27686Orientation.signs 32 0x98b69873873296718261973186219740914086b998b661a587a382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a182a1a471a651a341a621))).map Grid.toRows)
private def box27686_9_gram759_run0 : Option (Grid 12) := box27686_9_gram759_run0Rows.map Grid.ofRows
private theorem box27686_9_gram759_run0_eq : (box27686_9_gram757_right.bind (run row27686Orientation.signs 32 0x98b69873873296718261973186219740914086b998b661a587a382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a182a1a471a651a341a621)) = box27686_9_gram759_run0 := by decide +kernel

private def box27686_9_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram759_run0.bind (run row27686Orientation.signs 5 0x98b69873873296718261))).map Grid.toRows)
private def box27686_9_gram759_run32 : Option (Grid 12) := box27686_9_gram759_run32Rows.map Grid.ofRows
private theorem box27686_9_gram759_run32_eq : (box27686_9_gram759_run0.bind (run row27686Orientation.signs 5 0x98b69873873296718261)) = box27686_9_gram759_run32 := by decide +kernel

private theorem box27686_9_gram759_run : box27686_9_gram757_right.bind (run row27686Orientation.signs 37 0x98b69873873296718261973186219740914086b998b661a587a382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a182a1a471a651a341a621) = box27686_9_gram759_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69873873296718261973186219740914086b998b661a587a382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a182a1a471a651a341a621 box27686_9_gram759_run0_eq (box27686_9_gram759_run32_eq)

def box27686_9_gram759 : Tree 12 := .close 37 0x98b69873873296718261973186219740914086b998b661a587a382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a182a1a471a651a341a621
private theorem box27686_9_gram759_checked : box27686_9_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram759_run (by decide +kernel)

def box27686_9_gram757 : Tree 12 := .split 47 0x86b998b6967186b961a59671a6218621762161a5a6219840974061a5849376a29731a6219840914061a5a621a94061a5a62161a582738073a653635284a787a3a27352732173a07363725371a34140313270914375a1a471a37143717031 1 10 (147137857037959) box27686_9_gram758 box27686_9_gram759
private theorem box27686_9_gram757_checked : box27686_9_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram753_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram757_run box27686_9_gram757_left_eq box27686_9_gram757_right_eq box27686_9_gram758_checked box27686_9_gram759_checked

def box27686_9_gram753 : Tree 12 := .split 2 0x91434371 1 7 (-76941210275702) box27686_9_gram754 box27686_9_gram757
private theorem box27686_9_gram753_checked : box27686_9_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram752_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram753_run box27686_9_gram753_left_eq box27686_9_gram753_right_eq box27686_9_gram754_checked box27686_9_gram757_checked

private theorem box27686_9_gram760_run : box27686_9_gram752_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram752_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram752_right

private def box27686_9_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram752_right 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram760_left : Option (Grid 12) := box27686_9_gram760_leftRows.map Grid.ofRows
private theorem box27686_9_gram760_left_eq : splitChild? row27686Orientation.signs box27686_9_gram752_right 0 0 1 7 (-76941210275702) false = box27686_9_gram760_left := by decide +kernel

private def box27686_9_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram752_right 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram760_right : Option (Grid 12) := box27686_9_gram760_rightRows.map Grid.ofRows
private theorem box27686_9_gram760_right_eq : splitChild? row27686Orientation.signs box27686_9_gram752_right 0 0 1 7 (-76941210275702) true = box27686_9_gram760_right := by decide +kernel

private def box27686_9_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram760_left.bind (run row27686Orientation.signs 15 0xa940984084a787a384939273a0734031327080735073a471a37143717031))).map Grid.toRows)
private def box27686_9_gram761_run0 : Option (Grid 12) := box27686_9_gram761_run0Rows.map Grid.ofRows
private theorem box27686_9_gram761_run0_eq : (box27686_9_gram760_left.bind (run row27686Orientation.signs 15 0xa940984084a787a384939273a0734031327080735073a471a37143717031)) = box27686_9_gram761_run0 := by decide +kernel

private theorem box27686_9_gram761_run : box27686_9_gram760_left.bind (run row27686Orientation.signs 15 0xa940984084a787a384939273a0734031327080735073a471a37143717031) = box27686_9_gram761_run0 :=
  box27686_9_gram761_run0_eq

private def box27686_9_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram761_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram761_left : Option (Grid 12) := box27686_9_gram761_leftRows.map Grid.ofRows
private theorem box27686_9_gram761_left_eq : splitChild? row27686Orientation.signs box27686_9_gram761_run0 0 0 1 10 (147137857037959) false = box27686_9_gram761_left := by decide +kernel

private def box27686_9_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram761_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram761_right : Option (Grid 12) := box27686_9_gram761_rightRows.map Grid.ofRows
private theorem box27686_9_gram761_right_eq : splitChild? row27686Orientation.signs box27686_9_gram761_run0 0 0 1 10 (147137857037959) true = box27686_9_gram761_right := by decide +kernel

private def box27686_9_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram761_left.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a9409840974084a797a387a3a471a051a341))).map Grid.toRows)
private def box27686_9_gram762_run0 : Option (Grid 12) := box27686_9_gram762_run0Rows.map Grid.ofRows
private theorem box27686_9_gram762_run0_eq : (box27686_9_gram761_left.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a9409840974084a797a387a3a471a051a341)) = box27686_9_gram762_run0 := by decide +kernel

private theorem box27686_9_gram762_run : box27686_9_gram761_left.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a9409840974084a797a387a3a471a051a341) = box27686_9_gram762_run0 :=
  box27686_9_gram762_run0_eq

def box27686_9_gram762 : Tree 12 := .close 14 0x93a898a3a9839873a341a9409840974084a797a387a3a471a051a341
private theorem box27686_9_gram762_checked : box27686_9_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram762_run (by decide +kernel)

private def box27686_9_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram761_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a390a3a9839873a273a34132a0a9409840974084a743a797a387a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram763_run0 : Option (Grid 12) := box27686_9_gram763_run0Rows.map Grid.ofRows
private theorem box27686_9_gram763_run0_eq : (box27686_9_gram761_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a390a3a9839873a273a34132a0a9409840974084a743a797a387a390a3a983a273a07375a1a471a051a341)) = box27686_9_gram763_run0 := by decide +kernel

private def box27686_9_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram763_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_9_gram763_run32 : Option (Grid 12) := box27686_9_gram763_run32Rows.map Grid.ofRows
private theorem box27686_9_gram763_run32_eq : (box27686_9_gram763_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_9_gram763_run32 := by decide +kernel

private theorem box27686_9_gram763_run : box27686_9_gram761_right.bind (run row27686Orientation.signs 33 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a390a3a9839873a273a34132a0a9409840974084a743a797a387a390a3a983a273a07375a1a471a051a341) = box27686_9_gram763_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a390a3a9839873a273a34132a0a9409840974084a743a797a387a390a3a983a273a07375a1a471a051a341 box27686_9_gram763_run0_eq (box27686_9_gram763_run32_eq)

def box27686_9_gram763 : Tree 12 := .close 33 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a390a3a9839873a273a34132a0a9409840974084a743a797a387a390a3a983a273a07375a1a471a051a341
private theorem box27686_9_gram763_checked : box27686_9_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram763_run (by decide +kernel)

def box27686_9_gram761 : Tree 12 := .split 15 0xa940984084a787a384939273a0734031327080735073a471a37143717031 1 10 (147137857037959) box27686_9_gram762 box27686_9_gram763
private theorem box27686_9_gram761_checked : box27686_9_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram761_run box27686_9_gram761_left_eq box27686_9_gram761_right_eq box27686_9_gram762_checked box27686_9_gram763_checked

private def box27686_9_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram760_right.bind (run row27686Orientation.signs 16 0x9740914097412173a07363725371a341403132705073914375a1a47143717031))).map Grid.toRows)
private def box27686_9_gram764_run0 : Option (Grid 12) := box27686_9_gram764_run0Rows.map Grid.ofRows
private theorem box27686_9_gram764_run0_eq : (box27686_9_gram760_right.bind (run row27686Orientation.signs 16 0x9740914097412173a07363725371a341403132705073914375a1a47143717031)) = box27686_9_gram764_run0 := by decide +kernel

private theorem box27686_9_gram764_run : box27686_9_gram760_right.bind (run row27686Orientation.signs 16 0x9740914097412173a07363725371a341403132705073914375a1a47143717031) = box27686_9_gram764_run0 :=
  box27686_9_gram764_run0_eq

private def box27686_9_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram764_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram764_left : Option (Grid 12) := box27686_9_gram764_leftRows.map Grid.ofRows
private theorem box27686_9_gram764_left_eq : splitChild? row27686Orientation.signs box27686_9_gram764_run0 0 0 1 10 (147137857037959) false = box27686_9_gram764_left := by decide +kernel

private def box27686_9_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram764_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram764_right : Option (Grid 12) := box27686_9_gram764_rightRows.map Grid.ofRows
private theorem box27686_9_gram764_right_eq : splitChild? row27686Orientation.signs box27686_9_gram764_run0 0 0 1 10 (147137857037959) true = box27686_9_gram764_right := by decide +kernel

private def box27686_9_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram764_left.bind (run row27686Orientation.signs 32 0x97617621762060a996b861a598a3a98397839873a341a6218621974043a761a587a382a390a38193a9839873a2738273a65363525371a341a940984084a743a7a67587a380a3527375a1a471a371a051a341))).map Grid.toRows)
private def box27686_9_gram765_run0 : Option (Grid 12) := box27686_9_gram765_run0Rows.map Grid.ofRows
private theorem box27686_9_gram765_run0_eq : (box27686_9_gram764_left.bind (run row27686Orientation.signs 32 0x97617621762060a996b861a598a3a98397839873a341a6218621974043a761a587a382a390a38193a9839873a2738273a65363525371a341a940984084a743a7a67587a380a3527375a1a471a371a051a341)) = box27686_9_gram765_run0 := by decide +kernel

private def box27686_9_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram765_run0.bind (run row27686Orientation.signs 9 0x97617621762060a996b861a598a3a9839783))).map Grid.toRows)
private def box27686_9_gram765_run32 : Option (Grid 12) := box27686_9_gram765_run32Rows.map Grid.ofRows
private theorem box27686_9_gram765_run32_eq : (box27686_9_gram765_run0.bind (run row27686Orientation.signs 9 0x97617621762060a996b861a598a3a9839783)) = box27686_9_gram765_run32 := by decide +kernel

private theorem box27686_9_gram765_run : box27686_9_gram764_left.bind (run row27686Orientation.signs 41 0x97617621762060a996b861a598a3a98397839873a341a6218621974043a761a587a382a390a38193a9839873a2738273a65363525371a341a940984084a743a7a67587a380a3527375a1a471a371a051a341) = box27686_9_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x97617621762060a996b861a598a3a98397839873a341a6218621974043a761a587a382a390a38193a9839873a2738273a65363525371a341a940984084a743a7a67587a380a3527375a1a471a371a051a341 box27686_9_gram765_run0_eq (box27686_9_gram765_run32_eq)

def box27686_9_gram765 : Tree 12 := .close 41 0x97617621762060a996b861a598a3a98397839873a341a6218621974043a761a587a382a390a38193a9839873a2738273a65363525371a341a940984084a743a7a67587a380a3527375a1a471a371a051a341
private theorem box27686_9_gram765_checked : box27686_9_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram764_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram765_run (by decide +kernel)

private def box27686_9_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram764_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a582a3a98398738273967195719741a62132a0a94098409740914084a761a587a3a27321738073a65376539143904363525371a341403132a043a7a67587a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram766_run0 : Option (Grid 12) := box27686_9_gram766_run0Rows.map Grid.ofRows
private theorem box27686_9_gram766_run0_eq : (box27686_9_gram764_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a582a3a98398738273967195719741a62132a0a94098409740914084a761a587a3a27321738073a65376539143904363525371a341403132a043a7a67587a3a2735273a07375a1a471a051a341)) = box27686_9_gram766_run0 := by decide +kernel

private def box27686_9_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram766_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996a561a582a3a9839873827396719571))).map Grid.toRows)
private def box27686_9_gram766_run32 : Option (Grid 12) := box27686_9_gram766_run32Rows.map Grid.ofRows
private theorem box27686_9_gram766_run32_eq : (box27686_9_gram766_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996a561a582a3a9839873827396719571)) = box27686_9_gram766_run32 := by decide +kernel

private theorem box27686_9_gram766_run : box27686_9_gram764_right.bind (run row27686Orientation.signs 45 0x98b696718621762186b996a561a582a3a98398738273967195719741a62132a0a94098409740914084a761a587a3a27321738073a65376539143904363525371a341403132a043a7a67587a3a2735273a07375a1a471a051a341) = box27686_9_gram766_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696718621762186b996a561a582a3a98398738273967195719741a62132a0a94098409740914084a761a587a3a27321738073a65376539143904363525371a341403132a043a7a67587a3a2735273a07375a1a471a051a341 box27686_9_gram766_run0_eq (box27686_9_gram766_run32_eq)

def box27686_9_gram766 : Tree 12 := .close 45 0x98b696718621762186b996a561a582a3a98398738273967195719741a62132a0a94098409740914084a761a587a3a27321738073a65376539143904363525371a341403132a043a7a67587a3a2735273a07375a1a471a051a341
private theorem box27686_9_gram766_checked : box27686_9_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram764_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram766_run (by decide +kernel)

def box27686_9_gram764 : Tree 12 := .split 16 0x9740914097412173a07363725371a341403132705073914375a1a47143717031 1 10 (147137857037959) box27686_9_gram765 box27686_9_gram766
private theorem box27686_9_gram764_checked : box27686_9_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram760_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram764_run box27686_9_gram764_left_eq box27686_9_gram764_right_eq box27686_9_gram765_checked box27686_9_gram766_checked

def box27686_9_gram760 : Tree 12 := .split 0 0x0 1 7 (-76941210275702) box27686_9_gram761 box27686_9_gram764
private theorem box27686_9_gram760_checked : box27686_9_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram752_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram760_run box27686_9_gram760_left_eq box27686_9_gram760_right_eq box27686_9_gram761_checked box27686_9_gram764_checked

def box27686_9_gram752 : Tree 12 := .split 0 0x0 3 7 (49173824121917) box27686_9_gram753 box27686_9_gram760
private theorem box27686_9_gram752_checked : box27686_9_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram744_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram752_run box27686_9_gram752_left_eq box27686_9_gram752_right_eq box27686_9_gram753_checked box27686_9_gram760_checked

def box27686_9_gram744 : Tree 12 := .split 7 0x954143a7a974a4715471a3717031 1 10 (135438415910916) box27686_9_gram745 box27686_9_gram752
theorem box27686_9_gram744_checked : box27686_9_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram744_run box27686_9_gram744_left_eq box27686_9_gram744_right_eq box27686_9_gram745_checked box27686_9_gram752_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
