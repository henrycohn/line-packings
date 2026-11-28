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
private def box27686_26_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram382_left.bind (run row27686Orientation.signs 7 0xa93140319574914354a1a4714371))).map Grid.toRows)
private def box27686_26_gram383_run0 : Option (Grid 12) := box27686_26_gram383_run0Rows.map Grid.ofRows
private theorem box27686_26_gram383_run0_eq : (box27686_26_gram382_left.bind (run row27686Orientation.signs 7 0xa93140319574914354a1a4714371)) = box27686_26_gram383_run0 := by decide +kernel

private theorem box27686_26_gram383_run : box27686_26_gram382_left.bind (run row27686Orientation.signs 7 0xa93140319574914354a1a4714371) = box27686_26_gram383_run0 :=
  box27686_26_gram383_run0_eq

private def box27686_26_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram383_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram383_left : Option (Grid 12) := box27686_26_gram383_leftRows.map Grid.ofRows
private theorem box27686_26_gram383_left_eq : splitChild? row27686Orientation.signs box27686_26_gram383_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram383_left := by decide +kernel

private def box27686_26_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram383_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram383_right : Option (Grid 12) := box27686_26_gram383_rightRows.map Grid.ofRows
private theorem box27686_26_gram383_right_eq : splitChild? row27686Orientation.signs box27686_26_gram383_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram383_right := by decide +kernel

private def box27686_26_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram383_left.bind (run row27686Orientation.signs 5 0x403187a3a37143717031))).map Grid.toRows)
private def box27686_26_gram384_run0 : Option (Grid 12) := box27686_26_gram384_run0Rows.map Grid.ofRows
private theorem box27686_26_gram384_run0_eq : (box27686_26_gram383_left.bind (run row27686Orientation.signs 5 0x403187a3a37143717031)) = box27686_26_gram384_run0 := by decide +kernel

private theorem box27686_26_gram384_run : box27686_26_gram383_left.bind (run row27686Orientation.signs 5 0x403187a3a37143717031) = box27686_26_gram384_run0 :=
  box27686_26_gram384_run0_eq

private def box27686_26_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram384_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram384_left : Option (Grid 12) := box27686_26_gram384_leftRows.map Grid.ofRows
private theorem box27686_26_gram384_left_eq : splitChild? row27686Orientation.signs box27686_26_gram384_run0 0 0 1 10 (106910469005980) false = box27686_26_gram384_left := by decide +kernel

private def box27686_26_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram384_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram384_right : Option (Grid 12) := box27686_26_gram384_rightRows.map Grid.ofRows
private theorem box27686_26_gram384_right_eq : splitChild? row27686Orientation.signs box27686_26_gram384_run0 0 0 1 10 (106910469005980) true = box27686_26_gram384_right := by decide +kernel

private def box27686_26_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram384_left.bind (run row27686Orientation.signs 17 0x7193978387a1917481748493978387a1981091749783817387a198108173807387a1))).map Grid.toRows)
private def box27686_26_gram385_run0 : Option (Grid 12) := box27686_26_gram385_run0Rows.map Grid.ofRows
private theorem box27686_26_gram385_run0_eq : (box27686_26_gram384_left.bind (run row27686Orientation.signs 17 0x7193978387a1917481748493978387a1981091749783817387a198108173807387a1)) = box27686_26_gram385_run0 := by decide +kernel

private theorem box27686_26_gram385_run : box27686_26_gram384_left.bind (run row27686Orientation.signs 17 0x7193978387a1917481748493978387a1981091749783817387a198108173807387a1) = box27686_26_gram385_run0 :=
  box27686_26_gram385_run0_eq

def box27686_26_gram385 : Tree 12 := .close 17 0x7193978387a1917481748493978387a1981091749783817387a198108173807387a1
private theorem box27686_26_gram385_checked : box27686_26_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram385_run (by decide +kernel)

private def box27686_26_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram384_right.bind (run row27686Orientation.signs 10 0x857387a15371a94087a3a07375a1a471a371a041))).map Grid.toRows)
private def box27686_26_gram386_run0 : Option (Grid 12) := box27686_26_gram386_run0Rows.map Grid.ofRows
private theorem box27686_26_gram386_run0_eq : (box27686_26_gram384_right.bind (run row27686Orientation.signs 10 0x857387a15371a94087a3a07375a1a471a371a041)) = box27686_26_gram386_run0 := by decide +kernel

private theorem box27686_26_gram386_run : box27686_26_gram384_right.bind (run row27686Orientation.signs 10 0x857387a15371a94087a3a07375a1a471a371a041) = box27686_26_gram386_run0 :=
  box27686_26_gram386_run0_eq

private def box27686_26_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram386_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram386_left : Option (Grid 12) := box27686_26_gram386_leftRows.map Grid.ofRows
private theorem box27686_26_gram386_left_eq : splitChild? row27686Orientation.signs box27686_26_gram386_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram386_left := by decide +kernel

private def box27686_26_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram386_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram386_right : Option (Grid 12) := box27686_26_gram386_rightRows.map Grid.ofRows
private theorem box27686_26_gram386_right_eq : splitChild? row27686Orientation.signs box27686_26_gram386_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram386_right := by decide +kernel

private def box27686_26_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram386_left.bind (run row27686Orientation.signs 28 0xa08480a38493809198718471a341a0414031a490a9409740a094917497a387a390a38493a983a0739853954354a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram387_run0 : Option (Grid 12) := box27686_26_gram387_run0Rows.map Grid.ofRows
private theorem box27686_26_gram387_run0_eq : (box27686_26_gram386_left.bind (run row27686Orientation.signs 28 0xa08480a38493809198718471a341a0414031a490a9409740a094917497a387a390a38493a983a0739853954354a1a471a371537143717031)) = box27686_26_gram387_run0 := by decide +kernel

private theorem box27686_26_gram387_run : box27686_26_gram386_left.bind (run row27686Orientation.signs 28 0xa08480a38493809198718471a341a0414031a490a9409740a094917497a387a390a38493a983a0739853954354a1a471a371537143717031) = box27686_26_gram387_run0 :=
  box27686_26_gram387_run0_eq

def box27686_26_gram387 : Tree 12 := .close 28 0xa08480a38493809198718471a341a0414031a490a9409740a094917497a387a390a38493a983a0739853954354a1a471a371537143717031
private theorem box27686_26_gram387_checked : box27686_26_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram386_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram387_run (by decide +kernel)

private def box27686_26_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram386_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b571b398b198917498a3b193b783a341a490a940b398b794a094b18490a387938493a98397839873a041403132709840974087a390a380a38493a9839853954375a154a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_26_gram388_run0 : Option (Grid 12) := box27686_26_gram388_run0Rows.map Grid.ofRows
private theorem box27686_26_gram388_run0_eq : (box27686_26_gram386_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b571b398b198917498a3b193b783a341a490a940b398b794a094b18490a387938493a98397839873a041403132709840974087a390a380a38493a9839853954375a154a1a471a3715371437197417031)) = box27686_26_gram388_run0 := by decide +kernel

private def box27686_26_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram388_run0.bind (run row27686Orientation.signs 13 0x52b6b573b2735273b753b571b398b198917498a3b193b783a341))).map Grid.toRows)
private def box27686_26_gram388_run32 : Option (Grid 12) := box27686_26_gram388_run32Rows.map Grid.ofRows
private theorem box27686_26_gram388_run32_eq : (box27686_26_gram388_run0.bind (run row27686Orientation.signs 13 0x52b6b573b2735273b753b571b398b198917498a3b193b783a341)) = box27686_26_gram388_run32 := by decide +kernel

private theorem box27686_26_gram388_run : box27686_26_gram386_right.bind (run row27686Orientation.signs 45 0x52b6b573b2735273b753b571b398b198917498a3b193b783a341a490a940b398b794a094b18490a387938493a98397839873a041403132709840974087a390a380a38493a9839853954375a154a1a471a3715371437197417031) = box27686_26_gram388_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b573b2735273b753b571b398b198917498a3b193b783a341a490a940b398b794a094b18490a387938493a98397839873a041403132709840974087a390a380a38493a9839853954375a154a1a471a3715371437197417031 box27686_26_gram388_run0_eq (box27686_26_gram388_run32_eq)

def box27686_26_gram388 : Tree 12 := .close 45 0x52b6b573b2735273b753b571b398b198917498a3b193b783a341a490a940b398b794a094b18490a387938493a98397839873a041403132709840974087a390a380a38493a9839853954375a154a1a471a3715371437197417031
private theorem box27686_26_gram388_checked : box27686_26_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram386_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram388_run (by decide +kernel)

def box27686_26_gram386 : Tree 12 := .split 10 0x857387a15371a94087a3a07375a1a471a371a041 1 7 (-106910469005981) box27686_26_gram387 box27686_26_gram388
private theorem box27686_26_gram386_checked : box27686_26_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram384_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram386_run box27686_26_gram386_left_eq box27686_26_gram386_right_eq box27686_26_gram387_checked box27686_26_gram388_checked

def box27686_26_gram384 : Tree 12 := .split 5 0x403187a3a37143717031 1 10 (106910469005980) box27686_26_gram385 box27686_26_gram386
private theorem box27686_26_gram384_checked : box27686_26_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram383_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram384_run box27686_26_gram384_left_eq box27686_26_gram384_right_eq box27686_26_gram385_checked box27686_26_gram386_checked

private def box27686_26_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram383_right.bind (run row27686Orientation.signs 4 0x87a3a073a3717031))).map Grid.toRows)
private def box27686_26_gram389_run0 : Option (Grid 12) := box27686_26_gram389_run0Rows.map Grid.ofRows
private theorem box27686_26_gram389_run0_eq : (box27686_26_gram383_right.bind (run row27686Orientation.signs 4 0x87a3a073a3717031)) = box27686_26_gram389_run0 := by decide +kernel

private theorem box27686_26_gram389_run : box27686_26_gram383_right.bind (run row27686Orientation.signs 4 0x87a3a073a3717031) = box27686_26_gram389_run0 :=
  box27686_26_gram389_run0_eq

private def box27686_26_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram389_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram389_left : Option (Grid 12) := box27686_26_gram389_leftRows.map Grid.ofRows
private theorem box27686_26_gram389_left_eq : splitChild? row27686Orientation.signs box27686_26_gram389_run0 0 0 1 10 (106910469005980) false = box27686_26_gram389_left := by decide +kernel

private def box27686_26_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram389_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram389_right : Option (Grid 12) := box27686_26_gram389_rightRows.map Grid.ofRows
private theorem box27686_26_gram389_right_eq : splitChild? row27686Orientation.signs box27686_26_gram389_run0 0 0 1 10 (106910469005980) true = box27686_26_gram389_right := by decide +kernel

private def box27686_26_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram389_left.bind (run row27686Orientation.signs 13 0x7193978387a18190981091749783807387a198108173807387a1))).map Grid.toRows)
private def box27686_26_gram390_run0 : Option (Grid 12) := box27686_26_gram390_run0Rows.map Grid.ofRows
private theorem box27686_26_gram390_run0_eq : (box27686_26_gram389_left.bind (run row27686Orientation.signs 13 0x7193978387a18190981091749783807387a198108173807387a1)) = box27686_26_gram390_run0 := by decide +kernel

private theorem box27686_26_gram390_run : box27686_26_gram389_left.bind (run row27686Orientation.signs 13 0x7193978387a18190981091749783807387a198108173807387a1) = box27686_26_gram390_run0 :=
  box27686_26_gram390_run0_eq

def box27686_26_gram390 : Tree 12 := .close 13 0x7193978387a18190981091749783807387a198108173807387a1
private theorem box27686_26_gram390_checked : box27686_26_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram389_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram390_run (by decide +kernel)

private def box27686_26_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram389_right.bind (run row27686Orientation.signs 12 0x84939840849398108473807387a1a94087a3a34175a1a471))).map Grid.toRows)
private def box27686_26_gram391_run0 : Option (Grid 12) := box27686_26_gram391_run0Rows.map Grid.ofRows
private theorem box27686_26_gram391_run0_eq : (box27686_26_gram389_right.bind (run row27686Orientation.signs 12 0x84939840849398108473807387a1a94087a3a34175a1a471)) = box27686_26_gram391_run0 := by decide +kernel

private theorem box27686_26_gram391_run : box27686_26_gram389_right.bind (run row27686Orientation.signs 12 0x84939840849398108473807387a1a94087a3a34175a1a471) = box27686_26_gram391_run0 :=
  box27686_26_gram391_run0_eq

private def box27686_26_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram391_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram391_left : Option (Grid 12) := box27686_26_gram391_leftRows.map Grid.ofRows
private theorem box27686_26_gram391_left_eq : splitChild? row27686Orientation.signs box27686_26_gram391_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram391_left := by decide +kernel

private def box27686_26_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram391_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram391_right : Option (Grid 12) := box27686_26_gram391_rightRows.map Grid.ofRows
private theorem box27686_26_gram391_right_eq : splitChild? row27686Orientation.signs box27686_26_gram391_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram391_right := by decide +kernel

private def box27686_26_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram391_left.bind (run row27686Orientation.signs 25 0xa08484938073809184717051a041403198a0a49091a490a4a09487a3a983a0738073507375a1a471a3715371437170319840))).map Grid.toRows)
private def box27686_26_gram392_run0 : Option (Grid 12) := box27686_26_gram392_run0Rows.map Grid.ofRows
private theorem box27686_26_gram392_run0_eq : (box27686_26_gram391_left.bind (run row27686Orientation.signs 25 0xa08484938073809184717051a041403198a0a49091a490a4a09487a3a983a0738073507375a1a471a3715371437170319840)) = box27686_26_gram392_run0 := by decide +kernel

private theorem box27686_26_gram392_run : box27686_26_gram391_left.bind (run row27686Orientation.signs 25 0xa08484938073809184717051a041403198a0a49091a490a4a09487a3a983a0738073507375a1a471a3715371437170319840) = box27686_26_gram392_run0 :=
  box27686_26_gram392_run0_eq

def box27686_26_gram392 : Tree 12 := .close 25 0xa08484938073809184717051a041403198a0a49091a490a4a09487a3a983a0738073507375a1a471a3715371437170319840
private theorem box27686_26_gram392_checked : box27686_26_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram392_run (by decide +kernel)

private def box27686_26_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram391_right.bind (run row27686Orientation.signs 32 0x40a8a09880a4a09498a3a983987384a18091a3419731a490a940a094917490a38493a983978381738073a341a0414031a940984087a3a4718471a37143717031))).map Grid.toRows)
private def box27686_26_gram393_run0 : Option (Grid 12) := box27686_26_gram393_run0Rows.map Grid.ofRows
private theorem box27686_26_gram393_run0_eq : (box27686_26_gram391_right.bind (run row27686Orientation.signs 32 0x40a8a09880a4a09498a3a983987384a18091a3419731a490a940a094917490a38493a983978381738073a341a0414031a940984087a3a4718471a37143717031)) = box27686_26_gram393_run0 := by decide +kernel

private theorem box27686_26_gram393_run : box27686_26_gram391_right.bind (run row27686Orientation.signs 32 0x40a8a09880a4a09498a3a983987384a18091a3419731a490a940a094917490a38493a983978381738073a341a0414031a940984087a3a4718471a37143717031) = box27686_26_gram393_run0 :=
  box27686_26_gram393_run0_eq

def box27686_26_gram393 : Tree 12 := .close 32 0x40a8a09880a4a09498a3a983987384a18091a3419731a490a940a094917490a38493a983978381738073a341a0414031a940984087a3a4718471a37143717031
private theorem box27686_26_gram393_checked : box27686_26_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram393_run (by decide +kernel)

def box27686_26_gram391 : Tree 12 := .split 12 0x84939840849398108473807387a1a94087a3a34175a1a471 1 7 (-106910469005981) box27686_26_gram392 box27686_26_gram393
private theorem box27686_26_gram391_checked : box27686_26_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram389_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram391_run box27686_26_gram391_left_eq box27686_26_gram391_right_eq box27686_26_gram392_checked box27686_26_gram393_checked

def box27686_26_gram389 : Tree 12 := .split 4 0x87a3a073a3717031 1 10 (106910469005980) box27686_26_gram390 box27686_26_gram391
private theorem box27686_26_gram389_checked : box27686_26_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram383_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram389_run box27686_26_gram389_left_eq box27686_26_gram389_right_eq box27686_26_gram390_checked box27686_26_gram391_checked

def box27686_26_gram383 : Tree 12 := .split 7 0xa93140319574914354a1a4714371 3 7 (-15268202445207) box27686_26_gram384 box27686_26_gram389
theorem box27686_26_gram383_checked : box27686_26_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram383_run box27686_26_gram383_left_eq box27686_26_gram383_right_eq box27686_26_gram384_checked box27686_26_gram389_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
