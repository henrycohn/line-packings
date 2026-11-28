module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram385_run : box27686_16_gram384_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram384_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram384_left

private def box27686_16_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram384_left 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram385_left : Option (Grid 12) := box27686_16_gram385_leftRows.map Grid.ofRows
private theorem box27686_16_gram385_left_eq : splitChild? row27686Orientation.signs box27686_16_gram384_left 0 0 3 7 (3991214769448) false = box27686_16_gram385_left := by decide +kernel

private def box27686_16_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram384_left 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram385_right : Option (Grid 12) := box27686_16_gram385_rightRows.map Grid.ofRows
private theorem box27686_16_gram385_right_eq : splitChild? row27686Orientation.signs box27686_16_gram384_left 0 0 3 7 (3991214769448) true = box27686_16_gram385_right := by decide +kernel

private theorem box27686_16_gram386_run : box27686_16_gram385_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram385_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram385_left

private def box27686_16_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram385_left 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram386_left : Option (Grid 12) := box27686_16_gram386_leftRows.map Grid.ofRows
private theorem box27686_16_gram386_left_eq : splitChild? row27686Orientation.signs box27686_16_gram385_left 0 0 1 7 (-103035995500933) false = box27686_16_gram386_left := by decide +kernel

private def box27686_16_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram385_left 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram386_right : Option (Grid 12) := box27686_16_gram386_rightRows.map Grid.ofRows
private theorem box27686_16_gram386_right_eq : splitChild? row27686Orientation.signs box27686_16_gram385_left 0 0 1 7 (-103035995500933) true = box27686_16_gram386_right := by decide +kernel

private def box27686_16_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram386_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b198b265917497839873b573b2738173ba3287a1b7a8b398b2659873b573a273817387a1ba81b781b7a8b398b19898738173ba819740b1988793b193917390739740b39897839873527390739871537140313270974087a3914375a1a371437197417031))).map Grid.toRows)
private def box27686_16_gram387_run0 : Option (Grid 12) := box27686_16_gram387_run0Rows.map Grid.ofRows
private theorem box27686_16_gram387_run0_eq : (box27686_16_gram386_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b198b265917497839873b573b2738173ba3287a1b7a8b398b2659873b573a273817387a1ba81b781b7a8b398b19898738173ba819740b1988793b193917390739740b39897839873527390739871537140313270974087a3914375a1a371437197417031)) = box27686_16_gram387_run0 := by decide +kernel

private def box27686_16_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram387_run0.bind (run row27686Orientation.signs 25 0x52b6b573b273b732b781b7a8b398b198b265917497839873b573b2738173ba3287a1b7a8b398b2659873b573a273817387a1))).map Grid.toRows)
private def box27686_16_gram387_run32 : Option (Grid 12) := box27686_16_gram387_run32Rows.map Grid.ofRows
private theorem box27686_16_gram387_run32_eq : (box27686_16_gram387_run0.bind (run row27686Orientation.signs 25 0x52b6b573b273b732b781b7a8b398b198b265917497839873b573b2738173ba3287a1b7a8b398b2659873b573a273817387a1)) = box27686_16_gram387_run32 := by decide +kernel

private theorem box27686_16_gram387_run : box27686_16_gram386_left.bind (run row27686Orientation.signs 57 0x52b6b573b273b732b781b7a8b398b198b265917497839873b573b2738173ba3287a1b7a8b398b2659873b573a273817387a1ba81b781b7a8b398b19898738173ba819740b1988793b193917390739740b39897839873527390739871537140313270974087a3914375a1a371437197417031) = box27686_16_gram387_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b573b273b732b781b7a8b398b198b265917497839873b573b2738173ba3287a1b7a8b398b2659873b573a273817387a1ba81b781b7a8b398b19898738173ba819740b1988793b193917390739740b39897839873527390739871537140313270974087a3914375a1a371437197417031 box27686_16_gram387_run0_eq (box27686_16_gram387_run32_eq)

def box27686_16_gram387 : Tree 12 := .close 57 0x52b6b573b273b732b781b7a8b398b198b265917497839873b573b2738173ba3287a1b7a8b398b2659873b573a273817387a1ba81b781b7a8b398b19898738173ba819740b1988793b193917390739740b39897839873527390739871537140313270974087a3914375a1a371437197417031
private theorem box27686_16_gram387_checked : box27686_16_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram386_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram387_run (by decide +kernel)

private def box27686_16_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram386_right.bind (run row27686Orientation.signs 21 0x87938493b78398739840879384939783809198719740807397414031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram388_run0 : Option (Grid 12) := box27686_16_gram388_run0Rows.map Grid.ofRows
private theorem box27686_16_gram388_run0_eq : (box27686_16_gram386_right.bind (run row27686Orientation.signs 21 0x87938493b78398739840879384939783809198719740807397414031327087a39143a471a37143717031)) = box27686_16_gram388_run0 := by decide +kernel

private theorem box27686_16_gram388_run : box27686_16_gram386_right.bind (run row27686Orientation.signs 21 0x87938493b78398739840879384939783809198719740807397414031327087a39143a471a37143717031) = box27686_16_gram388_run0 :=
  box27686_16_gram388_run0_eq

private def box27686_16_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram388_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram388_left : Option (Grid 12) := box27686_16_gram388_leftRows.map Grid.ofRows
private theorem box27686_16_gram388_left_eq : splitChild? row27686Orientation.signs box27686_16_gram388_run0 0 0 1 10 (126123127244601) false = box27686_16_gram388_left := by decide +kernel

private def box27686_16_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram388_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram388_right : Option (Grid 12) := box27686_16_gram388_rightRows.map Grid.ofRows
private theorem box27686_16_gram388_right_eq : splitChild? row27686Orientation.signs box27686_16_gram388_run0 0 0 1 10 (126123127244601) true = box27686_16_gram388_right := by decide +kernel

private def box27686_16_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram388_left.bind (run row27686Orientation.signs 12 0x40a884a780a7a09487a3a983a073807387a1a471a371a341))).map Grid.toRows)
private def box27686_16_gram389_run0 : Option (Grid 12) := box27686_16_gram389_run0Rows.map Grid.ofRows
private theorem box27686_16_gram389_run0_eq : (box27686_16_gram388_left.bind (run row27686Orientation.signs 12 0x40a884a780a7a09487a3a983a073807387a1a471a371a341)) = box27686_16_gram389_run0 := by decide +kernel

private theorem box27686_16_gram389_run : box27686_16_gram388_left.bind (run row27686Orientation.signs 12 0x40a884a780a7a09487a3a983a073807387a1a471a371a341) = box27686_16_gram389_run0 :=
  box27686_16_gram389_run0_eq

def box27686_16_gram389 : Tree 12 := .close 12 0x40a884a780a7a09487a3a983a073807387a1a471a371a341
private theorem box27686_16_gram389_checked : box27686_16_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram389_run (by decide +kernel)

private def box27686_16_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram388_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba32b7818741a341a490b3a9b198b26590a3b193a9839873b573a27381738471a0518741a3415031a490a940b398b794917487a390a3a983978398735273817350735371a341a041a94087a3a07375a1a471a371))).map Grid.toRows)
private def box27686_16_gram390_run0 : Option (Grid 12) := box27686_16_gram390_run0Rows.map Grid.ofRows
private theorem box27686_16_gram390_run0_eq : (box27686_16_gram388_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba32b7818741a341a490b3a9b198b26590a3b193a9839873b573a27381738471a0518741a3415031a490a940b398b794917487a390a3a983978398735273817350735371a341a041a94087a3a07375a1a471a371)) = box27686_16_gram390_run0 := by decide +kernel

private def box27686_16_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram390_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a273ba32b7818741a341a490b3a9b198b26590a3b193))).map Grid.toRows)
private def box27686_16_gram390_run32 : Option (Grid 12) := box27686_16_gram390_run32Rows.map Grid.ofRows
private theorem box27686_16_gram390_run32_eq : (box27686_16_gram390_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a273ba32b7818741a341a490b3a9b198b26590a3b193)) = box27686_16_gram390_run32 := by decide +kernel

private theorem box27686_16_gram390_run : box27686_16_gram388_right.bind (run row27686Orientation.signs 46 0x52b6b2a3b573a273ba32b7818741a341a490b3a9b198b26590a3b193a9839873b573a27381738471a0518741a3415031a490a940b398b794917487a390a3a983978398735273817350735371a341a041a94087a3a07375a1a471a371) = box27686_16_gram390_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b2a3b573a273ba32b7818741a341a490b3a9b198b26590a3b193a9839873b573a27381738471a0518741a3415031a490a940b398b794917487a390a3a983978398735273817350735371a341a041a94087a3a07375a1a471a371 box27686_16_gram390_run0_eq (box27686_16_gram390_run32_eq)

def box27686_16_gram390 : Tree 12 := .close 46 0x52b6b2a3b573a273ba32b7818741a341a490b3a9b198b26590a3b193a9839873b573a27381738471a0518741a3415031a490a940b398b794917487a390a3a983978398735273817350735371a341a041a94087a3a07375a1a471a371
private theorem box27686_16_gram390_checked : box27686_16_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram388_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram390_run (by decide +kernel)

def box27686_16_gram388 : Tree 12 := .split 21 0x87938493b78398739840879384939783809198719740807397414031327087a39143a471a37143717031 1 10 (126123127244601) box27686_16_gram389 box27686_16_gram390
private theorem box27686_16_gram388_checked : box27686_16_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram386_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram388_run box27686_16_gram388_left_eq box27686_16_gram388_right_eq box27686_16_gram389_checked box27686_16_gram390_checked

def box27686_16_gram386 : Tree 12 := .split 0 0x0 1 7 (-103035995500933) box27686_16_gram387 box27686_16_gram388
private theorem box27686_16_gram386_checked : box27686_16_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram385_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram386_run box27686_16_gram386_left_eq box27686_16_gram386_right_eq box27686_16_gram387_checked box27686_16_gram388_checked

private theorem box27686_16_gram391_run : box27686_16_gram385_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram385_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram385_right

private def box27686_16_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram385_right 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram391_left : Option (Grid 12) := box27686_16_gram391_leftRows.map Grid.ofRows
private theorem box27686_16_gram391_left_eq : splitChild? row27686Orientation.signs box27686_16_gram385_right 0 0 1 7 (-103035995500933) false = box27686_16_gram391_left := by decide +kernel

private def box27686_16_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram385_right 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram391_right : Option (Grid 12) := box27686_16_gram391_rightRows.map Grid.ofRows
private theorem box27686_16_gram391_right_eq : splitChild? row27686Orientation.signs box27686_16_gram385_right 0 0 1 7 (-103035995500933) true = box27686_16_gram391_right := by decide +kernel

private def box27686_16_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram391_left.bind (run row27686Orientation.signs 31 0x40a940a890a4a094a084a983907380738471a341a490a94087a387938493a98397839873a07390739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_16_gram392_run0 : Option (Grid 12) := box27686_16_gram392_run0Rows.map Grid.ofRows
private theorem box27686_16_gram392_run0_eq : (box27686_16_gram391_left.bind (run row27686Orientation.signs 31 0x40a940a890a4a094a084a983907380738471a341a490a94087a387938493a98397839873a07390739871a3414031974087a39143a471a371437197417031)) = box27686_16_gram392_run0 := by decide +kernel

private theorem box27686_16_gram392_run : box27686_16_gram391_left.bind (run row27686Orientation.signs 31 0x40a940a890a4a094a084a983907380738471a341a490a94087a387938493a98397839873a07390739871a3414031974087a39143a471a371437197417031) = box27686_16_gram392_run0 :=
  box27686_16_gram392_run0_eq

def box27686_16_gram392 : Tree 12 := .close 31 0x40a940a890a4a094a084a983907380738471a341a490a94087a387938493a98397839873a07390739871a3414031974087a39143a471a371437197417031
private theorem box27686_16_gram392_checked : box27686_16_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram392_run (by decide +kernel)

private def box27686_16_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram391_right.bind (run row27686Orientation.signs 23 0xb78398739740b39887939073b794978398739871a9409740914087a3a073a341973140313270a471a37143717031))).map Grid.toRows)
private def box27686_16_gram393_run0 : Option (Grid 12) := box27686_16_gram393_run0Rows.map Grid.ofRows
private theorem box27686_16_gram393_run0_eq : (box27686_16_gram391_right.bind (run row27686Orientation.signs 23 0xb78398739740b39887939073b794978398739871a9409740914087a3a073a341973140313270a471a37143717031)) = box27686_16_gram393_run0 := by decide +kernel

private theorem box27686_16_gram393_run : box27686_16_gram391_right.bind (run row27686Orientation.signs 23 0xb78398739740b39887939073b794978398739871a9409740914087a3a073a341973140313270a471a37143717031) = box27686_16_gram393_run0 :=
  box27686_16_gram393_run0_eq

private def box27686_16_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram393_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram393_left : Option (Grid 12) := box27686_16_gram393_leftRows.map Grid.ofRows
private theorem box27686_16_gram393_left_eq : splitChild? row27686Orientation.signs box27686_16_gram393_run0 0 0 1 10 (126123127244601) false = box27686_16_gram393_left := by decide +kernel

private def box27686_16_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram393_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram393_right : Option (Grid 12) := box27686_16_gram393_rightRows.map Grid.ofRows
private theorem box27686_16_gram393_right_eq : splitChild? row27686Orientation.signs box27686_16_gram393_run0 0 0 1 10 (126123127244601) true = box27686_16_gram393_right := by decide +kernel

private def box27686_16_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram393_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341))).map Grid.toRows)
private def box27686_16_gram394_run0 : Option (Grid 12) := box27686_16_gram394_run0Rows.map Grid.ofRows
private theorem box27686_16_gram394_run0_eq : (box27686_16_gram393_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341)) = box27686_16_gram394_run0 := by decide +kernel

private theorem box27686_16_gram394_run : box27686_16_gram393_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341) = box27686_16_gram394_run0 :=
  box27686_16_gram394_run0_eq

def box27686_16_gram394 : Tree 12 := .close 5 0xa094a983a471a371a341
private theorem box27686_16_gram394_checked : box27686_16_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram393_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram394_run (by decide +kernel)

private def box27686_16_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram393_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273b792ba325371a34192a0a490b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341))).map Grid.toRows)
private def box27686_16_gram395_run0 : Option (Grid 12) := box27686_16_gram395_run0Rows.map Grid.ofRows
private theorem box27686_16_gram395_run0_eq : (box27686_16_gram393_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273b792ba325371a34192a0a490b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341)) = box27686_16_gram395_run0 := by decide +kernel

private theorem box27686_16_gram395_run : box27686_16_gram393_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273b792ba325371a34192a0a490b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341) = box27686_16_gram395_run0 :=
  box27686_16_gram395_run0_eq

def box27686_16_gram395 : Tree 12 := .close 25 0x52b6b2a3b573a2735273b792ba325371a34192a0a490b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341
private theorem box27686_16_gram395_checked : box27686_16_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram393_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram395_run (by decide +kernel)

def box27686_16_gram393 : Tree 12 := .split 23 0xb78398739740b39887939073b794978398739871a9409740914087a3a073a341973140313270a471a37143717031 1 10 (126123127244601) box27686_16_gram394 box27686_16_gram395
private theorem box27686_16_gram393_checked : box27686_16_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram391_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram393_run box27686_16_gram393_left_eq box27686_16_gram393_right_eq box27686_16_gram394_checked box27686_16_gram395_checked

def box27686_16_gram391 : Tree 12 := .split 0 0x0 1 7 (-103035995500933) box27686_16_gram392 box27686_16_gram393
private theorem box27686_16_gram391_checked : box27686_16_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram385_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram391_run box27686_16_gram391_left_eq box27686_16_gram391_right_eq box27686_16_gram392_checked box27686_16_gram393_checked

def box27686_16_gram385 : Tree 12 := .split 0 0x0 3 7 (3991214769448) box27686_16_gram386 box27686_16_gram391
theorem box27686_16_gram385_checked : box27686_16_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram384_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram385_run box27686_16_gram385_left_eq box27686_16_gram385_right_eq box27686_16_gram386_checked box27686_16_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
