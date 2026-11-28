module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram382_run : box27686_20_gram381_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram381_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram381_left

private def box27686_20_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram381_left 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram382_left : Option (Grid 12) := box27686_20_gram382_leftRows.map Grid.ofRows
private theorem box27686_20_gram382_left_eq : splitChild? row27686Orientation.signs box27686_20_gram381_left 0 0 3 7 (-18052787215374) false = box27686_20_gram382_left := by decide +kernel

private def box27686_20_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram381_left 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram382_right : Option (Grid 12) := box27686_20_gram382_rightRows.map Grid.ofRows
private theorem box27686_20_gram382_right_eq : splitChild? row27686Orientation.signs box27686_20_gram381_left 0 0 3 7 (-18052787215374) true = box27686_20_gram382_right := by decide +kernel

private def box27686_20_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram382_left.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_20_gram383_run0 : Option (Grid 12) := box27686_20_gram383_run0Rows.map Grid.ofRows
private theorem box27686_20_gram383_run0_eq : (box27686_20_gram382_left.bind (run row27686Orientation.signs 1 0x9741)) = box27686_20_gram383_run0 := by decide +kernel

private theorem box27686_20_gram383_run : box27686_20_gram382_left.bind (run row27686Orientation.signs 1 0x9741) = box27686_20_gram383_run0 :=
  box27686_20_gram383_run0_eq

private def box27686_20_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram383_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram383_left : Option (Grid 12) := box27686_20_gram383_leftRows.map Grid.ofRows
private theorem box27686_20_gram383_left_eq : splitChild? row27686Orientation.signs box27686_20_gram383_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram383_left := by decide +kernel

private def box27686_20_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram383_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram383_right : Option (Grid 12) := box27686_20_gram383_rightRows.map Grid.ofRows
private theorem box27686_20_gram383_right_eq : splitChild? row27686Orientation.signs box27686_20_gram383_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram383_right := by decide +kernel

private def box27686_20_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram383_left.bind (run row27686Orientation.signs 20 0xb193b39884939873974097a38793a983809198714031a940974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram384_run0 : Option (Grid 12) := box27686_20_gram384_run0Rows.map Grid.ofRows
private theorem box27686_20_gram384_run0_eq : (box27686_20_gram383_left.bind (run row27686Orientation.signs 20 0xb193b39884939873974097a38793a983809198714031a940974087a3a0739143a471a37143717031)) = box27686_20_gram384_run0 := by decide +kernel

private theorem box27686_20_gram384_run : box27686_20_gram383_left.bind (run row27686Orientation.signs 20 0xb193b39884939873974097a38793a983809198714031a940974087a3a0739143a471a37143717031) = box27686_20_gram384_run0 :=
  box27686_20_gram384_run0_eq

private def box27686_20_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram384_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram384_left : Option (Grid 12) := box27686_20_gram384_leftRows.map Grid.ofRows
private theorem box27686_20_gram384_left_eq : splitChild? row27686Orientation.signs box27686_20_gram384_run0 0 0 1 10 (127490167093844) false = box27686_20_gram384_left := by decide +kernel

private def box27686_20_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram384_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram384_right : Option (Grid 12) := box27686_20_gram384_rightRows.map Grid.ofRows
private theorem box27686_20_gram384_right_eq : splitChild? row27686Orientation.signs box27686_20_gram384_run0 0 0 1 10 (127490167093844) true = box27686_20_gram384_right := by decide +kernel

private def box27686_20_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram384_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041))).map Grid.toRows)
private def box27686_20_gram385_run0 : Option (Grid 12) := box27686_20_gram385_run0Rows.map Grid.ofRows
private theorem box27686_20_gram385_run0_eq : (box27686_20_gram384_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041)) = box27686_20_gram385_run0 := by decide +kernel

private theorem box27686_20_gram385_run : box27686_20_gram384_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041) = box27686_20_gram385_run0 :=
  box27686_20_gram385_run0_eq

def box27686_20_gram385 : Tree 12 := .close 7 0xa094a08480a3a983a471a371a041
private theorem box27686_20_gram385_checked : box27686_20_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram385_run (by decide +kernel)

private def box27686_20_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram384_right.bind (run row27686Orientation.signs 29 0x52b6b265b2a3b573a2735273ba81b7815371a341a4903270b3a9b198b794917497a390a3a9839873a341a041a94087a375a1a471a371a341a041))).map Grid.toRows)
private def box27686_20_gram386_run0 : Option (Grid 12) := box27686_20_gram386_run0Rows.map Grid.ofRows
private theorem box27686_20_gram386_run0_eq : (box27686_20_gram384_right.bind (run row27686Orientation.signs 29 0x52b6b265b2a3b573a2735273ba81b7815371a341a4903270b3a9b198b794917497a390a3a9839873a341a041a94087a375a1a471a371a341a041)) = box27686_20_gram386_run0 := by decide +kernel

private theorem box27686_20_gram386_run : box27686_20_gram384_right.bind (run row27686Orientation.signs 29 0x52b6b265b2a3b573a2735273ba81b7815371a341a4903270b3a9b198b794917497a390a3a9839873a341a041a94087a375a1a471a371a341a041) = box27686_20_gram386_run0 :=
  box27686_20_gram386_run0_eq

def box27686_20_gram386 : Tree 12 := .close 29 0x52b6b265b2a3b573a2735273ba81b7815371a341a4903270b3a9b198b794917497a390a3a9839873a341a041a94087a375a1a471a371a341a041
private theorem box27686_20_gram386_checked : box27686_20_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram384_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram386_run (by decide +kernel)

def box27686_20_gram384 : Tree 12 := .split 20 0xb193b39884939873974097a38793a983809198714031a940974087a3a0739143a471a37143717031 1 10 (127490167093844) box27686_20_gram385 box27686_20_gram386
private theorem box27686_20_gram384_checked : box27686_20_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram383_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram384_run box27686_20_gram384_left_eq box27686_20_gram384_right_eq box27686_20_gram385_checked box27686_20_gram386_checked

private def box27686_20_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram383_right.bind (run row27686Orientation.signs 22 0x879384939840974084939273807380918471983150314031327087a384939143a072a3715371437197317031))).map Grid.toRows)
private def box27686_20_gram387_run0 : Option (Grid 12) := box27686_20_gram387_run0Rows.map Grid.ofRows
private theorem box27686_20_gram387_run0_eq : (box27686_20_gram383_right.bind (run row27686Orientation.signs 22 0x879384939840974084939273807380918471983150314031327087a384939143a072a3715371437197317031)) = box27686_20_gram387_run0 := by decide +kernel

private theorem box27686_20_gram387_run : box27686_20_gram383_right.bind (run row27686Orientation.signs 22 0x879384939840974084939273807380918471983150314031327087a384939143a072a3715371437197317031) = box27686_20_gram387_run0 :=
  box27686_20_gram387_run0_eq

private def box27686_20_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram387_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram387_left : Option (Grid 12) := box27686_20_gram387_leftRows.map Grid.ofRows
private theorem box27686_20_gram387_left_eq : splitChild? row27686Orientation.signs box27686_20_gram387_run0 0 0 1 10 (127490167093844) false = box27686_20_gram387_left := by decide +kernel

private def box27686_20_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram387_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram387_right : Option (Grid 12) := box27686_20_gram387_rightRows.map Grid.ofRows
private theorem box27686_20_gram387_right_eq : splitChild? row27686Orientation.signs box27686_20_gram387_run0 0 0 1 10 (127490167093844) true = box27686_20_gram387_right := by decide +kernel

private def box27686_20_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram387_left.bind (run row27686Orientation.signs 15 0x93a8a387987387a18741a94084a7a094a9838173a341a04187a3a471a371))).map Grid.toRows)
private def box27686_20_gram388_run0 : Option (Grid 12) := box27686_20_gram388_run0Rows.map Grid.ofRows
private theorem box27686_20_gram388_run0_eq : (box27686_20_gram387_left.bind (run row27686Orientation.signs 15 0x93a8a387987387a18741a94084a7a094a9838173a341a04187a3a471a371)) = box27686_20_gram388_run0 := by decide +kernel

private theorem box27686_20_gram388_run : box27686_20_gram387_left.bind (run row27686Orientation.signs 15 0x93a8a387987387a18741a94084a7a094a9838173a341a04187a3a471a371) = box27686_20_gram388_run0 :=
  box27686_20_gram388_run0_eq

def box27686_20_gram388 : Tree 12 := .close 15 0x93a8a387987387a18741a94084a7a094a9838173a341a04187a3a471a371
private theorem box27686_20_gram388_checked : box27686_20_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram388_run (by decide +kernel)

private def box27686_20_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram387_right.bind (run row27686Orientation.signs 28 0xb265b57392a0a940b398b78398736320b398b79497a387a392a3a9839873a273527360525371a341a041a94087a3527375a1a471a371a041))).map Grid.toRows)
private def box27686_20_gram389_run0 : Option (Grid 12) := box27686_20_gram389_run0Rows.map Grid.ofRows
private theorem box27686_20_gram389_run0_eq : (box27686_20_gram387_right.bind (run row27686Orientation.signs 28 0xb265b57392a0a940b398b78398736320b398b79497a387a392a3a9839873a273527360525371a341a041a94087a3527375a1a471a371a041)) = box27686_20_gram389_run0 := by decide +kernel

private theorem box27686_20_gram389_run : box27686_20_gram387_right.bind (run row27686Orientation.signs 28 0xb265b57392a0a940b398b78398736320b398b79497a387a392a3a9839873a273527360525371a341a041a94087a3527375a1a471a371a041) = box27686_20_gram389_run0 :=
  box27686_20_gram389_run0_eq

private def box27686_20_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram389_run0 0 0 3 7 (-23992780567392) false).map Grid.toRows)
private def box27686_20_gram389_left : Option (Grid 12) := box27686_20_gram389_leftRows.map Grid.ofRows
private theorem box27686_20_gram389_left_eq : splitChild? row27686Orientation.signs box27686_20_gram389_run0 0 0 3 7 (-23992780567392) false = box27686_20_gram389_left := by decide +kernel

private def box27686_20_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram389_run0 0 0 3 7 (-23992780567392) true).map Grid.toRows)
private def box27686_20_gram389_right : Option (Grid 12) := box27686_20_gram389_rightRows.map Grid.ofRows
private theorem box27686_20_gram389_right_eq : splitChild? row27686Orientation.signs box27686_20_gram389_run0 0 0 3 7 (-23992780567392) true = box27686_20_gram389_right := by decide +kernel

private def box27686_20_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram389_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a3ba73b573b763b3526352763263b9b3a9b7a8b398b375b26587939873b5735273b7929672ba3276323270a9409740b398b265b79497a387a375a392a390a3a9839873b573a2735273a073b7926352a371537170313270))).map Grid.toRows)
private def box27686_20_gram390_run0 : Option (Grid 12) := box27686_20_gram390_run0Rows.map Grid.ofRows
private theorem box27686_20_gram390_run0_eq : (box27686_20_gram389_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a3ba73b573b763b3526352763263b9b3a9b7a8b398b375b26587939873b5735273b7929672ba3276323270a9409740b398b265b79497a387a375a392a390a3a9839873b573a2735273a073b7926352a371537170313270)) = box27686_20_gram390_run0 := by decide +kernel

private def box27686_20_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram390_run0.bind (run row27686Orientation.signs 14 0x73b575b3b7a3ba73b573b763b3526352763263b9b3a9b7a8b398b375))).map Grid.toRows)
private def box27686_20_gram390_run32 : Option (Grid 12) := box27686_20_gram390_run32Rows.map Grid.ofRows
private theorem box27686_20_gram390_run32_eq : (box27686_20_gram390_run0.bind (run row27686Orientation.signs 14 0x73b575b3b7a3ba73b573b763b3526352763263b9b3a9b7a8b398b375)) = box27686_20_gram390_run32 := by decide +kernel

private theorem box27686_20_gram390_run : box27686_20_gram389_left.bind (run row27686Orientation.signs 46 0x73b575b3b7a3ba73b573b763b3526352763263b9b3a9b7a8b398b375b26587939873b5735273b7929672ba3276323270a9409740b398b265b79497a387a375a392a390a3a9839873b573a2735273a073b7926352a371537170313270) = box27686_20_gram390_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x73b575b3b7a3ba73b573b763b3526352763263b9b3a9b7a8b398b375b26587939873b5735273b7929672ba3276323270a9409740b398b265b79497a387a375a392a390a3a9839873b573a2735273a073b7926352a371537170313270 box27686_20_gram390_run0_eq (box27686_20_gram390_run32_eq)

def box27686_20_gram390 : Tree 12 := .close 46 0x73b575b3b7a3ba73b573b763b3526352763263b9b3a9b7a8b398b375b26587939873b5735273b7929672ba3276323270a9409740b398b265b79497a387a375a392a390a3a9839873b573a2735273a073b7926352a371537170313270
private theorem box27686_20_gram390_checked : box27686_20_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram389_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram390_run (by decide +kernel)

private def box27686_20_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram389_right.bind (run row27686Orientation.signs 32 0x529696b59673b5736352b732763263b9b7a8b398b375b26587939873b57395735273b792ba3296a132709740b39861a5a675b265b79497a387a392a3a9839873b573a273a6537653b7926352a3717031))).map Grid.toRows)
private def box27686_20_gram391_run0 : Option (Grid 12) := box27686_20_gram391_run0Rows.map Grid.ofRows
private theorem box27686_20_gram391_run0_eq : (box27686_20_gram389_right.bind (run row27686Orientation.signs 32 0x529696b59673b5736352b732763263b9b7a8b398b375b26587939873b57395735273b792ba3296a132709740b39861a5a675b265b79497a387a392a3a9839873b573a273a6537653b7926352a3717031)) = box27686_20_gram391_run0 := by decide +kernel

private def box27686_20_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram391_run0.bind (run row27686Orientation.signs 8 0x529696b59673b5736352b732763263b9))).map Grid.toRows)
private def box27686_20_gram391_run32 : Option (Grid 12) := box27686_20_gram391_run32Rows.map Grid.ofRows
private theorem box27686_20_gram391_run32_eq : (box27686_20_gram391_run0.bind (run row27686Orientation.signs 8 0x529696b59673b5736352b732763263b9)) = box27686_20_gram391_run32 := by decide +kernel

private theorem box27686_20_gram391_run : box27686_20_gram389_right.bind (run row27686Orientation.signs 40 0x529696b59673b5736352b732763263b9b7a8b398b375b26587939873b57395735273b792ba3296a132709740b39861a5a675b265b79497a387a392a3a9839873b573a273a6537653b7926352a3717031) = box27686_20_gram391_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696b59673b5736352b732763263b9b7a8b398b375b26587939873b57395735273b792ba3296a132709740b39861a5a675b265b79497a387a392a3a9839873b573a273a6537653b7926352a3717031 box27686_20_gram391_run0_eq (box27686_20_gram391_run32_eq)

def box27686_20_gram391 : Tree 12 := .close 40 0x529696b59673b5736352b732763263b9b7a8b398b375b26587939873b57395735273b792ba3296a132709740b39861a5a675b265b79497a387a392a3a9839873b573a273a6537653b7926352a3717031
private theorem box27686_20_gram391_checked : box27686_20_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram389_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram391_run (by decide +kernel)

def box27686_20_gram389 : Tree 12 := .split 28 0xb265b57392a0a940b398b78398736320b398b79497a387a392a3a9839873a273527360525371a341a041a94087a3527375a1a471a371a041 3 7 (-23992780567392) box27686_20_gram390 box27686_20_gram391
private theorem box27686_20_gram389_checked : box27686_20_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram387_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram389_run box27686_20_gram389_left_eq box27686_20_gram389_right_eq box27686_20_gram390_checked box27686_20_gram391_checked

def box27686_20_gram387 : Tree 12 := .split 22 0x879384939840974084939273807380918471983150314031327087a384939143a072a3715371437197317031 1 10 (127490167093844) box27686_20_gram388 box27686_20_gram389
private theorem box27686_20_gram387_checked : box27686_20_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram383_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram387_run box27686_20_gram387_left_eq box27686_20_gram387_right_eq box27686_20_gram388_checked box27686_20_gram389_checked

def box27686_20_gram383 : Tree 12 := .split 1 0x9741 1 7 (-104582511931713) box27686_20_gram384 box27686_20_gram387
private theorem box27686_20_gram383_checked : box27686_20_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram383_run box27686_20_gram383_left_eq box27686_20_gram383_right_eq box27686_20_gram384_checked box27686_20_gram387_checked

private theorem box27686_20_gram392_run : box27686_20_gram382_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram382_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram382_right

private def box27686_20_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram382_right 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram392_left : Option (Grid 12) := box27686_20_gram392_leftRows.map Grid.ofRows
private theorem box27686_20_gram392_left_eq : splitChild? row27686Orientation.signs box27686_20_gram382_right 0 0 1 7 (-104582511931713) false = box27686_20_gram392_left := by decide +kernel

private def box27686_20_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram382_right 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram392_right : Option (Grid 12) := box27686_20_gram392_rightRows.map Grid.ofRows
private theorem box27686_20_gram392_right_eq : splitChild? row27686Orientation.signs box27686_20_gram382_right 0 0 1 7 (-104582511931713) true = box27686_20_gram392_right := by decide +kernel

private def box27686_20_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram392_left.bind (run row27686Orientation.signs 22 0xb7838091879384939173984097408493807398718471843140313270974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_20_gram393_run0 : Option (Grid 12) := box27686_20_gram393_run0Rows.map Grid.ofRows
private theorem box27686_20_gram393_run0_eq : (box27686_20_gram392_left.bind (run row27686Orientation.signs 22 0xb7838091879384939173984097408493807398718471843140313270974087a3a073a471a371437197417031)) = box27686_20_gram393_run0 := by decide +kernel

private theorem box27686_20_gram393_run : box27686_20_gram392_left.bind (run row27686Orientation.signs 22 0xb7838091879384939173984097408493807398718471843140313270974087a3a073a471a371437197417031) = box27686_20_gram393_run0 :=
  box27686_20_gram393_run0_eq

private def box27686_20_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram393_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram393_left : Option (Grid 12) := box27686_20_gram393_leftRows.map Grid.ofRows
private theorem box27686_20_gram393_left_eq : splitChild? row27686Orientation.signs box27686_20_gram393_run0 0 0 1 10 (127490167093844) false = box27686_20_gram393_left := by decide +kernel

private def box27686_20_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram393_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram393_right : Option (Grid 12) := box27686_20_gram393_rightRows.map Grid.ofRows
private theorem box27686_20_gram393_right_eq : splitChild? row27686Orientation.signs box27686_20_gram393_run0 0 0 1 10 (127490167093844) true = box27686_20_gram393_right := by decide +kernel

private def box27686_20_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram393_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041))).map Grid.toRows)
private def box27686_20_gram394_run0 : Option (Grid 12) := box27686_20_gram394_run0Rows.map Grid.ofRows
private theorem box27686_20_gram394_run0_eq : (box27686_20_gram393_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041)) = box27686_20_gram394_run0 := by decide +kernel

private theorem box27686_20_gram394_run : box27686_20_gram393_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041) = box27686_20_gram394_run0 :=
  box27686_20_gram394_run0_eq

def box27686_20_gram394 : Tree 12 := .close 7 0xa094a08480a3a983a471a371a041
private theorem box27686_20_gram394_checked : box27686_20_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram393_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram394_run (by decide +kernel)

private def box27686_20_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram393_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba32b732b781b3a9b198b265b1839873b573a27391738173a341a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a375a1a471a371a041))).map Grid.toRows)
private def box27686_20_gram395_run0 : Option (Grid 12) := box27686_20_gram395_run0Rows.map Grid.ofRows
private theorem box27686_20_gram395_run0_eq : (box27686_20_gram393_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573ba32b732b781b3a9b198b265b1839873b573a27391738173a341a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a375a1a471a371a041)) = box27686_20_gram395_run0 := by decide +kernel

private def box27686_20_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram395_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573ba32))).map Grid.toRows)
private def box27686_20_gram395_run32 : Option (Grid 12) := box27686_20_gram395_run32Rows.map Grid.ofRows
private theorem box27686_20_gram395_run32_eq : (box27686_20_gram395_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573ba32)) = box27686_20_gram395_run32 := by decide +kernel

private theorem box27686_20_gram395_run : box27686_20_gram393_right.bind (run row27686Orientation.signs 37 0x52b6b265b2a3b573ba32b732b781b3a9b198b265b1839873b573a27391738173a341a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a375a1a471a371a041) = box27686_20_gram395_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b2a3b573ba32b732b781b3a9b198b265b1839873b573a27391738173a341a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a375a1a471a371a041 box27686_20_gram395_run0_eq (box27686_20_gram395_run32_eq)

def box27686_20_gram395 : Tree 12 := .close 37 0x52b6b265b2a3b573ba32b732b781b3a9b198b265b1839873b573a27391738173a341a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a375a1a471a371a041
private theorem box27686_20_gram395_checked : box27686_20_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram393_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram395_run (by decide +kernel)

def box27686_20_gram393 : Tree 12 := .split 22 0xb7838091879384939173984097408493807398718471843140313270974087a3a073a471a371437197417031 1 10 (127490167093844) box27686_20_gram394 box27686_20_gram395
private theorem box27686_20_gram393_checked : box27686_20_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram392_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram393_run box27686_20_gram393_left_eq box27686_20_gram393_right_eq box27686_20_gram394_checked box27686_20_gram395_checked

private def box27686_20_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram392_right.bind (run row27686Orientation.signs 23 0x9840849398408493927380738091847153719831843140313270a94087a375a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_20_gram396_run0 : Option (Grid 12) := box27686_20_gram396_run0Rows.map Grid.ofRows
private theorem box27686_20_gram396_run0_eq : (box27686_20_gram392_right.bind (run row27686Orientation.signs 23 0x9840849398408493927380738091847153719831843140313270a94087a375a3a0739143a471a371437197417031)) = box27686_20_gram396_run0 := by decide +kernel

private theorem box27686_20_gram396_run : box27686_20_gram392_right.bind (run row27686Orientation.signs 23 0x9840849398408493927380738091847153719831843140313270a94087a375a3a0739143a471a371437197417031) = box27686_20_gram396_run0 :=
  box27686_20_gram396_run0_eq

private def box27686_20_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram396_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram396_left : Option (Grid 12) := box27686_20_gram396_leftRows.map Grid.ofRows
private theorem box27686_20_gram396_left_eq : splitChild? row27686Orientation.signs box27686_20_gram396_run0 0 0 1 10 (127490167093844) false = box27686_20_gram396_left := by decide +kernel

private def box27686_20_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram396_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram396_right : Option (Grid 12) := box27686_20_gram396_rightRows.map Grid.ofRows
private theorem box27686_20_gram396_right_eq : splitChild? row27686Orientation.signs box27686_20_gram396_run0 0 0 1 10 (127490167093844) true = box27686_20_gram396_right := by decide +kernel

private def box27686_20_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram396_left.bind (run row27686Orientation.signs 22 0x93a898a3a9839873a341a490a940a09487a390a3a983a341a041a490a9409740a09490a3a983a471a371a041))).map Grid.toRows)
private def box27686_20_gram397_run0 : Option (Grid 12) := box27686_20_gram397_run0Rows.map Grid.ofRows
private theorem box27686_20_gram397_run0_eq : (box27686_20_gram396_left.bind (run row27686Orientation.signs 22 0x93a898a3a9839873a341a490a940a09487a390a3a983a341a041a490a9409740a09490a3a983a471a371a041)) = box27686_20_gram397_run0 := by decide +kernel

private theorem box27686_20_gram397_run : box27686_20_gram396_left.bind (run row27686Orientation.signs 22 0x93a898a3a9839873a341a490a940a09487a390a3a983a341a041a490a9409740a09490a3a983a471a371a041) = box27686_20_gram397_run0 :=
  box27686_20_gram397_run0_eq

def box27686_20_gram397 : Tree 12 := .close 22 0x93a898a3a9839873a341a490a940a09487a390a3a983a341a041a490a9409740a09490a3a983a471a371a041
private theorem box27686_20_gram397_checked : box27686_20_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram396_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram397_run (by decide +kernel)

private def box27686_20_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram396_right.bind (run row27686Orientation.signs 10 0x632087a36052a341a04197405273507375a1a471))).map Grid.toRows)
private def box27686_20_gram398_run0 : Option (Grid 12) := box27686_20_gram398_run0Rows.map Grid.ofRows
private theorem box27686_20_gram398_run0_eq : (box27686_20_gram396_right.bind (run row27686Orientation.signs 10 0x632087a36052a341a04197405273507375a1a471)) = box27686_20_gram398_run0 := by decide +kernel

private theorem box27686_20_gram398_run : box27686_20_gram396_right.bind (run row27686Orientation.signs 10 0x632087a36052a341a04197405273507375a1a471) = box27686_20_gram398_run0 :=
  box27686_20_gram398_run0_eq

private def box27686_20_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram398_run0 0 0 3 7 (-12112793863356) false).map Grid.toRows)
private def box27686_20_gram398_left : Option (Grid 12) := box27686_20_gram398_leftRows.map Grid.ofRows
private theorem box27686_20_gram398_left_eq : splitChild? row27686Orientation.signs box27686_20_gram398_run0 0 0 3 7 (-12112793863356) false = box27686_20_gram398_left := by decide +kernel

private def box27686_20_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram398_run0 0 0 3 7 (-12112793863356) true).map Grid.toRows)
private def box27686_20_gram398_right : Option (Grid 12) := box27686_20_gram398_rightRows.map Grid.ofRows
private theorem box27686_20_gram398_right_eq : splitChild? row27686Orientation.signs box27686_20_gram398_run0 0 0 3 7 (-12112793863356) true = box27686_20_gram398_right := by decide +kernel

private def box27686_20_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram398_left.bind (run row27686Orientation.signs 32 0x85b985a995b8b59898b695b69673b573957385737692635296718571862163b8b39861a5b79492a387939873a27382735273917381732173a6537692635292a03270a940974097a387a392a390a38793a983b783a2735273a073a371537170313270))).map Grid.toRows)
private def box27686_20_gram399_run0 : Option (Grid 12) := box27686_20_gram399_run0Rows.map Grid.ofRows
private theorem box27686_20_gram399_run0_eq : (box27686_20_gram398_left.bind (run row27686Orientation.signs 32 0x85b985a995b8b59898b695b69673b573957385737692635296718571862163b8b39861a5b79492a387939873a27382735273917381732173a6537692635292a03270a940974097a387a392a390a38793a983b783a2735273a073a371537170313270)) = box27686_20_gram399_run0 := by decide +kernel

private def box27686_20_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram399_run0.bind (run row27686Orientation.signs 17 0x85b985a995b8b59898b695b69673b573957385737692635296718571862163b8b398))).map Grid.toRows)
private def box27686_20_gram399_run32 : Option (Grid 12) := box27686_20_gram399_run32Rows.map Grid.ofRows
private theorem box27686_20_gram399_run32_eq : (box27686_20_gram399_run0.bind (run row27686Orientation.signs 17 0x85b985a995b8b59898b695b69673b573957385737692635296718571862163b8b398)) = box27686_20_gram399_run32 := by decide +kernel

private theorem box27686_20_gram399_run : box27686_20_gram398_left.bind (run row27686Orientation.signs 49 0x85b985a995b8b59898b695b69673b573957385737692635296718571862163b8b39861a5b79492a387939873a27382735273917381732173a6537692635292a03270a940974097a387a392a390a38793a983b783a2735273a073a371537170313270) = box27686_20_gram399_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x85b985a995b8b59898b695b69673b573957385737692635296718571862163b8b39861a5b79492a387939873a27382735273917381732173a6537692635292a03270a940974097a387a392a390a38793a983b783a2735273a073a371537170313270 box27686_20_gram399_run0_eq (box27686_20_gram399_run32_eq)

def box27686_20_gram399 : Tree 12 := .close 49 0x85b985a995b8b59898b695b69673b573957385737692635296718571862163b8b39861a5b79492a387939873a27382735273917381732173a6537692635292a03270a940974097a387a392a390a38793a983b783a2735273a073a371537170313270
private theorem box27686_20_gram399_checked : box27686_20_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram399_run (by decide +kernel)

private def box27686_20_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram398_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b7949174b19397839873a273917381739740b398917497a387a38793a9839873a3717031))).map Grid.toRows)
private def box27686_20_gram400_run0 : Option (Grid 12) := box27686_20_gram400_run0Rows.map Grid.ofRows
private theorem box27686_20_gram400_run0_eq : (box27686_20_gram398_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b7949174b19397839873a273917381739740b398917497a387a38793a9839873a3717031)) = box27686_20_gram400_run0 := by decide +kernel

private theorem box27686_20_gram400_run : box27686_20_gram398_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b7949174b19397839873a273917381739740b398917497a387a38793a9839873a3717031) = box27686_20_gram400_run0 :=
  box27686_20_gram400_run0_eq

def box27686_20_gram400 : Tree 12 := .close 26 0x52b6b265b2a3b573ba81b781b398b198b7949174b19397839873a273917381739740b398917497a387a38793a9839873a3717031
private theorem box27686_20_gram400_checked : box27686_20_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram398_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram400_run (by decide +kernel)

def box27686_20_gram398 : Tree 12 := .split 10 0x632087a36052a341a04197405273507375a1a471 3 7 (-12112793863356) box27686_20_gram399 box27686_20_gram400
private theorem box27686_20_gram398_checked : box27686_20_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram398_run box27686_20_gram398_left_eq box27686_20_gram398_right_eq box27686_20_gram399_checked box27686_20_gram400_checked

def box27686_20_gram396 : Tree 12 := .split 23 0x9840849398408493927380738091847153719831843140313270a94087a375a3a0739143a471a371437197417031 1 10 (127490167093844) box27686_20_gram397 box27686_20_gram398
private theorem box27686_20_gram396_checked : box27686_20_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram392_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram396_run box27686_20_gram396_left_eq box27686_20_gram396_right_eq box27686_20_gram397_checked box27686_20_gram398_checked

def box27686_20_gram392 : Tree 12 := .split 0 0x0 1 7 (-104582511931713) box27686_20_gram393 box27686_20_gram396
private theorem box27686_20_gram392_checked : box27686_20_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram382_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram392_run box27686_20_gram392_left_eq box27686_20_gram392_right_eq box27686_20_gram393_checked box27686_20_gram396_checked

def box27686_20_gram382 : Tree 12 := .split 0 0x0 3 7 (-18052787215374) box27686_20_gram383 box27686_20_gram392
theorem box27686_20_gram382_checked : box27686_20_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram382_run box27686_20_gram382_left_eq box27686_20_gram382_right_eq box27686_20_gram383_checked box27686_20_gram392_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
