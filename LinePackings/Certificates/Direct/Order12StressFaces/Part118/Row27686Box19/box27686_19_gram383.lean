module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram383_run : box27686_19_gram365_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram365_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram365_right

private def box27686_19_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram365_right 0 0 3 7 (-18512424242896) false).map Grid.toRows)
private def box27686_19_gram383_left : Option (Grid 12) := box27686_19_gram383_leftRows.map Grid.ofRows
private theorem box27686_19_gram383_left_eq : splitChild? row27686Orientation.signs box27686_19_gram365_right 0 0 3 7 (-18512424242896) false = box27686_19_gram383_left := by decide +kernel

private def box27686_19_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram365_right 0 0 3 7 (-18512424242896) true).map Grid.toRows)
private def box27686_19_gram383_right : Option (Grid 12) := box27686_19_gram383_rightRows.map Grid.ofRows
private theorem box27686_19_gram383_right_eq : splitChild? row27686Orientation.signs box27686_19_gram365_right 0 0 3 7 (-18512424242896) true = box27686_19_gram383_right := by decide +kernel

private def box27686_19_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram383_left.bind (run row27686Orientation.signs 12 0x9871a94097409741843187a375a3a0739143a37143717031))).map Grid.toRows)
private def box27686_19_gram384_run0 : Option (Grid 12) := box27686_19_gram384_run0Rows.map Grid.ofRows
private theorem box27686_19_gram384_run0_eq : (box27686_19_gram383_left.bind (run row27686Orientation.signs 12 0x9871a94097409741843187a375a3a0739143a37143717031)) = box27686_19_gram384_run0 := by decide +kernel

private theorem box27686_19_gram384_run : box27686_19_gram383_left.bind (run row27686Orientation.signs 12 0x9871a94097409741843187a375a3a0739143a37143717031) = box27686_19_gram384_run0 :=
  box27686_19_gram384_run0_eq

private def box27686_19_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram384_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram384_left : Option (Grid 12) := box27686_19_gram384_leftRows.map Grid.ofRows
private theorem box27686_19_gram384_left_eq : splitChild? row27686Orientation.signs box27686_19_gram384_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram384_left := by decide +kernel

private def box27686_19_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram384_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram384_right : Option (Grid 12) := box27686_19_gram384_rightRows.map Grid.ofRows
private theorem box27686_19_gram384_right_eq : splitChild? row27686Orientation.signs box27686_19_gram384_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram384_right := by decide +kernel

private def box27686_19_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram384_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b791b7a8b39752b6b1a5b793b573ba32b732b7a8b397b375b265b573b792ba32b26597a392a3b573b78192a0a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939873a2735273a041403132709840974087a38493807375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_19_gram385_run0 : Option (Grid 12) := box27686_19_gram385_run0Rows.map Grid.ofRows
private theorem box27686_19_gram385_run0_eq : (box27686_19_gram384_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b791b7a8b39752b6b1a5b793b573ba32b732b7a8b397b375b265b573b792ba32b26597a392a3b573b78192a0a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939873a2735273a041403132709840974087a38493807375a1a4718471a371537143717031)) = box27686_19_gram385_run0 := by decide +kernel

private def box27686_19_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram385_run0.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b791b7a8b39752b6b1a5b793b573ba32b732b7a8b397b375b265b573b792ba32b26597a392a3b573b78192a0))).map Grid.toRows)
private def box27686_19_gram385_run32 : Option (Grid 12) := box27686_19_gram385_run32Rows.map Grid.ofRows
private theorem box27686_19_gram385_run32_eq : (box27686_19_gram385_run0.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b791b7a8b39752b6b1a5b793b573ba32b732b7a8b397b375b265b573b792ba32b26597a392a3b573b78192a0)) = box27686_19_gram385_run32 := by decide +kernel

private theorem box27686_19_gram385_run : box27686_19_gram384_left.bind (run row27686Orientation.signs 58 0x52b6b265b573b273b791b7a8b39752b6b1a5b793b573ba32b732b7a8b397b375b265b573b792ba32b26597a392a3b573b78192a0a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939873a2735273a041403132709840974087a38493807375a1a4718471a371537143717031) = box27686_19_gram385_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b265b573b273b791b7a8b39752b6b1a5b793b573ba32b732b7a8b397b375b265b573b792ba32b26597a392a3b573b78192a0a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939873a2735273a041403132709840974087a38493807375a1a4718471a371537143717031 box27686_19_gram385_run0_eq (box27686_19_gram385_run32_eq)

def box27686_19_gram385 : Tree 12 := .close 58 0x52b6b265b573b273b791b7a8b39752b6b1a5b793b573ba32b732b7a8b397b375b265b573b792ba32b26597a392a3b573b78192a0a9b8b7a8ba81b398b1988793b193a9739873917381739740b39887939873a2735273a041403132709840974087a38493807375a1a4718471a371537143717031
private theorem box27686_19_gram385_checked : box27686_19_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram385_run (by decide +kernel)

private def box27686_19_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram384_right.bind (run row27686Orientation.signs 32 0xb794b783927397319140b39892a387939083a97398738041974080a384939873a273a04197315031403132709840974087a380a38493a983a0738073a4718471a371537143717031))).map Grid.toRows)
private def box27686_19_gram386_run0 : Option (Grid 12) := box27686_19_gram386_run0Rows.map Grid.ofRows
private theorem box27686_19_gram386_run0_eq : (box27686_19_gram384_right.bind (run row27686Orientation.signs 32 0xb794b783927397319140b39892a387939083a97398738041974080a384939873a273a04197315031403132709840974087a380a38493a983a0738073a4718471a371537143717031)) = box27686_19_gram386_run0 := by decide +kernel

private def box27686_19_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram386_run0.bind (run row27686Orientation.signs 4 0xb794b78392739731))).map Grid.toRows)
private def box27686_19_gram386_run32 : Option (Grid 12) := box27686_19_gram386_run32Rows.map Grid.ofRows
private theorem box27686_19_gram386_run32_eq : (box27686_19_gram386_run0.bind (run row27686Orientation.signs 4 0xb794b78392739731)) = box27686_19_gram386_run32 := by decide +kernel

private theorem box27686_19_gram386_run : box27686_19_gram384_right.bind (run row27686Orientation.signs 36 0xb794b783927397319140b39892a387939083a97398738041974080a384939873a273a04197315031403132709840974087a380a38493a983a0738073a4718471a371537143717031) = box27686_19_gram386_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb794b783927397319140b39892a387939083a97398738041974080a384939873a273a04197315031403132709840974087a380a38493a983a0738073a4718471a371537143717031 box27686_19_gram386_run0_eq (box27686_19_gram386_run32_eq)

private def box27686_19_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram386_run32 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram386_left : Option (Grid 12) := box27686_19_gram386_leftRows.map Grid.ofRows
private theorem box27686_19_gram386_left_eq : splitChild? row27686Orientation.signs box27686_19_gram386_run32 0 0 1 10 (150100704149380) false = box27686_19_gram386_left := by decide +kernel

private def box27686_19_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram386_run32 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram386_right : Option (Grid 12) := box27686_19_gram386_rightRows.map Grid.ofRows
private theorem box27686_19_gram386_right_eq : splitChild? row27686Orientation.signs box27686_19_gram386_run32 0 0 1 10 (150100704149380) true = box27686_19_gram386_right := by decide +kernel

private def box27686_19_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram386_left.bind (run row27686Orientation.signs 32 0x743143b9b375b793b7a8b375b573b79292a0ba90a9b8b7a8b265b065b573b792ba90a9b8b7a8b265b065b083b573b792b352ba32b7a8b265b573b792ba32b7a8b265b5739273b792ba329731a9409140b2659083b573b792a051504192a0a940b26580a3b573b79260525471a0415041b265b573527375a1a471))).map Grid.toRows)
private def box27686_19_gram387_run0 : Option (Grid 12) := box27686_19_gram387_run0Rows.map Grid.ofRows
private theorem box27686_19_gram387_run0_eq : (box27686_19_gram386_left.bind (run row27686Orientation.signs 32 0x743143b9b375b793b7a8b375b573b79292a0ba90a9b8b7a8b265b065b573b792ba90a9b8b7a8b265b065b083b573b792b352ba32b7a8b265b573b792ba32b7a8b265b5739273b792ba329731a9409140b2659083b573b792a051504192a0a940b26580a3b573b79260525471a0415041b265b573527375a1a471)) = box27686_19_gram387_run0 := by decide +kernel

private def box27686_19_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram387_run0.bind (run row27686Orientation.signs 29 0x743143b9b375b793b7a8b375b573b79292a0ba90a9b8b7a8b265b065b573b792ba90a9b8b7a8b265b065b083b573b792b352ba32b7a8b265b573))).map Grid.toRows)
private def box27686_19_gram387_run32 : Option (Grid 12) := box27686_19_gram387_run32Rows.map Grid.ofRows
private theorem box27686_19_gram387_run32_eq : (box27686_19_gram387_run0.bind (run row27686Orientation.signs 29 0x743143b9b375b793b7a8b375b573b79292a0ba90a9b8b7a8b265b065b573b792ba90a9b8b7a8b265b065b083b573b792b352ba32b7a8b265b573)) = box27686_19_gram387_run32 := by decide +kernel

private theorem box27686_19_gram387_run : box27686_19_gram386_left.bind (run row27686Orientation.signs 61 0x743143b9b375b793b7a8b375b573b79292a0ba90a9b8b7a8b265b065b573b792ba90a9b8b7a8b265b065b083b573b792b352ba32b7a8b265b573b792ba32b7a8b265b5739273b792ba329731a9409140b2659083b573b792a051504192a0a940b26580a3b573b79260525471a0415041b265b573527375a1a471) = box27686_19_gram387_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x743143b9b375b793b7a8b375b573b79292a0ba90a9b8b7a8b265b065b573b792ba90a9b8b7a8b265b065b083b573b792b352ba32b7a8b265b573b792ba32b7a8b265b5739273b792ba329731a9409140b2659083b573b792a051504192a0a940b26580a3b573b79260525471a0415041b265b573527375a1a471 box27686_19_gram387_run0_eq (box27686_19_gram387_run32_eq)

def box27686_19_gram387 : Tree 12 := .close 61 0x743143b9b375b793b7a8b375b573b79292a0ba90a9b8b7a8b265b065b573b792ba90a9b8b7a8b265b065b083b573b792b352ba32b7a8b265b573b792ba32b7a8b265b5739273b792ba329731a9409140b2659083b573b792a051504192a0a940b26580a3b573b79260525471a0415041b265b573527375a1a471
private theorem box27686_19_gram387_checked : box27686_19_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram386_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram387_run (by decide +kernel)

private def box27686_19_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram386_right.bind (run row27686Orientation.signs 27 0x43b9b375b7a3ba93b793b7a8b398b3759873b573b792ba32973192a09140b26587a392a390a3a983a973b573a273527375a1a371a041))).map Grid.toRows)
private def box27686_19_gram388_run0 : Option (Grid 12) := box27686_19_gram388_run0Rows.map Grid.ofRows
private theorem box27686_19_gram388_run0_eq : (box27686_19_gram386_right.bind (run row27686Orientation.signs 27 0x43b9b375b7a3ba93b793b7a8b398b3759873b573b792ba32973192a09140b26587a392a390a3a983a973b573a273527375a1a371a041)) = box27686_19_gram388_run0 := by decide +kernel

private theorem box27686_19_gram388_run : box27686_19_gram386_right.bind (run row27686Orientation.signs 27 0x43b9b375b7a3ba93b793b7a8b398b3759873b573b792ba32973192a09140b26587a392a390a3a983a973b573a273527375a1a371a041) = box27686_19_gram388_run0 :=
  box27686_19_gram388_run0_eq

def box27686_19_gram388 : Tree 12 := .close 27 0x43b9b375b7a3ba93b793b7a8b398b3759873b573b792ba32973192a09140b26587a392a390a3a983a973b573a273527375a1a371a041
private theorem box27686_19_gram388_checked : box27686_19_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram386_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram388_run (by decide +kernel)

def box27686_19_gram386 : Tree 12 := .split 36 0xb794b783927397319140b39892a387939083a97398738041974080a384939873a273a04197315031403132709840974087a380a38493a983a0738073a4718471a371537143717031 1 10 (150100704149380) box27686_19_gram387 box27686_19_gram388
private theorem box27686_19_gram386_checked : box27686_19_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram384_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram386_run box27686_19_gram386_left_eq box27686_19_gram386_right_eq box27686_19_gram387_checked box27686_19_gram388_checked

def box27686_19_gram384 : Tree 12 := .split 12 0x9871a94097409741843187a375a3a0739143a37143717031 1 7 (-104195473702613) box27686_19_gram385 box27686_19_gram386
private theorem box27686_19_gram384_checked : box27686_19_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram383_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram384_run box27686_19_gram384_left_eq box27686_19_gram384_right_eq box27686_19_gram385_checked box27686_19_gram386_checked

private def box27686_19_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram383_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_19_gram389_run0 : Option (Grid 12) := box27686_19_gram389_run0Rows.map Grid.ofRows
private theorem box27686_19_gram389_run0_eq : (box27686_19_gram383_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_19_gram389_run0 := by decide +kernel

private theorem box27686_19_gram389_run : box27686_19_gram383_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_19_gram389_run0 :=
  box27686_19_gram389_run0_eq

private def box27686_19_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram389_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram389_left : Option (Grid 12) := box27686_19_gram389_leftRows.map Grid.ofRows
private theorem box27686_19_gram389_left_eq : splitChild? row27686Orientation.signs box27686_19_gram389_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram389_left := by decide +kernel

private def box27686_19_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram389_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram389_right : Option (Grid 12) := box27686_19_gram389_rightRows.map Grid.ofRows
private theorem box27686_19_gram389_right_eq : splitChild? row27686Orientation.signs box27686_19_gram389_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram389_right := by decide +kernel

private def box27686_19_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram389_left.bind (run row27686Orientation.signs 17 0xa9409840849380739871847140313270974087a38473a073a471a371437197417031))).map Grid.toRows)
private def box27686_19_gram390_run0 : Option (Grid 12) := box27686_19_gram390_run0Rows.map Grid.ofRows
private theorem box27686_19_gram390_run0_eq : (box27686_19_gram389_left.bind (run row27686Orientation.signs 17 0xa9409840849380739871847140313270974087a38473a073a471a371437197417031)) = box27686_19_gram390_run0 := by decide +kernel

private theorem box27686_19_gram390_run : box27686_19_gram389_left.bind (run row27686Orientation.signs 17 0xa9409840849380739871847140313270974087a38473a073a471a371437197417031) = box27686_19_gram390_run0 :=
  box27686_19_gram390_run0_eq

private def box27686_19_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram390_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram390_left : Option (Grid 12) := box27686_19_gram390_leftRows.map Grid.ofRows
private theorem box27686_19_gram390_left_eq : splitChild? row27686Orientation.signs box27686_19_gram390_run0 0 0 1 10 (150100704149380) false = box27686_19_gram390_left := by decide +kernel

private def box27686_19_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram390_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram390_right : Option (Grid 12) := box27686_19_gram390_rightRows.map Grid.ofRows
private theorem box27686_19_gram390_right_eq : splitChild? row27686Orientation.signs box27686_19_gram390_run0 0 0 1 10 (150100704149380) true = box27686_19_gram390_right := by decide +kernel

private def box27686_19_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram390_left.bind (run row27686Orientation.signs 4 0x8793a04175a1a471))).map Grid.toRows)
private def box27686_19_gram391_run0 : Option (Grid 12) := box27686_19_gram391_run0Rows.map Grid.ofRows
private theorem box27686_19_gram391_run0_eq : (box27686_19_gram390_left.bind (run row27686Orientation.signs 4 0x8793a04175a1a471)) = box27686_19_gram391_run0 := by decide +kernel

private theorem box27686_19_gram391_run : box27686_19_gram390_left.bind (run row27686Orientation.signs 4 0x8793a04175a1a471) = box27686_19_gram391_run0 :=
  box27686_19_gram391_run0_eq

private def box27686_19_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram391_run0 0 0 3 7 (-12565196178403) false).map Grid.toRows)
private def box27686_19_gram391_left : Option (Grid 12) := box27686_19_gram391_leftRows.map Grid.ofRows
private theorem box27686_19_gram391_left_eq : splitChild? row27686Orientation.signs box27686_19_gram391_run0 0 0 3 7 (-12565196178403) false = box27686_19_gram391_left := by decide +kernel

private def box27686_19_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram391_run0 0 0 3 7 (-12565196178403) true).map Grid.toRows)
private def box27686_19_gram391_right : Option (Grid 12) := box27686_19_gram391_rightRows.map Grid.ofRows
private theorem box27686_19_gram391_right_eq : splitChild? row27686Orientation.signs box27686_19_gram391_run0 0 0 3 7 (-12565196178403) true = box27686_19_gram391_right := by decide +kernel

private def box27686_19_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram391_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073403132709740b39887a387939873a371537143717031))).map Grid.toRows)
private def box27686_19_gram392_run0 : Option (Grid 12) := box27686_19_gram392_run0Rows.map Grid.ofRows
private theorem box27686_19_gram392_run0_eq : (box27686_19_gram391_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073403132709740b39887a387939873a371537143717031)) = box27686_19_gram392_run0 := by decide +kernel

private def box27686_19_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram392_run0.bind (run row27686Orientation.signs 7 0xb253b562b352b532b3a9a9b8b2a8))).map Grid.toRows)
private def box27686_19_gram392_run32 : Option (Grid 12) := box27686_19_gram392_run32Rows.map Grid.ofRows
private theorem box27686_19_gram392_run32_eq : (box27686_19_gram392_run0.bind (run row27686Orientation.signs 7 0xb253b562b352b532b3a9a9b8b2a8)) = box27686_19_gram392_run32 := by decide +kernel

private theorem box27686_19_gram392_run : box27686_19_gram391_left.bind (run row27686Orientation.signs 39 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073403132709740b39887a387939873a371537143717031) = box27686_19_gram392_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073403132709740b39887a387939873a371537143717031 box27686_19_gram392_run0_eq (box27686_19_gram392_run32_eq)

def box27686_19_gram392 : Tree 12 := .close 39 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073403132709740b39887a387939873a371537143717031
private theorem box27686_19_gram392_checked : box27686_19_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram392_run (by decide +kernel)

private def box27686_19_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram391_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b3a9b398b198b2658793b1939873b573a273527391733270a9409740b398b79497a387a390a3a983b7839873a073a37153717031))).map Grid.toRows)
private def box27686_19_gram393_run0 : Option (Grid 12) := box27686_19_gram393_run0Rows.map Grid.ofRows
private theorem box27686_19_gram393_run0_eq : (box27686_19_gram391_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b3a9b398b198b2658793b1939873b573a273527391733270a9409740b398b79497a387a390a3a983b7839873a073a37153717031)) = box27686_19_gram393_run0 := by decide +kernel

private theorem box27686_19_gram393_run : box27686_19_gram391_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b3a9b398b198b2658793b1939873b573a273527391733270a9409740b398b79497a387a390a3a983b7839873a073a37153717031) = box27686_19_gram393_run0 :=
  box27686_19_gram393_run0_eq

def box27686_19_gram393 : Tree 12 := .close 32 0x52b6b2a3b573ba32b732b781b3a9b398b198b2658793b1939873b573a273527391733270a9409740b398b79497a387a390a3a983b7839873a073a37153717031
private theorem box27686_19_gram393_checked : box27686_19_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram393_run (by decide +kernel)

def box27686_19_gram391 : Tree 12 := .split 4 0x8793a04175a1a471 3 7 (-12565196178403) box27686_19_gram392 box27686_19_gram393
private theorem box27686_19_gram391_checked : box27686_19_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram390_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram391_run box27686_19_gram391_left_eq box27686_19_gram391_right_eq box27686_19_gram392_checked box27686_19_gram393_checked

private def box27686_19_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram390_right.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba819140b398b193b783978398738273527381735371b39887a375a392a380a38793a9839873a27391735371a341a041a940974087a390a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_19_gram394_run0 : Option (Grid 12) := box27686_19_gram394_run0Rows.map Grid.ofRows
private theorem box27686_19_gram394_run0_eq : (box27686_19_gram390_right.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba819140b398b193b783978398738273527381735371b39887a375a392a380a38793a9839873a27391735371a341a041a940974087a390a3a98375a1a471a371a041)) = box27686_19_gram394_run0 := by decide +kernel

private def box27686_19_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram394_run0.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba81))).map Grid.toRows)
private def box27686_19_gram394_run32 : Option (Grid 12) := box27686_19_gram394_run32Rows.map Grid.ofRows
private theorem box27686_19_gram394_run32_eq : (box27686_19_gram394_run0.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba81)) = box27686_19_gram394_run32 := by decide +kernel

private def box27686_19_gram394_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram394_run32.bind (run row27686Orientation.signs 22 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b265))).map Grid.toRows)
private def box27686_19_gram394_run64 : Option (Grid 12) := box27686_19_gram394_run64Rows.map Grid.ofRows
private theorem box27686_19_gram394_run64_eq : (box27686_19_gram394_run32.bind (run row27686Orientation.signs 22 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b265)) = box27686_19_gram394_run64 := by decide +kernel

private theorem box27686_19_gram394_run : box27686_19_gram390_right.bind (run row27686Orientation.signs 86 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba819140b398b193b783978398738273527381735371b39887a375a392a380a38793a9839873a27391735371a341a041a940974087a390a3a98375a1a471a371a041) = box27686_19_gram394_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba819140b398b193b783978398738273527381735371b39887a375a392a380a38793a9839873a27391735371a341a041a940974087a390a3a98375a1a471a371a041 box27686_19_gram394_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba81 box27686_19_gram394_run32_eq (box27686_19_gram394_run64_eq))

def box27686_19_gram394 : Tree 12 := .close 86 0xb2535372b562b3a9a9b8a3b8b2a8b39752b6b375b26597a3ba93b793b573b732a940a9b8b7a8b2a8b375b26590a3b573b792ba3292a0a9b8b7a8b375b26592a3b573b792ba3292a0a9b8b7a8b375b265b573b792ba32a940b7a8b2659083b5738091ba8192a0b7a8b193ba819140b398b193b783978398738273527381735371b39887a375a392a380a38793a9839873a27391735371a341a041a940974087a390a3a98375a1a471a371a041
private theorem box27686_19_gram394_checked : box27686_19_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram394_run (by decide +kernel)

def box27686_19_gram390 : Tree 12 := .split 17 0xa9409840849380739871847140313270974087a38473a073a471a371437197417031 1 10 (150100704149380) box27686_19_gram391 box27686_19_gram394
private theorem box27686_19_gram390_checked : box27686_19_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram389_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram390_run box27686_19_gram390_left_eq box27686_19_gram390_right_eq box27686_19_gram391_checked box27686_19_gram394_checked

private def box27686_19_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram389_right.bind (run row27686Orientation.signs 20 0x8041a940849398408493807384719741983150314031327087a38473a0739143a371537143717031))).map Grid.toRows)
private def box27686_19_gram395_run0 : Option (Grid 12) := box27686_19_gram395_run0Rows.map Grid.ofRows
private theorem box27686_19_gram395_run0_eq : (box27686_19_gram389_right.bind (run row27686Orientation.signs 20 0x8041a940849398408493807384719741983150314031327087a38473a0739143a371537143717031)) = box27686_19_gram395_run0 := by decide +kernel

private theorem box27686_19_gram395_run : box27686_19_gram389_right.bind (run row27686Orientation.signs 20 0x8041a940849398408493807384719741983150314031327087a38473a0739143a371537143717031) = box27686_19_gram395_run0 :=
  box27686_19_gram395_run0_eq

private def box27686_19_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram395_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram395_left : Option (Grid 12) := box27686_19_gram395_leftRows.map Grid.ofRows
private theorem box27686_19_gram395_left_eq : splitChild? row27686Orientation.signs box27686_19_gram395_run0 0 0 1 10 (150100704149380) false = box27686_19_gram395_left := by decide +kernel

private def box27686_19_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram395_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram395_right : Option (Grid 12) := box27686_19_gram395_rightRows.map Grid.ofRows
private theorem box27686_19_gram395_right_eq : splitChild? row27686Orientation.signs box27686_19_gram395_run0 0 0 1 10 (150100704149380) true = box27686_19_gram395_right := by decide +kernel

private def box27686_19_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram395_left.bind (run row27686Orientation.signs 8 0x9740632075a360525371527375a1a471))).map Grid.toRows)
private def box27686_19_gram396_run0 : Option (Grid 12) := box27686_19_gram396_run0Rows.map Grid.ofRows
private theorem box27686_19_gram396_run0_eq : (box27686_19_gram395_left.bind (run row27686Orientation.signs 8 0x9740632075a360525371527375a1a471)) = box27686_19_gram396_run0 := by decide +kernel

private theorem box27686_19_gram396_run : box27686_19_gram395_left.bind (run row27686Orientation.signs 8 0x9740632075a360525371527375a1a471) = box27686_19_gram396_run0 :=
  box27686_19_gram396_run0_eq

private def box27686_19_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram396_run0 0 0 3 7 (-12565196178403) false).map Grid.toRows)
private def box27686_19_gram396_left : Option (Grid 12) := box27686_19_gram396_leftRows.map Grid.ofRows
private theorem box27686_19_gram396_left_eq : splitChild? row27686Orientation.signs box27686_19_gram396_run0 0 0 3 7 (-12565196178403) false = box27686_19_gram396_left := by decide +kernel

private def box27686_19_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram396_run0 0 0 3 7 (-12565196178403) true).map Grid.toRows)
private def box27686_19_gram396_right : Option (Grid 12) := box27686_19_gram396_rightRows.map Grid.ofRows
private theorem box27686_19_gram396_right_eq : splitChild? row27686Orientation.signs box27686_19_gram396_run0 0 0 3 7 (-12565196178403) true = box27686_19_gram396_right := by decide +kernel

private def box27686_19_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram396_left.bind (run row27686Orientation.signs 32 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b783978390839873a2735273917321738073a653635260525371a051a04180415031403132709740b39887a375a38793849390839873527380735073a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram397_run0 : Option (Grid 12) := box27686_19_gram397_run0Rows.map Grid.ofRows
private theorem box27686_19_gram397_run0_eq : (box27686_19_gram396_left.bind (run row27686Orientation.signs 32 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b783978390839873a2735273917321738073a653635260525371a051a04180415031403132709740b39887a375a38793849390839873527380735073a3715371437170313270)) = box27686_19_gram397_run0 := by decide +kernel

private def box27686_19_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram397_run0.bind (run row27686Orientation.signs 32 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b78397839083))).map Grid.toRows)
private def box27686_19_gram397_run32 : Option (Grid 12) := box27686_19_gram397_run32Rows.map Grid.ofRows
private theorem box27686_19_gram397_run32_eq : (box27686_19_gram397_run0.bind (run row27686Orientation.signs 32 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b78397839083)) = box27686_19_gram397_run32 := by decide +kernel

private def box27686_19_gram397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram397_run32.bind (run row27686Orientation.signs 8 0x7693967397537653763263b996b895b6))).map Grid.toRows)
private def box27686_19_gram397_run64 : Option (Grid 12) := box27686_19_gram397_run64Rows.map Grid.ofRows
private theorem box27686_19_gram397_run64_eq : (box27686_19_gram397_run32.bind (run row27686Orientation.signs 8 0x7693967397537653763263b996b895b6)) = box27686_19_gram397_run64 := by decide +kernel

private theorem box27686_19_gram397_run : box27686_19_gram396_left.bind (run row27686Orientation.signs 72 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b783978390839873a2735273917321738073a653635260525371a051a04180415031403132709740b39887a375a38793849390839873527380735073a3715371437170313270) = box27686_19_gram397_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b783978390839873a2735273917321738073a653635260525371a051a04180415031403132709740b39887a375a38793849390839873527380735073a3715371437170313270 box27686_19_gram397_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b78397839083 box27686_19_gram397_run32_eq (box27686_19_gram397_run64_eq))

def box27686_19_gram397 : Tree 12 := .close 72 0x7693967397537653763263b996b895b6b375b573b7928621961086b9b39861a5b265928390839873b5738273917381738073635260525031a62192a0a94097409610b39861a5b7948793b783978390839873a2735273917321738073a653635260525371a051a04180415031403132709740b39887a375a38793849390839873527380735073a3715371437170313270
private theorem box27686_19_gram397_checked : box27686_19_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram396_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram397_run (by decide +kernel)

private def box27686_19_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram396_right.bind (run row27686Orientation.signs 32 0x9762965276919681926186b996b895b661a59681a621862186b996b861a5b573a621862192a0a9409140961061a5b783908395738273817380736052a0515031a621b39861a5b794879397839873a2735273917321735073a653635253713270974087a375a39083987352738073a371537170313270))).map Grid.toRows)
private def box27686_19_gram398_run0 : Option (Grid 12) := box27686_19_gram398_run0Rows.map Grid.ofRows
private theorem box27686_19_gram398_run0_eq : (box27686_19_gram396_right.bind (run row27686Orientation.signs 32 0x9762965276919681926186b996b895b661a59681a621862186b996b861a5b573a621862192a0a9409140961061a5b783908395738273817380736052a0515031a621b39861a5b794879397839873a2735273917321735073a653635253713270974087a375a39083987352738073a371537170313270)) = box27686_19_gram398_run0 := by decide +kernel

private def box27686_19_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram398_run0.bind (run row27686Orientation.signs 27 0x9762965276919681926186b996b895b661a59681a621862186b996b861a5b573a621862192a0a9409140961061a5b783908395738273))).map Grid.toRows)
private def box27686_19_gram398_run32 : Option (Grid 12) := box27686_19_gram398_run32Rows.map Grid.ofRows
private theorem box27686_19_gram398_run32_eq : (box27686_19_gram398_run0.bind (run row27686Orientation.signs 27 0x9762965276919681926186b996b895b661a59681a621862186b996b861a5b573a621862192a0a9409140961061a5b783908395738273)) = box27686_19_gram398_run32 := by decide +kernel

private theorem box27686_19_gram398_run : box27686_19_gram396_right.bind (run row27686Orientation.signs 59 0x9762965276919681926186b996b895b661a59681a621862186b996b861a5b573a621862192a0a9409140961061a5b783908395738273817380736052a0515031a621b39861a5b794879397839873a2735273917321735073a653635253713270974087a375a39083987352738073a371537170313270) = box27686_19_gram398_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9762965276919681926186b996b895b661a59681a621862186b996b861a5b573a621862192a0a9409140961061a5b783908395738273817380736052a0515031a621b39861a5b794879397839873a2735273917321735073a653635253713270974087a375a39083987352738073a371537170313270 box27686_19_gram398_run0_eq (box27686_19_gram398_run32_eq)

def box27686_19_gram398 : Tree 12 := .close 59 0x9762965276919681926186b996b895b661a59681a621862186b996b861a5b573a621862192a0a9409140961061a5b783908395738273817380736052a0515031a621b39861a5b794879397839873a2735273917321735073a653635253713270974087a375a39083987352738073a371537170313270
private theorem box27686_19_gram398_checked : box27686_19_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram396_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram398_run (by decide +kernel)

def box27686_19_gram396 : Tree 12 := .split 8 0x9740632075a360525371527375a1a471 3 7 (-12565196178403) box27686_19_gram397 box27686_19_gram398
private theorem box27686_19_gram396_checked : box27686_19_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram395_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram396_run box27686_19_gram396_left_eq box27686_19_gram396_right_eq box27686_19_gram397_checked box27686_19_gram398_checked

private def box27686_19_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram395_right.bind (run row27686Orientation.signs 32 0xa940961061a590a3a6536352605250415031a940527353716320b398a67587a375a390a387939873917360525371a341a041974087a390a3a983527375a1a471a371a041))).map Grid.toRows)
private def box27686_19_gram399_run0 : Option (Grid 12) := box27686_19_gram399_run0Rows.map Grid.ofRows
private theorem box27686_19_gram399_run0_eq : (box27686_19_gram395_right.bind (run row27686Orientation.signs 32 0xa940961061a590a3a6536352605250415031a940527353716320b398a67587a375a390a387939873917360525371a341a041974087a390a3a983527375a1a471a371a041)) = box27686_19_gram399_run0 := by decide +kernel

private def box27686_19_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram399_run0.bind (run row27686Orientation.signs 2 0xa9409610))).map Grid.toRows)
private def box27686_19_gram399_run32 : Option (Grid 12) := box27686_19_gram399_run32Rows.map Grid.ofRows
private theorem box27686_19_gram399_run32_eq : (box27686_19_gram399_run0.bind (run row27686Orientation.signs 2 0xa9409610)) = box27686_19_gram399_run32 := by decide +kernel

private theorem box27686_19_gram399_run : box27686_19_gram395_right.bind (run row27686Orientation.signs 34 0xa940961061a590a3a6536352605250415031a940527353716320b398a67587a375a390a387939873917360525371a341a041974087a390a3a983527375a1a471a371a041) = box27686_19_gram399_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa940961061a590a3a6536352605250415031a940527353716320b398a67587a375a390a387939873917360525371a341a041974087a390a3a983527375a1a471a371a041 box27686_19_gram399_run0_eq (box27686_19_gram399_run32_eq)

private def box27686_19_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram399_run32 0 0 3 7 (-12565196178403) false).map Grid.toRows)
private def box27686_19_gram399_left : Option (Grid 12) := box27686_19_gram399_leftRows.map Grid.ofRows
private theorem box27686_19_gram399_left_eq : splitChild? row27686Orientation.signs box27686_19_gram399_run32 0 0 3 7 (-12565196178403) false = box27686_19_gram399_left := by decide +kernel

private def box27686_19_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram399_run32 0 0 3 7 (-12565196178403) true).map Grid.toRows)
private def box27686_19_gram399_right : Option (Grid 12) := box27686_19_gram399_rightRows.map Grid.ofRows
private theorem box27686_19_gram399_right_eq : splitChild? row27686Orientation.signs box27686_19_gram399_run32 0 0 3 7 (-12565196178403) true = box27686_19_gram399_right := by decide +kernel

private def box27686_19_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram399_left.bind (run row27686Orientation.signs 32 0x52b65296b2a39673b5735273b792769295626352ba3276326371962192a032a0a940974091409610b39861a5b265b79492a397839873b5739573a273527391732173a6536352605276325371a041403132a0a9409740b398b79487a375a390a3b7839873a2735273a073a371437170313270))).map Grid.toRows)
private def box27686_19_gram400_run0 : Option (Grid 12) := box27686_19_gram400_run0Rows.map Grid.ofRows
private theorem box27686_19_gram400_run0_eq : (box27686_19_gram399_left.bind (run row27686Orientation.signs 32 0x52b65296b2a39673b5735273b792769295626352ba3276326371962192a032a0a940974091409610b39861a5b265b79492a397839873b5739573a273527391732173a6536352605276325371a041403132a0a9409740b398b79487a375a390a3b7839873a2735273a073a371437170313270)) = box27686_19_gram400_run0 := by decide +kernel

private def box27686_19_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram400_run0.bind (run row27686Orientation.signs 25 0x52b65296b2a39673b5735273b792769295626352ba3276326371962192a032a0a940974091409610b39861a5b265b79492a3))).map Grid.toRows)
private def box27686_19_gram400_run32 : Option (Grid 12) := box27686_19_gram400_run32Rows.map Grid.ofRows
private theorem box27686_19_gram400_run32_eq : (box27686_19_gram400_run0.bind (run row27686Orientation.signs 25 0x52b65296b2a39673b5735273b792769295626352ba3276326371962192a032a0a940974091409610b39861a5b265b79492a3)) = box27686_19_gram400_run32 := by decide +kernel

private theorem box27686_19_gram400_run : box27686_19_gram399_left.bind (run row27686Orientation.signs 57 0x52b65296b2a39673b5735273b792769295626352ba3276326371962192a032a0a940974091409610b39861a5b265b79492a397839873b5739573a273527391732173a6536352605276325371a041403132a0a9409740b398b79487a375a390a3b7839873a2735273a073a371437170313270) = box27686_19_gram400_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b65296b2a39673b5735273b792769295626352ba3276326371962192a032a0a940974091409610b39861a5b265b79492a397839873b5739573a273527391732173a6536352605276325371a041403132a0a9409740b398b79487a375a390a3b7839873a2735273a073a371437170313270 box27686_19_gram400_run0_eq (box27686_19_gram400_run32_eq)

def box27686_19_gram400 : Tree 12 := .close 57 0x52b65296b2a39673b5735273b792769295626352ba3276326371962192a032a0a940974091409610b39861a5b265b79492a397839873b5739573a273527391732173a6536352605276325371a041403132a0a9409740b398b79487a375a390a3b7839873a2735273a073a371437170313270
private theorem box27686_19_gram400_checked : box27686_19_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram399_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram400_run (by decide +kernel)

private def box27686_19_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram399_right.bind (run row27686Orientation.signs 32 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371a051a62186213270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a371537170313270))).map Grid.toRows)
private def box27686_19_gram401_run0 : Option (Grid 12) := box27686_19_gram401_run0Rows.map Grid.ofRows
private theorem box27686_19_gram401_run0_eq : (box27686_19_gram399_right.bind (run row27686Orientation.signs 32 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371a051a62186213270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a371537170313270)) = box27686_19_gram401_run0 := by decide +kernel

private def box27686_19_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram401_run0.bind (run row27686Orientation.signs 32 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371))).map Grid.toRows)
private def box27686_19_gram401_run32 : Option (Grid 12) := box27686_19_gram401_run32Rows.map Grid.ofRows
private theorem box27686_19_gram401_run32_eq : (box27686_19_gram401_run0.bind (run row27686Orientation.signs 32 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371)) = box27686_19_gram401_run32 := by decide +kernel

private def box27686_19_gram401_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram401_run32.bind (run row27686Orientation.signs 14 0x763276919761763196219140961063b996b861a5a675b37592a390a3))).map Grid.toRows)
private def box27686_19_gram401_run64 : Option (Grid 12) := box27686_19_gram401_run64Rows.map Grid.ofRows
private theorem box27686_19_gram401_run64_eq : (box27686_19_gram401_run32.bind (run row27686Orientation.signs 14 0x763276919761763196219140961063b996b861a5a675b37592a390a3)) = box27686_19_gram401_run64 := by decide +kernel

private theorem box27686_19_gram401_run : box27686_19_gram399_right.bind (run row27686Orientation.signs 78 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371a051a62186213270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a371537170313270) = box27686_19_gram401_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371a051a62186213270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a371537170313270 box27686_19_gram401_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371 box27686_19_gram401_run32_eq (box27686_19_gram401_run64_eq))

def box27686_19_gram401 : Tree 12 := .close 78 0x763276919761763196219140961063b996b861a5a675b37592a390a3b573a2732173b79276927632a621862192a032a0a940961086b996b8b39861a5b265b79492a390a397839873b573a27382735273917381732173635260525371a051a62186213270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a371537170313270
private theorem box27686_19_gram401_checked : box27686_19_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram399_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram401_run (by decide +kernel)

def box27686_19_gram399 : Tree 12 := .split 34 0xa940961061a590a3a6536352605250415031a940527353716320b398a67587a375a390a387939873917360525371a341a041974087a390a3a983527375a1a471a371a041 3 7 (-12565196178403) box27686_19_gram400 box27686_19_gram401
private theorem box27686_19_gram399_checked : box27686_19_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram395_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram399_run box27686_19_gram399_left_eq box27686_19_gram399_right_eq box27686_19_gram400_checked box27686_19_gram401_checked

def box27686_19_gram395 : Tree 12 := .split 20 0x8041a940849398408493807384719741983150314031327087a38473a0739143a371537143717031 1 10 (150100704149380) box27686_19_gram396 box27686_19_gram399
private theorem box27686_19_gram395_checked : box27686_19_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram389_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram395_run box27686_19_gram395_left_eq box27686_19_gram395_right_eq box27686_19_gram396_checked box27686_19_gram399_checked

def box27686_19_gram389 : Tree 12 := .split 2 0x87a3a371 1 7 (-104195473702613) box27686_19_gram390 box27686_19_gram395
private theorem box27686_19_gram389_checked : box27686_19_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram383_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram389_run box27686_19_gram389_left_eq box27686_19_gram389_right_eq box27686_19_gram390_checked box27686_19_gram395_checked

def box27686_19_gram383 : Tree 12 := .split 0 0x0 3 7 (-18512424242896) box27686_19_gram384 box27686_19_gram389
theorem box27686_19_gram383_checked : box27686_19_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram365_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram383_run box27686_19_gram383_left_eq box27686_19_gram383_right_eq box27686_19_gram384_checked box27686_19_gram389_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
