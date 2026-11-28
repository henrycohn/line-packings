module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram310_left.bind (run row27686Orientation.signs 8 0x97419140a941954140319143a4714371))).map Grid.toRows)
private def box27686_15_gram311_run0 : Option (Grid 12) := box27686_15_gram311_run0Rows.map Grid.ofRows
private theorem box27686_15_gram311_run0_eq : (box27686_15_gram310_left.bind (run row27686Orientation.signs 8 0x97419140a941954140319143a4714371)) = box27686_15_gram311_run0 := by decide +kernel

private theorem box27686_15_gram311_run : box27686_15_gram310_left.bind (run row27686Orientation.signs 8 0x97419140a941954140319143a4714371) = box27686_15_gram311_run0 :=
  box27686_15_gram311_run0_eq

private def box27686_15_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram311_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram311_left : Option (Grid 12) := box27686_15_gram311_leftRows.map Grid.ofRows
private theorem box27686_15_gram311_left_eq : splitChild? row27686Orientation.signs box27686_15_gram311_run0 0 0 1 10 (137347822306155) false = box27686_15_gram311_left := by decide +kernel

private def box27686_15_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram311_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram311_right : Option (Grid 12) := box27686_15_gram311_rightRows.map Grid.ofRows
private theorem box27686_15_gram311_right_eq : splitChild? row27686Orientation.signs box27686_15_gram311_run0 0 0 1 10 (137347822306155) true = box27686_15_gram311_right := by decide +kernel

private theorem box27686_15_gram312_run : box27686_15_gram311_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram311_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram311_left

private def box27686_15_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram311_left 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram312_left : Option (Grid 12) := box27686_15_gram312_leftRows.map Grid.ofRows
private theorem box27686_15_gram312_left_eq : splitChild? row27686Orientation.signs box27686_15_gram311_left 0 0 3 7 (-20338269811481) false = box27686_15_gram312_left := by decide +kernel

private def box27686_15_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram311_left 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram312_right : Option (Grid 12) := box27686_15_gram312_rightRows.map Grid.ofRows
private theorem box27686_15_gram312_right_eq : splitChild? row27686Orientation.signs box27686_15_gram311_left 0 0 3 7 (-20338269811481) true = box27686_15_gram312_right := by decide +kernel

private theorem box27686_15_gram313_run : box27686_15_gram312_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram312_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram312_left

private def box27686_15_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram312_left 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram313_left : Option (Grid 12) := box27686_15_gram313_leftRows.map Grid.ofRows
private theorem box27686_15_gram313_left_eq : splitChild? row27686Orientation.signs box27686_15_gram312_left 0 0 1 7 (-102650048262245) false = box27686_15_gram313_left := by decide +kernel

private def box27686_15_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram312_left 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram313_right : Option (Grid 12) := box27686_15_gram313_rightRows.map Grid.ofRows
private theorem box27686_15_gram313_right_eq : splitChild? row27686Orientation.signs box27686_15_gram312_left 0 0 1 7 (-102650048262245) true = box27686_15_gram313_right := by decide +kernel

private def box27686_15_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram313_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_15_gram314_run0 : Option (Grid 12) := box27686_15_gram314_run0Rows.map Grid.ofRows
private theorem box27686_15_gram314_run0_eq : (box27686_15_gram313_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_15_gram314_run0 := by decide +kernel

private theorem box27686_15_gram314_run : box27686_15_gram313_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_15_gram314_run0 :=
  box27686_15_gram314_run0_eq

def box27686_15_gram314 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_15_gram314_checked : box27686_15_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram314_run (by decide +kernel)

private def box27686_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram313_right.bind (run row27686Orientation.signs 24 0xb783b398b79487939873927397313270a94097409140a073987153714031974087a375a3a471a3715371437173417031))).map Grid.toRows)
private def box27686_15_gram315_run0 : Option (Grid 12) := box27686_15_gram315_run0Rows.map Grid.ofRows
private theorem box27686_15_gram315_run0_eq : (box27686_15_gram313_right.bind (run row27686Orientation.signs 24 0xb783b398b79487939873927397313270a94097409140a073987153714031974087a375a3a471a3715371437173417031)) = box27686_15_gram315_run0 := by decide +kernel

private theorem box27686_15_gram315_run : box27686_15_gram313_right.bind (run row27686Orientation.signs 24 0xb783b398b79487939873927397313270a94097409140a073987153714031974087a375a3a471a3715371437173417031) = box27686_15_gram315_run0 :=
  box27686_15_gram315_run0_eq

private def box27686_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram315_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram315_left : Option (Grid 12) := box27686_15_gram315_leftRows.map Grid.ofRows
private theorem box27686_15_gram315_left_eq : splitChild? row27686Orientation.signs box27686_15_gram315_run0 0 0 1 10 (125781897624851) false = box27686_15_gram315_left := by decide +kernel

private def box27686_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram315_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram315_right : Option (Grid 12) := box27686_15_gram315_rightRows.map Grid.ofRows
private theorem box27686_15_gram315_right_eq : splitChild? row27686Orientation.signs box27686_15_gram315_run0 0 0 1 10 (125781897624851) true = box27686_15_gram315_right := by decide +kernel

private def box27686_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram315_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a9838073a471a371))).map Grid.toRows)
private def box27686_15_gram316_run0 : Option (Grid 12) := box27686_15_gram316_run0Rows.map Grid.ofRows
private theorem box27686_15_gram316_run0_eq : (box27686_15_gram315_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a9838073a471a371)) = box27686_15_gram316_run0 := by decide +kernel

private theorem box27686_15_gram316_run : box27686_15_gram315_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a9838073a471a371) = box27686_15_gram316_run0 :=
  box27686_15_gram316_run0_eq

def box27686_15_gram316 : Tree 12 := .close 9 0x40a880a4a09480a38493a9838073a471a371
private theorem box27686_15_gram316_checked : box27686_15_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram316_run (by decide +kernel)

private def box27686_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram315_right.bind (run row27686Orientation.signs 30 0x53b995b8b5a8b3a8ba98b375ba93b793987395738573b792b352ba32a940b26597a387a392a390a3a983b573a2735273a07375a1a471a371a341a041))).map Grid.toRows)
private def box27686_15_gram317_run0 : Option (Grid 12) := box27686_15_gram317_run0Rows.map Grid.ofRows
private theorem box27686_15_gram317_run0_eq : (box27686_15_gram315_right.bind (run row27686Orientation.signs 30 0x53b995b8b5a8b3a8ba98b375ba93b793987395738573b792b352ba32a940b26597a387a392a390a3a983b573a2735273a07375a1a471a371a341a041)) = box27686_15_gram317_run0 := by decide +kernel

private theorem box27686_15_gram317_run : box27686_15_gram315_right.bind (run row27686Orientation.signs 30 0x53b995b8b5a8b3a8ba98b375ba93b793987395738573b792b352ba32a940b26597a387a392a390a3a983b573a2735273a07375a1a471a371a341a041) = box27686_15_gram317_run0 :=
  box27686_15_gram317_run0_eq

def box27686_15_gram317 : Tree 12 := .close 30 0x53b995b8b5a8b3a8ba98b375ba93b793987395738573b792b352ba32a940b26597a387a392a390a3a983b573a2735273a07375a1a471a371a341a041
private theorem box27686_15_gram317_checked : box27686_15_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram317_run (by decide +kernel)

def box27686_15_gram315 : Tree 12 := .split 24 0xb783b398b79487939873927397313270a94097409140a073987153714031974087a375a3a471a3715371437173417031 1 10 (125781897624851) box27686_15_gram316 box27686_15_gram317
private theorem box27686_15_gram315_checked : box27686_15_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram313_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram315_run box27686_15_gram315_left_eq box27686_15_gram315_right_eq box27686_15_gram316_checked box27686_15_gram317_checked

def box27686_15_gram313 : Tree 12 := .split 0 0x0 1 7 (-102650048262245) box27686_15_gram314 box27686_15_gram315
private theorem box27686_15_gram313_checked : box27686_15_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram312_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram313_run box27686_15_gram313_left_eq box27686_15_gram313_right_eq box27686_15_gram314_checked box27686_15_gram315_checked

private theorem box27686_15_gram318_run : box27686_15_gram312_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram312_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram312_right

private def box27686_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram312_right 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram318_left : Option (Grid 12) := box27686_15_gram318_leftRows.map Grid.ofRows
private theorem box27686_15_gram318_left_eq : splitChild? row27686Orientation.signs box27686_15_gram312_right 0 0 1 7 (-102650048262245) false = box27686_15_gram318_left := by decide +kernel

private def box27686_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram312_right 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram318_right : Option (Grid 12) := box27686_15_gram318_rightRows.map Grid.ofRows
private theorem box27686_15_gram318_right_eq : splitChild? row27686Orientation.signs box27686_15_gram312_right 0 0 1 7 (-102650048262245) true = box27686_15_gram318_right := by decide +kernel

private def box27686_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram318_left.bind (run row27686Orientation.signs 15 0x30a7a387a09487a3a983a37173a887939871974087a3a073a471a3717031))).map Grid.toRows)
private def box27686_15_gram319_run0 : Option (Grid 12) := box27686_15_gram319_run0Rows.map Grid.ofRows
private theorem box27686_15_gram319_run0_eq : (box27686_15_gram318_left.bind (run row27686Orientation.signs 15 0x30a7a387a09487a3a983a37173a887939871974087a3a073a471a3717031)) = box27686_15_gram319_run0 := by decide +kernel

private theorem box27686_15_gram319_run : box27686_15_gram318_left.bind (run row27686Orientation.signs 15 0x30a7a387a09487a3a983a37173a887939871974087a3a073a471a3717031) = box27686_15_gram319_run0 :=
  box27686_15_gram319_run0_eq

def box27686_15_gram319 : Tree 12 := .close 15 0x30a7a387a09487a3a983a37173a887939871974087a3a073a471a3717031
private theorem box27686_15_gram319_checked : box27686_15_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram319_run (by decide +kernel)

private def box27686_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram318_right.bind (run row27686Orientation.signs 19 0xb783b3988793987397a38793a983987140313270a940974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram320_run0 : Option (Grid 12) := box27686_15_gram320_run0Rows.map Grid.ofRows
private theorem box27686_15_gram320_run0_eq : (box27686_15_gram318_right.bind (run row27686Orientation.signs 19 0xb783b3988793987397a38793a983987140313270a940974087a3a0739143a471a37143717031)) = box27686_15_gram320_run0 := by decide +kernel

private theorem box27686_15_gram320_run : box27686_15_gram318_right.bind (run row27686Orientation.signs 19 0xb783b3988793987397a38793a983987140313270a940974087a3a0739143a471a37143717031) = box27686_15_gram320_run0 :=
  box27686_15_gram320_run0_eq

private def box27686_15_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram320_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram320_left : Option (Grid 12) := box27686_15_gram320_leftRows.map Grid.ofRows
private theorem box27686_15_gram320_left_eq : splitChild? row27686Orientation.signs box27686_15_gram320_run0 0 0 1 10 (125781897624851) false = box27686_15_gram320_left := by decide +kernel

private def box27686_15_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram320_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram320_right : Option (Grid 12) := box27686_15_gram320_rightRows.map Grid.ofRows
private theorem box27686_15_gram320_right_eq : splitChild? row27686Orientation.signs box27686_15_gram320_run0 0 0 1 10 (125781897624851) true = box27686_15_gram320_right := by decide +kernel

private def box27686_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram320_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a9838073a471a371))).map Grid.toRows)
private def box27686_15_gram321_run0 : Option (Grid 12) := box27686_15_gram321_run0Rows.map Grid.ofRows
private theorem box27686_15_gram321_run0_eq : (box27686_15_gram320_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a9838073a471a371)) = box27686_15_gram321_run0 := by decide +kernel

private theorem box27686_15_gram321_run : box27686_15_gram320_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a9838073a471a371) = box27686_15_gram321_run0 :=
  box27686_15_gram321_run0_eq

def box27686_15_gram321 : Tree 12 := .close 9 0x40a880a4a09480a38493a9838073a471a371
private theorem box27686_15_gram321_checked : box27686_15_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram320_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram321_run (by decide +kernel)

private def box27686_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram320_right.bind (run row27686Orientation.signs 30 0xb753b562b732b532b781b3a9b19852b6b265b2a3b193b573a940b3a9b398b7949783987352735371a041a94087a390a3a983a27375a1a471a371a041))).map Grid.toRows)
private def box27686_15_gram322_run0 : Option (Grid 12) := box27686_15_gram322_run0Rows.map Grid.ofRows
private theorem box27686_15_gram322_run0_eq : (box27686_15_gram320_right.bind (run row27686Orientation.signs 30 0xb753b562b732b532b781b3a9b19852b6b265b2a3b193b573a940b3a9b398b7949783987352735371a041a94087a390a3a983a27375a1a471a371a041)) = box27686_15_gram322_run0 := by decide +kernel

private theorem box27686_15_gram322_run : box27686_15_gram320_right.bind (run row27686Orientation.signs 30 0xb753b562b732b532b781b3a9b19852b6b265b2a3b193b573a940b3a9b398b7949783987352735371a041a94087a390a3a983a27375a1a471a371a041) = box27686_15_gram322_run0 :=
  box27686_15_gram322_run0_eq

def box27686_15_gram322 : Tree 12 := .close 30 0xb753b562b732b532b781b3a9b19852b6b265b2a3b193b573a940b3a9b398b7949783987352735371a041a94087a390a3a983a27375a1a471a371a041
private theorem box27686_15_gram322_checked : box27686_15_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram320_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram322_run (by decide +kernel)

def box27686_15_gram320 : Tree 12 := .split 19 0xb783b3988793987397a38793a983987140313270a940974087a3a0739143a471a37143717031 1 10 (125781897624851) box27686_15_gram321 box27686_15_gram322
private theorem box27686_15_gram320_checked : box27686_15_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram318_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram320_run box27686_15_gram320_left_eq box27686_15_gram320_right_eq box27686_15_gram321_checked box27686_15_gram322_checked

def box27686_15_gram318 : Tree 12 := .split 0 0x0 1 7 (-102650048262245) box27686_15_gram319 box27686_15_gram320
private theorem box27686_15_gram318_checked : box27686_15_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram312_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram318_run box27686_15_gram318_left_eq box27686_15_gram318_right_eq box27686_15_gram319_checked box27686_15_gram320_checked

def box27686_15_gram312 : Tree 12 := .split 0 0x0 3 7 (-20338269811481) box27686_15_gram313 box27686_15_gram318
private theorem box27686_15_gram312_checked : box27686_15_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram312_run box27686_15_gram312_left_eq box27686_15_gram312_right_eq box27686_15_gram313_checked box27686_15_gram318_checked

private def box27686_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram311_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_15_gram323_run0 : Option (Grid 12) := box27686_15_gram323_run0Rows.map Grid.ofRows
private theorem box27686_15_gram323_run0_eq : (box27686_15_gram311_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_15_gram323_run0 := by decide +kernel

private theorem box27686_15_gram323_run : box27686_15_gram311_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_15_gram323_run0 :=
  box27686_15_gram323_run0_eq

private def box27686_15_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram323_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram323_left : Option (Grid 12) := box27686_15_gram323_leftRows.map Grid.ofRows
private theorem box27686_15_gram323_left_eq : splitChild? row27686Orientation.signs box27686_15_gram323_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram323_left := by decide +kernel

private def box27686_15_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram323_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram323_right : Option (Grid 12) := box27686_15_gram323_rightRows.map Grid.ofRows
private theorem box27686_15_gram323_right_eq : splitChild? row27686Orientation.signs box27686_15_gram323_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram323_right := by decide +kernel

private def box27686_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram323_left.bind (run row27686Orientation.signs 19 0x984084939871847180a38793a041983184314031a940974087a375a3a0739143a37143717031))).map Grid.toRows)
private def box27686_15_gram324_run0 : Option (Grid 12) := box27686_15_gram324_run0Rows.map Grid.ofRows
private theorem box27686_15_gram324_run0_eq : (box27686_15_gram323_left.bind (run row27686Orientation.signs 19 0x984084939871847180a38793a041983184314031a940974087a375a3a0739143a37143717031)) = box27686_15_gram324_run0 := by decide +kernel

private theorem box27686_15_gram324_run : box27686_15_gram323_left.bind (run row27686Orientation.signs 19 0x984084939871847180a38793a041983184314031a940974087a375a3a0739143a37143717031) = box27686_15_gram324_run0 :=
  box27686_15_gram324_run0_eq

private def box27686_15_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram324_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram324_left : Option (Grid 12) := box27686_15_gram324_leftRows.map Grid.ofRows
private theorem box27686_15_gram324_left_eq : splitChild? row27686Orientation.signs box27686_15_gram324_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram324_left := by decide +kernel

private def box27686_15_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram324_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram324_right : Option (Grid 12) := box27686_15_gram324_rightRows.map Grid.ofRows
private theorem box27686_15_gram324_right_eq : splitChild? row27686Orientation.signs box27686_15_gram324_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram324_right := by decide +kernel

private def box27686_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram324_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a9739873527391738741973132709740914087a38493a3715371437173417031))).map Grid.toRows)
private def box27686_15_gram325_run0 : Option (Grid 12) := box27686_15_gram325_run0Rows.map Grid.ofRows
private theorem box27686_15_gram325_run0_eq : (box27686_15_gram324_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a9739873527391738741973132709740914087a38493a3715371437173417031)) = box27686_15_gram325_run0 := by decide +kernel

private theorem box27686_15_gram325_run : box27686_15_gram324_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a9739873527391738741973132709740914087a38493a3715371437173417031) = box27686_15_gram325_run0 :=
  box27686_15_gram325_run0_eq

def box27686_15_gram325 : Tree 12 := .close 29 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a9739873527391738741973132709740914087a38493a3715371437173417031
private theorem box27686_15_gram325_checked : box27686_15_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram324_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram325_run (by decide +kernel)

private def box27686_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram324_right.bind (run row27686Orientation.signs 32 0xb793b753b562b352b7a8b2a852b6b265b573b792ba32b7a8b265b5738273ba81b781b398b198b7948793b19398739273527391739731327097409140b39892a3a9739873a2739273904387419731703140313270974087a3a98375a1a3715371437173417031))).map Grid.toRows)
private def box27686_15_gram326_run0 : Option (Grid 12) := box27686_15_gram326_run0Rows.map Grid.ofRows
private theorem box27686_15_gram326_run0_eq : (box27686_15_gram324_right.bind (run row27686Orientation.signs 32 0xb793b753b562b352b7a8b2a852b6b265b573b792ba32b7a8b265b5738273ba81b781b398b198b7948793b19398739273527391739731327097409140b39892a3a9739873a2739273904387419731703140313270974087a3a98375a1a3715371437173417031)) = box27686_15_gram326_run0 := by decide +kernel

private def box27686_15_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram326_run0.bind (run row27686Orientation.signs 19 0xb793b753b562b352b7a8b2a852b6b265b573b792ba32b7a8b265b5738273ba81b781b398b198))).map Grid.toRows)
private def box27686_15_gram326_run32 : Option (Grid 12) := box27686_15_gram326_run32Rows.map Grid.ofRows
private theorem box27686_15_gram326_run32_eq : (box27686_15_gram326_run0.bind (run row27686Orientation.signs 19 0xb793b753b562b352b7a8b2a852b6b265b573b792ba32b7a8b265b5738273ba81b781b398b198)) = box27686_15_gram326_run32 := by decide +kernel

private theorem box27686_15_gram326_run : box27686_15_gram324_right.bind (run row27686Orientation.signs 51 0xb793b753b562b352b7a8b2a852b6b265b573b792ba32b7a8b265b5738273ba81b781b398b198b7948793b19398739273527391739731327097409140b39892a3a9739873a2739273904387419731703140313270974087a3a98375a1a3715371437173417031) = box27686_15_gram326_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb793b753b562b352b7a8b2a852b6b265b573b792ba32b7a8b265b5738273ba81b781b398b198b7948793b19398739273527391739731327097409140b39892a3a9739873a2739273904387419731703140313270974087a3a98375a1a3715371437173417031 box27686_15_gram326_run0_eq (box27686_15_gram326_run32_eq)

def box27686_15_gram326 : Tree 12 := .close 51 0xb793b753b562b352b7a8b2a852b6b265b573b792ba32b7a8b265b5738273ba81b781b398b198b7948793b19398739273527391739731327097409140b39892a3a9739873a2739273904387419731703140313270974087a3a98375a1a3715371437173417031
private theorem box27686_15_gram326_checked : box27686_15_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram324_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram326_run (by decide +kernel)

def box27686_15_gram324 : Tree 12 := .split 19 0x984084939871847180a38793a041983184314031a940974087a375a3a0739143a37143717031 1 7 (-102650048262245) box27686_15_gram325 box27686_15_gram326
private theorem box27686_15_gram324_checked : box27686_15_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram323_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram324_run box27686_15_gram324_left_eq box27686_15_gram324_right_eq box27686_15_gram325_checked box27686_15_gram326_checked

private theorem box27686_15_gram327_run : box27686_15_gram323_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram323_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram323_right

private def box27686_15_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram323_right 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram327_left : Option (Grid 12) := box27686_15_gram327_leftRows.map Grid.ofRows
private theorem box27686_15_gram327_left_eq : splitChild? row27686Orientation.signs box27686_15_gram323_right 0 0 1 7 (-102650048262245) false = box27686_15_gram327_left := by decide +kernel

private def box27686_15_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram323_right 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram327_right : Option (Grid 12) := box27686_15_gram327_rightRows.map Grid.ofRows
private theorem box27686_15_gram327_right_eq : splitChild? row27686Orientation.signs box27686_15_gram323_right 0 0 1 7 (-102650048262245) true = box27686_15_gram327_right := by decide +kernel

private def box27686_15_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram327_left.bind (run row27686Orientation.signs 17 0xb193b783b3988793987391739740987140313270974087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_15_gram328_run0 : Option (Grid 12) := box27686_15_gram328_run0Rows.map Grid.ofRows
private theorem box27686_15_gram328_run0_eq : (box27686_15_gram327_left.bind (run row27686Orientation.signs 17 0xb193b783b3988793987391739740987140313270974087a3a0739143a37143717031)) = box27686_15_gram328_run0 := by decide +kernel

private theorem box27686_15_gram328_run : box27686_15_gram327_left.bind (run row27686Orientation.signs 17 0xb193b783b3988793987391739740987140313270974087a3a0739143a37143717031) = box27686_15_gram328_run0 :=
  box27686_15_gram328_run0_eq

private def box27686_15_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram328_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram328_left : Option (Grid 12) := box27686_15_gram328_leftRows.map Grid.ofRows
private theorem box27686_15_gram328_left_eq : splitChild? row27686Orientation.signs box27686_15_gram328_run0 0 0 1 10 (148913746987458) false = box27686_15_gram328_left := by decide +kernel

private def box27686_15_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram328_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram328_right : Option (Grid 12) := box27686_15_gram328_rightRows.map Grid.ofRows
private theorem box27686_15_gram328_right_eq : splitChild? row27686Orientation.signs box27686_15_gram328_run0 0 0 1 10 (148913746987458) true = box27686_15_gram328_right := by decide +kernel

private def box27686_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram328_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b3a9b3989873a940b79497a387a390a3a983a341a041a940a273527375a1a471))).map Grid.toRows)
private def box27686_15_gram329_run0 : Option (Grid 12) := box27686_15_gram329_run0Rows.map Grid.ofRows
private theorem box27686_15_gram329_run0_eq : (box27686_15_gram328_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b3a9b3989873a940b79497a387a390a3a983a341a041a940a273527375a1a471)) = box27686_15_gram329_run0 := by decide +kernel

private theorem box27686_15_gram329_run : box27686_15_gram328_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b3a9b3989873a940b79497a387a390a3a983a341a041a940a273527375a1a471) = box27686_15_gram329_run0 :=
  box27686_15_gram329_run0_eq

def box27686_15_gram329 : Tree 12 := .close 19 0x52b6b2a3b573b3a9b3989873a940b79497a387a390a3a983a341a041a940a273527375a1a471
private theorem box27686_15_gram329_checked : box27686_15_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram328_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram329_run (by decide +kernel)

private def box27686_15_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram328_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b573ba32b781a940b7a8b198b375b265b193b7839083b57382735273ba3280915371b398b26587a375a380a39873b573a273527381735371a341a041b7a887a375a1ba81a471a371))).map Grid.toRows)
private def box27686_15_gram330_run0 : Option (Grid 12) := box27686_15_gram330_run0Rows.map Grid.ofRows
private theorem box27686_15_gram330_run0_eq : (box27686_15_gram328_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b573ba32b781a940b7a8b198b375b265b193b7839083b57382735273ba3280915371b398b26587a375a380a39873b573a273527381735371a341a041b7a887a375a1ba81a471a371)) = box27686_15_gram330_run0 := by decide +kernel

private def box27686_15_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram330_run0.bind (run row27686Orientation.signs 12 0xb253b562b3a9a9b8b2a852b6b375b265b573ba32b781a940))).map Grid.toRows)
private def box27686_15_gram330_run32 : Option (Grid 12) := box27686_15_gram330_run32Rows.map Grid.ofRows
private theorem box27686_15_gram330_run32_eq : (box27686_15_gram330_run0.bind (run row27686Orientation.signs 12 0xb253b562b3a9a9b8b2a852b6b375b265b573ba32b781a940)) = box27686_15_gram330_run32 := by decide +kernel

private theorem box27686_15_gram330_run : box27686_15_gram328_right.bind (run row27686Orientation.signs 44 0xb253b562b3a9a9b8b2a852b6b375b265b573ba32b781a940b7a8b198b375b265b193b7839083b57382735273ba3280915371b398b26587a375a380a39873b573a273527381735371a341a041b7a887a375a1ba81a471a371) = box27686_15_gram330_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb253b562b3a9a9b8b2a852b6b375b265b573ba32b781a940b7a8b198b375b265b193b7839083b57382735273ba3280915371b398b26587a375a380a39873b573a273527381735371a341a041b7a887a375a1ba81a471a371 box27686_15_gram330_run0_eq (box27686_15_gram330_run32_eq)

def box27686_15_gram330 : Tree 12 := .close 44 0xb253b562b3a9a9b8b2a852b6b375b265b573ba32b781a940b7a8b198b375b265b193b7839083b57382735273ba3280915371b398b26587a375a380a39873b573a273527381735371a341a041b7a887a375a1ba81a471a371
private theorem box27686_15_gram330_checked : box27686_15_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram328_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram330_run (by decide +kernel)

def box27686_15_gram328 : Tree 12 := .split 17 0xb193b783b3988793987391739740987140313270974087a3a0739143a37143717031 1 10 (148913746987458) box27686_15_gram329 box27686_15_gram330
private theorem box27686_15_gram328_checked : box27686_15_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram327_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram328_run box27686_15_gram328_left_eq box27686_15_gram328_right_eq box27686_15_gram329_checked box27686_15_gram330_checked

private def box27686_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram327_right.bind (run row27686Orientation.signs 27 0x632087938493987391736052504197319740914087939273527398715471503140313270974087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_15_gram331_run0 : Option (Grid 12) := box27686_15_gram331_run0Rows.map Grid.ofRows
private theorem box27686_15_gram331_run0_eq : (box27686_15_gram327_right.bind (run row27686Orientation.signs 27 0x632087938493987391736052504197319740914087939273527398715471503140313270974087a3914375a1a471a371537143717031)) = box27686_15_gram331_run0 := by decide +kernel

private theorem box27686_15_gram331_run : box27686_15_gram327_right.bind (run row27686Orientation.signs 27 0x632087938493987391736052504197319740914087939273527398715471503140313270974087a3914375a1a471a371537143717031) = box27686_15_gram331_run0 :=
  box27686_15_gram331_run0_eq

private def box27686_15_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram331_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram331_left : Option (Grid 12) := box27686_15_gram331_leftRows.map Grid.ofRows
private theorem box27686_15_gram331_left_eq : splitChild? row27686Orientation.signs box27686_15_gram331_run0 0 0 1 10 (148913746987458) false = box27686_15_gram331_left := by decide +kernel

private def box27686_15_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram331_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram331_right : Option (Grid 12) := box27686_15_gram331_rightRows.map Grid.ofRows
private theorem box27686_15_gram331_right_eq : splitChild? row27686Orientation.signs box27686_15_gram331_run0 0 0 1 10 (148913746987458) true = box27686_15_gram331_right := by decide +kernel

private def box27686_15_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram331_left.bind (run row27686Orientation.signs 11 0xb3986052a051a0415041a940527375a154a1a471a051))).map Grid.toRows)
private def box27686_15_gram332_run0 : Option (Grid 12) := box27686_15_gram332_run0Rows.map Grid.ofRows
private theorem box27686_15_gram332_run0_eq : (box27686_15_gram331_left.bind (run row27686Orientation.signs 11 0xb3986052a051a0415041a940527375a154a1a471a051)) = box27686_15_gram332_run0 := by decide +kernel

private theorem box27686_15_gram332_run : box27686_15_gram331_left.bind (run row27686Orientation.signs 11 0xb3986052a051a0415041a940527375a154a1a471a051) = box27686_15_gram332_run0 :=
  box27686_15_gram332_run0_eq

private def box27686_15_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram332_run0 0 0 3 7 (-14362437174495) false).map Grid.toRows)
private def box27686_15_gram332_left : Option (Grid 12) := box27686_15_gram332_leftRows.map Grid.ofRows
private theorem box27686_15_gram332_left_eq : splitChild? row27686Orientation.signs box27686_15_gram332_run0 0 0 3 7 (-14362437174495) false = box27686_15_gram332_left := by decide +kernel

private def box27686_15_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram332_run0 0 0 3 7 (-14362437174495) true).map Grid.toRows)
private def box27686_15_gram332_right : Option (Grid 12) := box27686_15_gram332_rightRows.map Grid.ofRows
private theorem box27686_15_gram332_right_eq : splitChild? row27686Orientation.signs box27686_15_gram332_run0 0 0 3 7 (-14362437174495) true = box27686_15_gram332_right := by decide +kernel

private def box27686_15_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram332_left.bind (run row27686Orientation.signs 32 0x845185b995b685b684939873b5739573b7929731862192a0a940974091409610b39861a5b265b79492a39873b573a27382735273917381732173a653635260525371a041973150314031327097409140b398b79487a375a390a3a983b78398735273a37153714371973170313270))).map Grid.toRows)
private def box27686_15_gram333_run0 : Option (Grid 12) := box27686_15_gram333_run0Rows.map Grid.ofRows
private theorem box27686_15_gram333_run0_eq : (box27686_15_gram332_left.bind (run row27686Orientation.signs 32 0x845185b995b685b684939873b5739573b7929731862192a0a940974091409610b39861a5b265b79492a39873b573a27382735273917381732173a653635260525371a041973150314031327097409140b398b79487a375a390a3a983b78398735273a37153714371973170313270)) = box27686_15_gram333_run0 := by decide +kernel

private def box27686_15_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram333_run0.bind (run row27686Orientation.signs 23 0x845185b995b685b684939873b5739573b7929731862192a0a940974091409610b39861a5b265b79492a39873b573))).map Grid.toRows)
private def box27686_15_gram333_run32 : Option (Grid 12) := box27686_15_gram333_run32Rows.map Grid.ofRows
private theorem box27686_15_gram333_run32_eq : (box27686_15_gram333_run0.bind (run row27686Orientation.signs 23 0x845185b995b685b684939873b5739573b7929731862192a0a940974091409610b39861a5b265b79492a39873b573)) = box27686_15_gram333_run32 := by decide +kernel

private theorem box27686_15_gram333_run : box27686_15_gram332_left.bind (run row27686Orientation.signs 55 0x845185b995b685b684939873b5739573b7929731862192a0a940974091409610b39861a5b265b79492a39873b573a27382735273917381732173a653635260525371a041973150314031327097409140b398b79487a375a390a3a983b78398735273a37153714371973170313270) = box27686_15_gram333_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x845185b995b685b684939873b5739573b7929731862192a0a940974091409610b39861a5b265b79492a39873b573a27382735273917381732173a653635260525371a041973150314031327097409140b398b79487a375a390a3a983b78398735273a37153714371973170313270 box27686_15_gram333_run0_eq (box27686_15_gram333_run32_eq)

def box27686_15_gram333 : Tree 12 := .close 55 0x845185b995b685b684939873b5739573b7929731862192a0a940974091409610b39861a5b265b79492a39873b573a27382735273917381732173a653635260525371a041973150314031327097409140b398b79487a375a390a3a983b78398735273a37153714371973170313270
private theorem box27686_15_gram333_checked : box27686_15_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram332_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram333_run (by decide +kernel)

private def box27686_15_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram332_right.bind (run row27686Orientation.signs 32 0x845185b9b5a895b685b696a5b5738573b792ba329671a6218621b39895b661a5b26592a39873b5739573a27382735273917381732173769254715371a62192a03270a940974091409610b39861a5b79497a387a375a392a390a38793a983b7839873a27391732173a6536352a371537170313270))).map Grid.toRows)
private def box27686_15_gram334_run0 : Option (Grid 12) := box27686_15_gram334_run0Rows.map Grid.ofRows
private theorem box27686_15_gram334_run0_eq : (box27686_15_gram332_right.bind (run row27686Orientation.signs 32 0x845185b9b5a895b685b696a5b5738573b792ba329671a6218621b39895b661a5b26592a39873b5739573a27382735273917381732173769254715371a62192a03270a940974091409610b39861a5b79497a387a375a392a390a38793a983b7839873a27391732173a6536352a371537170313270)) = box27686_15_gram334_run0 := by decide +kernel

private def box27686_15_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram334_run0.bind (run row27686Orientation.signs 26 0x845185b9b5a895b685b696a5b5738573b792ba329671a6218621b39895b661a5b26592a39873b5739573a2738273527391738173))).map Grid.toRows)
private def box27686_15_gram334_run32 : Option (Grid 12) := box27686_15_gram334_run32Rows.map Grid.ofRows
private theorem box27686_15_gram334_run32_eq : (box27686_15_gram334_run0.bind (run row27686Orientation.signs 26 0x845185b9b5a895b685b696a5b5738573b792ba329671a6218621b39895b661a5b26592a39873b5739573a2738273527391738173)) = box27686_15_gram334_run32 := by decide +kernel

private theorem box27686_15_gram334_run : box27686_15_gram332_right.bind (run row27686Orientation.signs 58 0x845185b9b5a895b685b696a5b5738573b792ba329671a6218621b39895b661a5b26592a39873b5739573a27382735273917381732173769254715371a62192a03270a940974091409610b39861a5b79497a387a375a392a390a38793a983b7839873a27391732173a6536352a371537170313270) = box27686_15_gram334_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x845185b9b5a895b685b696a5b5738573b792ba329671a6218621b39895b661a5b26592a39873b5739573a27382735273917381732173769254715371a62192a03270a940974091409610b39861a5b79497a387a375a392a390a38793a983b7839873a27391732173a6536352a371537170313270 box27686_15_gram334_run0_eq (box27686_15_gram334_run32_eq)

def box27686_15_gram334 : Tree 12 := .close 58 0x845185b9b5a895b685b696a5b5738573b792ba329671a6218621b39895b661a5b26592a39873b5739573a27382735273917381732173769254715371a62192a03270a940974091409610b39861a5b79497a387a375a392a390a38793a983b7839873a27391732173a6536352a371537170313270
private theorem box27686_15_gram334_checked : box27686_15_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram332_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram334_run (by decide +kernel)

def box27686_15_gram332 : Tree 12 := .split 11 0xb3986052a051a0415041a940527375a154a1a471a051 3 7 (-14362437174495) box27686_15_gram333 box27686_15_gram334
private theorem box27686_15_gram332_checked : box27686_15_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram331_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram332_run box27686_15_gram332_left_eq box27686_15_gram332_right_eq box27686_15_gram333_checked box27686_15_gram334_checked

private def box27686_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram331_right.bind (run row27686Orientation.signs 32 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a6536352605276325371804132a097409610b39861a5a67575a390a380a39873a27352738173a653635260525371a051a041504132a0a94087a3a983a273527375a154a1a471a371a051a041))).map Grid.toRows)
private def box27686_15_gram335_run0 : Option (Grid 12) := box27686_15_gram335_run0Rows.map Grid.ofRows
private theorem box27686_15_gram335_run0_eq : (box27686_15_gram331_right.bind (run row27686Orientation.signs 32 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a6536352605276325371804132a097409610b39861a5a67575a390a380a39873a27352738173a653635260525371a051a041504132a0a94087a3a983a273527375a154a1a471a371a051a041)) = box27686_15_gram335_run0 := by decide +kernel

private def box27686_15_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram335_run0.bind (run row27686Orientation.signs 32 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a65363526052763253718041))).map Grid.toRows)
private def box27686_15_gram335_run32 : Option (Grid 12) := box27686_15_gram335_run32Rows.map Grid.ofRows
private theorem box27686_15_gram335_run32_eq : (box27686_15_gram335_run0.bind (run row27686Orientation.signs 32 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a65363526052763253718041)) = box27686_15_gram335_run32 := by decide +kernel

private def box27686_15_gram335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram335_run32.bind (run row27686Orientation.signs 30 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3))).map Grid.toRows)
private def box27686_15_gram335_run64 : Option (Grid 12) := box27686_15_gram335_run64Rows.map Grid.ofRows
private theorem box27686_15_gram335_run64_eq : (box27686_15_gram335_run32.bind (run row27686Orientation.signs 30 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3)) = box27686_15_gram335_run64 := by decide +kernel

private theorem box27686_15_gram335_run : box27686_15_gram331_right.bind (run row27686Orientation.signs 94 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a6536352605276325371804132a097409610b39861a5a67575a390a380a39873a27352738173a653635260525371a051a041504132a0a94087a3a983a273527375a154a1a471a371a051a041) = box27686_15_gram335_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a6536352605276325371804132a097409610b39861a5a67575a390a380a39873a27352738173a653635260525371a051a041504132a0a94087a3a983a273527375a154a1a471a371a051a041 box27686_15_gram335_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a65363526052763253718041 box27686_15_gram335_run32_eq (box27686_15_gram335_run64_eq))

def box27686_15_gram335 : Tree 12 := .close 94 0xa960a940a62060a996b8a69590a3a953862186b996b895b661a5b57382732173a653b79263526052862132a0961086b996b861a5a675b265b79492a3b573a273827352732173a65363526052a0515031862192a032a0a9409740961086b961a5b794b78390839573a273827352732173a6536352605276325371804132a097409610b39861a5a67575a390a380a39873a27352738173a653635260525371a051a041504132a0a94087a3a983a273527375a154a1a471a371a051a041
private theorem box27686_15_gram335_checked : box27686_15_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram331_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram335_run (by decide +kernel)

def box27686_15_gram331 : Tree 12 := .split 27 0x632087938493987391736052504197319740914087939273527398715471503140313270974087a3914375a1a471a371537143717031 1 10 (148913746987458) box27686_15_gram332 box27686_15_gram335
private theorem box27686_15_gram331_checked : box27686_15_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram327_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram331_run box27686_15_gram331_left_eq box27686_15_gram331_right_eq box27686_15_gram332_checked box27686_15_gram335_checked

def box27686_15_gram327 : Tree 12 := .split 0 0x0 1 7 (-102650048262245) box27686_15_gram328 box27686_15_gram331
private theorem box27686_15_gram327_checked : box27686_15_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram323_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram327_run box27686_15_gram327_left_eq box27686_15_gram327_right_eq box27686_15_gram328_checked box27686_15_gram331_checked

def box27686_15_gram323 : Tree 12 := .split 1 0x75a1 3 7 (-20338269811481) box27686_15_gram324 box27686_15_gram327
private theorem box27686_15_gram323_checked : box27686_15_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram323_run box27686_15_gram323_left_eq box27686_15_gram323_right_eq box27686_15_gram324_checked box27686_15_gram327_checked

def box27686_15_gram311 : Tree 12 := .split 8 0x97419140a941954140319143a4714371 1 10 (137347822306155) box27686_15_gram312 box27686_15_gram323
theorem box27686_15_gram311_checked : box27686_15_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram310_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram311_run box27686_15_gram311_left_eq box27686_15_gram311_right_eq box27686_15_gram312_checked box27686_15_gram323_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
