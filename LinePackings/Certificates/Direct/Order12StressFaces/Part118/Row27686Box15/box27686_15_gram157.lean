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
private theorem box27686_15_gram157_run : box27686_15_gram129_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram129_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram129_right

private def box27686_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram129_right 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram157_left : Option (Grid 12) := box27686_15_gram157_leftRows.map Grid.ofRows
private theorem box27686_15_gram157_left_eq : splitChild? row27686Orientation.signs box27686_15_gram129_right 0 0 1 7 (-137347822306155) false = box27686_15_gram157_left := by decide +kernel

private def box27686_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram129_right 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram157_right : Option (Grid 12) := box27686_15_gram157_rightRows.map Grid.ofRows
private theorem box27686_15_gram157_right_eq : splitChild? row27686Orientation.signs box27686_15_gram129_right 0 0 1 7 (-137347822306155) true = box27686_15_gram157_right := by decide +kernel

private def box27686_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram157_left.bind (run row27686Orientation.signs 5 0x4370a974507397417031))).map Grid.toRows)
private def box27686_15_gram158_run0 : Option (Grid 12) := box27686_15_gram158_run0Rows.map Grid.ofRows
private theorem box27686_15_gram158_run0_eq : (box27686_15_gram157_left.bind (run row27686Orientation.signs 5 0x4370a974507397417031)) = box27686_15_gram158_run0 := by decide +kernel

private theorem box27686_15_gram158_run : box27686_15_gram157_left.bind (run row27686Orientation.signs 5 0x4370a974507397417031) = box27686_15_gram158_run0 :=
  box27686_15_gram158_run0_eq

private def box27686_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram158_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram158_left : Option (Grid 12) := box27686_15_gram158_leftRows.map Grid.ofRows
private theorem box27686_15_gram158_left_eq : splitChild? row27686Orientation.signs box27686_15_gram158_run0 0 0 1 10 (137347822306155) false = box27686_15_gram158_left := by decide +kernel

private def box27686_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram158_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram158_right : Option (Grid 12) := box27686_15_gram158_rightRows.map Grid.ofRows
private theorem box27686_15_gram158_right_eq : splitChild? row27686Orientation.signs box27686_15_gram158_run0 0 0 1 10 (137347822306155) true = box27686_15_gram158_right := by decide +kernel

private def box27686_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram158_left.bind (run row27686Orientation.signs 3 0xa471a051a341))).map Grid.toRows)
private def box27686_15_gram159_run0 : Option (Grid 12) := box27686_15_gram159_run0Rows.map Grid.ofRows
private theorem box27686_15_gram159_run0_eq : (box27686_15_gram158_left.bind (run row27686Orientation.signs 3 0xa471a051a341)) = box27686_15_gram159_run0 := by decide +kernel

private theorem box27686_15_gram159_run : box27686_15_gram158_left.bind (run row27686Orientation.signs 3 0xa471a051a341) = box27686_15_gram159_run0 :=
  box27686_15_gram159_run0_eq

private def box27686_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram159_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram159_left : Option (Grid 12) := box27686_15_gram159_leftRows.map Grid.ofRows
private theorem box27686_15_gram159_left_eq : splitChild? row27686Orientation.signs box27686_15_gram159_run0 0 0 3 7 (3565060736462) false = box27686_15_gram159_left := by decide +kernel

private def box27686_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram159_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram159_right : Option (Grid 12) := box27686_15_gram159_rightRows.map Grid.ofRows
private theorem box27686_15_gram159_right_eq : splitChild? row27686Orientation.signs box27686_15_gram159_run0 0 0 3 7 (3565060736462) true = box27686_15_gram159_right := by decide +kernel

private def box27686_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram159_left.bind (run row27686Orientation.signs 19 0x87938073987087939870907380738091a940974087a391739073a341a0414031974043717031))).map Grid.toRows)
private def box27686_15_gram160_run0 : Option (Grid 12) := box27686_15_gram160_run0Rows.map Grid.ofRows
private theorem box27686_15_gram160_run0_eq : (box27686_15_gram159_left.bind (run row27686Orientation.signs 19 0x87938073987087939870907380738091a940974087a391739073a341a0414031974043717031)) = box27686_15_gram160_run0 := by decide +kernel

private theorem box27686_15_gram160_run : box27686_15_gram159_left.bind (run row27686Orientation.signs 19 0x87938073987087939870907380738091a940974087a391739073a341a0414031974043717031) = box27686_15_gram160_run0 :=
  box27686_15_gram160_run0_eq

private def box27686_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram160_run0 0 0 1 7 (-148913746987459) false).map Grid.toRows)
private def box27686_15_gram160_left : Option (Grid 12) := box27686_15_gram160_leftRows.map Grid.ofRows
private theorem box27686_15_gram160_left_eq : splitChild? row27686Orientation.signs box27686_15_gram160_run0 0 0 1 7 (-148913746987459) false = box27686_15_gram160_left := by decide +kernel

private def box27686_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram160_run0 0 0 1 7 (-148913746987459) true).map Grid.toRows)
private def box27686_15_gram160_right : Option (Grid 12) := box27686_15_gram160_rightRows.map Grid.ofRows
private theorem box27686_15_gram160_right_eq : splitChild? row27686Orientation.signs box27686_15_gram160_run0 0 0 1 7 (-148913746987459) true = box27686_15_gram160_right := by decide +kernel

private def box27686_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram160_left.bind (run row27686Orientation.signs 17 0x40a940a884a790a7a09790a4a09487a38493a983a0738073a471a371437170319870))).map Grid.toRows)
private def box27686_15_gram161_run0 : Option (Grid 12) := box27686_15_gram161_run0Rows.map Grid.ofRows
private theorem box27686_15_gram161_run0_eq : (box27686_15_gram160_left.bind (run row27686Orientation.signs 17 0x40a940a884a790a7a09790a4a09487a38493a983a0738073a471a371437170319870)) = box27686_15_gram161_run0 := by decide +kernel

private theorem box27686_15_gram161_run : box27686_15_gram160_left.bind (run row27686Orientation.signs 17 0x40a940a884a790a7a09790a4a09487a38493a983a0738073a471a371437170319870) = box27686_15_gram161_run0 :=
  box27686_15_gram161_run0_eq

def box27686_15_gram161 : Tree 12 := .close 17 0x40a940a884a790a7a09790a4a09487a38493a983a0738073a471a371437170319870
private theorem box27686_15_gram161_checked : box27686_15_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram161_run (by decide +kernel)

private def box27686_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram160_right.bind (run row27686Orientation.signs 9 0xa09790a4a094a983a073a471a37170319870))).map Grid.toRows)
private def box27686_15_gram162_run0 : Option (Grid 12) := box27686_15_gram162_run0Rows.map Grid.ofRows
private theorem box27686_15_gram162_run0_eq : (box27686_15_gram160_right.bind (run row27686Orientation.signs 9 0xa09790a4a094a983a073a471a37170319870)) = box27686_15_gram162_run0 := by decide +kernel

private theorem box27686_15_gram162_run : box27686_15_gram160_right.bind (run row27686Orientation.signs 9 0xa09790a4a094a983a073a471a37170319870) = box27686_15_gram162_run0 :=
  box27686_15_gram162_run0_eq

def box27686_15_gram162 : Tree 12 := .close 9 0xa09790a4a094a983a073a471a37170319870
private theorem box27686_15_gram162_checked : box27686_15_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram162_run (by decide +kernel)

def box27686_15_gram160 : Tree 12 := .split 19 0x87938073987087939870907380738091a940974087a391739073a341a0414031974043717031 1 7 (-148913746987459) box27686_15_gram161 box27686_15_gram162
private theorem box27686_15_gram160_checked : box27686_15_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram159_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram160_run box27686_15_gram160_left_eq box27686_15_gram160_right_eq box27686_15_gram161_checked box27686_15_gram162_checked

private def box27686_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram159_right.bind (run row27686Orientation.signs 18 0x73a88793987080a7879380739870974087a390738073a3414031a370974087a343717031))).map Grid.toRows)
private def box27686_15_gram163_run0 : Option (Grid 12) := box27686_15_gram163_run0Rows.map Grid.ofRows
private theorem box27686_15_gram163_run0_eq : (box27686_15_gram159_right.bind (run row27686Orientation.signs 18 0x73a88793987080a7879380739870974087a390738073a3414031a370974087a343717031)) = box27686_15_gram163_run0 := by decide +kernel

private theorem box27686_15_gram163_run : box27686_15_gram159_right.bind (run row27686Orientation.signs 18 0x73a88793987080a7879380739870974087a390738073a3414031a370974087a343717031) = box27686_15_gram163_run0 :=
  box27686_15_gram163_run0_eq

def box27686_15_gram163 : Tree 12 := .close 18 0x73a88793987080a7879380739870974087a390738073a3414031a370974087a343717031
private theorem box27686_15_gram163_checked : box27686_15_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram159_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram163_run (by decide +kernel)

def box27686_15_gram159 : Tree 12 := .split 3 0xa471a051a341 3 7 (3565060736462) box27686_15_gram160 box27686_15_gram163
private theorem box27686_15_gram159_checked : box27686_15_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram158_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram159_run box27686_15_gram159_left_eq box27686_15_gram159_right_eq box27686_15_gram160_checked box27686_15_gram163_checked

private def box27686_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram158_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_15_gram164_run0 : Option (Grid 12) := box27686_15_gram164_run0Rows.map Grid.ofRows
private theorem box27686_15_gram164_run0_eq : (box27686_15_gram158_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_15_gram164_run0 := by decide +kernel

private theorem box27686_15_gram164_run : box27686_15_gram158_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_15_gram164_run0 :=
  box27686_15_gram164_run0_eq

private def box27686_15_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram164_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram164_left : Option (Grid 12) := box27686_15_gram164_leftRows.map Grid.ofRows
private theorem box27686_15_gram164_left_eq : splitChild? row27686Orientation.signs box27686_15_gram164_run0 0 0 3 7 (3565060736462) false = box27686_15_gram164_left := by decide +kernel

private def box27686_15_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram164_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram164_right : Option (Grid 12) := box27686_15_gram164_rightRows.map Grid.ofRows
private theorem box27686_15_gram164_right_eq : splitChild? row27686Orientation.signs box27686_15_gram164_run0 0 0 3 7 (3565060736462) true = box27686_15_gram164_right := by decide +kernel

private def box27686_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram164_left.bind (run row27686Orientation.signs 6 0x879398708073974087a37031))).map Grid.toRows)
private def box27686_15_gram165_run0 : Option (Grid 12) := box27686_15_gram165_run0Rows.map Grid.ofRows
private theorem box27686_15_gram165_run0_eq : (box27686_15_gram164_left.bind (run row27686Orientation.signs 6 0x879398708073974087a37031)) = box27686_15_gram165_run0 := by decide +kernel

private theorem box27686_15_gram165_run : box27686_15_gram164_left.bind (run row27686Orientation.signs 6 0x879398708073974087a37031) = box27686_15_gram165_run0 :=
  box27686_15_gram165_run0_eq

private def box27686_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram165_run0 0 0 1 7 (-148913746987459) false).map Grid.toRows)
private def box27686_15_gram165_left : Option (Grid 12) := box27686_15_gram165_leftRows.map Grid.ofRows
private theorem box27686_15_gram165_left_eq : splitChild? row27686Orientation.signs box27686_15_gram165_run0 0 0 1 7 (-148913746987459) false = box27686_15_gram165_left := by decide +kernel

private def box27686_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram165_run0 0 0 1 7 (-148913746987459) true).map Grid.toRows)
private def box27686_15_gram165_right : Option (Grid 12) := box27686_15_gram165_rightRows.map Grid.ofRows
private theorem box27686_15_gram165_right_eq : splitChild? row27686Orientation.signs box27686_15_gram165_run0 0 0 1 7 (-148913746987459) true = box27686_15_gram165_right := by decide +kernel

private def box27686_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram165_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_15_gram166_run0 : Option (Grid 12) := box27686_15_gram166_run0Rows.map Grid.ofRows
private theorem box27686_15_gram166_run0_eq : (box27686_15_gram165_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_15_gram166_run0 := by decide +kernel

private theorem box27686_15_gram166_run : box27686_15_gram165_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_15_gram166_run0 :=
  box27686_15_gram166_run0_eq

def box27686_15_gram166 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_15_gram166_checked : box27686_15_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram166_run (by decide +kernel)

private def box27686_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram165_right.bind (run row27686Orientation.signs 26 0x40a9a9b8a073ba81a940b198a3878793b193987391738173a07390739740b3988793987390734031987087a3a471a37143717031))).map Grid.toRows)
private def box27686_15_gram167_run0 : Option (Grid 12) := box27686_15_gram167_run0Rows.map Grid.ofRows
private theorem box27686_15_gram167_run0_eq : (box27686_15_gram165_right.bind (run row27686Orientation.signs 26 0x40a9a9b8a073ba81a940b198a3878793b193987391738173a07390739740b3988793987390734031987087a3a471a37143717031)) = box27686_15_gram167_run0 := by decide +kernel

private theorem box27686_15_gram167_run : box27686_15_gram165_right.bind (run row27686Orientation.signs 26 0x40a9a9b8a073ba81a940b198a3878793b193987391738173a07390739740b3988793987390734031987087a3a471a37143717031) = box27686_15_gram167_run0 :=
  box27686_15_gram167_run0_eq

def box27686_15_gram167 : Tree 12 := .close 26 0x40a9a9b8a073ba81a940b198a3878793b193987391738173a07390739740b3988793987390734031987087a3a471a37143717031
private theorem box27686_15_gram167_checked : box27686_15_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram165_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram167_run (by decide +kernel)

def box27686_15_gram165 : Tree 12 := .split 6 0x879398708073974087a37031 1 7 (-148913746987459) box27686_15_gram166 box27686_15_gram167
private theorem box27686_15_gram165_checked : box27686_15_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram165_run box27686_15_gram165_left_eq box27686_15_gram165_right_eq box27686_15_gram166_checked box27686_15_gram167_checked

private def box27686_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram164_right.bind (run row27686Orientation.signs 16 0x73a8a37587939870974087a390738073a3514031974087a35371437175317031))).map Grid.toRows)
private def box27686_15_gram168_run0 : Option (Grid 12) := box27686_15_gram168_run0Rows.map Grid.ofRows
private theorem box27686_15_gram168_run0_eq : (box27686_15_gram164_right.bind (run row27686Orientation.signs 16 0x73a8a37587939870974087a390738073a3514031974087a35371437175317031)) = box27686_15_gram168_run0 := by decide +kernel

private theorem box27686_15_gram168_run : box27686_15_gram164_right.bind (run row27686Orientation.signs 16 0x73a8a37587939870974087a390738073a3514031974087a35371437175317031) = box27686_15_gram168_run0 :=
  box27686_15_gram168_run0_eq

def box27686_15_gram168 : Tree 12 := .close 16 0x73a8a37587939870974087a390738073a3514031974087a35371437175317031
private theorem box27686_15_gram168_checked : box27686_15_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram168_run (by decide +kernel)

def box27686_15_gram164 : Tree 12 := .split 2 0x75a1a351 3 7 (3565060736462) box27686_15_gram165 box27686_15_gram168
private theorem box27686_15_gram164_checked : box27686_15_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram158_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram164_run box27686_15_gram164_left_eq box27686_15_gram164_right_eq box27686_15_gram165_checked box27686_15_gram168_checked

def box27686_15_gram158 : Tree 12 := .split 5 0x4370a974507397417031 1 10 (137347822306155) box27686_15_gram159 box27686_15_gram164
private theorem box27686_15_gram158_checked : box27686_15_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram158_run box27686_15_gram158_left_eq box27686_15_gram158_right_eq box27686_15_gram159_checked box27686_15_gram164_checked

private def box27686_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram157_right.bind (run row27686Orientation.signs 5 0x97419541403143717031))).map Grid.toRows)
private def box27686_15_gram169_run0 : Option (Grid 12) := box27686_15_gram169_run0Rows.map Grid.ofRows
private theorem box27686_15_gram169_run0_eq : (box27686_15_gram157_right.bind (run row27686Orientation.signs 5 0x97419541403143717031)) = box27686_15_gram169_run0 := by decide +kernel

private theorem box27686_15_gram169_run : box27686_15_gram157_right.bind (run row27686Orientation.signs 5 0x97419541403143717031) = box27686_15_gram169_run0 :=
  box27686_15_gram169_run0_eq

private def box27686_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram169_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram169_left : Option (Grid 12) := box27686_15_gram169_leftRows.map Grid.ofRows
private theorem box27686_15_gram169_left_eq : splitChild? row27686Orientation.signs box27686_15_gram169_run0 0 0 1 10 (137347822306155) false = box27686_15_gram169_left := by decide +kernel

private def box27686_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram169_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram169_right : Option (Grid 12) := box27686_15_gram169_rightRows.map Grid.ofRows
private theorem box27686_15_gram169_right_eq : splitChild? row27686Orientation.signs box27686_15_gram169_run0 0 0 1 10 (137347822306155) true = box27686_15_gram169_right := by decide +kernel

private theorem box27686_15_gram170_run : box27686_15_gram169_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram169_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram169_left

private def box27686_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram169_left 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram170_left : Option (Grid 12) := box27686_15_gram170_leftRows.map Grid.ofRows
private theorem box27686_15_gram170_left_eq : splitChild? row27686Orientation.signs box27686_15_gram169_left 0 0 3 7 (3565060736462) false = box27686_15_gram170_left := by decide +kernel

private def box27686_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram169_left 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram170_right : Option (Grid 12) := box27686_15_gram170_rightRows.map Grid.ofRows
private theorem box27686_15_gram170_right_eq : splitChild? row27686Orientation.signs box27686_15_gram169_left 0 0 3 7 (3565060736462) true = box27686_15_gram170_right := by decide +kernel

private def box27686_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram170_left.bind (run row27686Orientation.signs 6 0x974087a39143a37143717031))).map Grid.toRows)
private def box27686_15_gram171_run0 : Option (Grid 12) := box27686_15_gram171_run0Rows.map Grid.ofRows
private theorem box27686_15_gram171_run0_eq : (box27686_15_gram170_left.bind (run row27686Orientation.signs 6 0x974087a39143a37143717031)) = box27686_15_gram171_run0 := by decide +kernel

private theorem box27686_15_gram171_run : box27686_15_gram170_left.bind (run row27686Orientation.signs 6 0x974087a39143a37143717031) = box27686_15_gram171_run0 :=
  box27686_15_gram171_run0_eq

private def box27686_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram171_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram171_left : Option (Grid 12) := box27686_15_gram171_leftRows.map Grid.ofRows
private theorem box27686_15_gram171_left_eq : splitChild? row27686Orientation.signs box27686_15_gram171_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram171_left := by decide +kernel

private def box27686_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram171_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram171_right : Option (Grid 12) := box27686_15_gram171_rightRows.map Grid.ofRows
private theorem box27686_15_gram171_right_eq : splitChild? row27686Orientation.signs box27686_15_gram171_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram171_right := by decide +kernel

private def box27686_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram171_left.bind (run row27686Orientation.signs 14 0xa094a0848493a983987380739871974087a3a073a471a37143717031))).map Grid.toRows)
private def box27686_15_gram172_run0 : Option (Grid 12) := box27686_15_gram172_run0Rows.map Grid.ofRows
private theorem box27686_15_gram172_run0_eq : (box27686_15_gram171_left.bind (run row27686Orientation.signs 14 0xa094a0848493a983987380739871974087a3a073a471a37143717031)) = box27686_15_gram172_run0 := by decide +kernel

private theorem box27686_15_gram172_run : box27686_15_gram171_left.bind (run row27686Orientation.signs 14 0xa094a0848493a983987380739871974087a3a073a471a37143717031) = box27686_15_gram172_run0 :=
  box27686_15_gram172_run0_eq

def box27686_15_gram172 : Tree 12 := .close 14 0xa094a0848493a983987380739871974087a3a073a471a37143717031
private theorem box27686_15_gram172_checked : box27686_15_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram171_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram172_run (by decide +kernel)

private def box27686_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram171_right.bind (run row27686Orientation.signs 19 0xa094a0848493a9838073809198718471403184a787a387939173a0739871a471a37143717031))).map Grid.toRows)
private def box27686_15_gram173_run0 : Option (Grid 12) := box27686_15_gram173_run0Rows.map Grid.ofRows
private theorem box27686_15_gram173_run0_eq : (box27686_15_gram171_right.bind (run row27686Orientation.signs 19 0xa094a0848493a9838073809198718471403184a787a387939173a0739871a471a37143717031)) = box27686_15_gram173_run0 := by decide +kernel

private theorem box27686_15_gram173_run : box27686_15_gram171_right.bind (run row27686Orientation.signs 19 0xa094a0848493a9838073809198718471403184a787a387939173a0739871a471a37143717031) = box27686_15_gram173_run0 :=
  box27686_15_gram173_run0_eq

def box27686_15_gram173 : Tree 12 := .close 19 0xa094a0848493a9838073809198718471403184a787a387939173a0739871a471a37143717031
private theorem box27686_15_gram173_checked : box27686_15_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram171_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram173_run (by decide +kernel)

def box27686_15_gram171 : Tree 12 := .split 6 0x974087a39143a37143717031 1 7 (-125781897624852) box27686_15_gram172 box27686_15_gram173
private theorem box27686_15_gram171_checked : box27686_15_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram171_run box27686_15_gram171_left_eq box27686_15_gram171_right_eq box27686_15_gram172_checked box27686_15_gram173_checked

private def box27686_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram170_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_15_gram174_run0 : Option (Grid 12) := box27686_15_gram174_run0Rows.map Grid.ofRows
private theorem box27686_15_gram174_run0_eq : (box27686_15_gram170_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_15_gram174_run0 := by decide +kernel

private theorem box27686_15_gram174_run : box27686_15_gram170_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_15_gram174_run0 :=
  box27686_15_gram174_run0_eq

private def box27686_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram174_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram174_left : Option (Grid 12) := box27686_15_gram174_leftRows.map Grid.ofRows
private theorem box27686_15_gram174_left_eq : splitChild? row27686Orientation.signs box27686_15_gram174_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram174_left := by decide +kernel

private def box27686_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram174_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram174_right : Option (Grid 12) := box27686_15_gram174_rightRows.map Grid.ofRows
private theorem box27686_15_gram174_right_eq : splitChild? row27686Orientation.signs box27686_15_gram174_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram174_right := by decide +kernel

private def box27686_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram174_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031))).map Grid.toRows)
private def box27686_15_gram175_run0 : Option (Grid 12) := box27686_15_gram175_run0Rows.map Grid.ofRows
private theorem box27686_15_gram175_run0_eq : (box27686_15_gram174_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031)) = box27686_15_gram175_run0 := by decide +kernel

private theorem box27686_15_gram175_run : box27686_15_gram174_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031) = box27686_15_gram175_run0 :=
  box27686_15_gram175_run0_eq

def box27686_15_gram175 : Tree 12 := .close 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031
private theorem box27686_15_gram175_checked : box27686_15_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram174_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram175_run (by decide +kernel)

private def box27686_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram174_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a073907380739871974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram176_run0 : Option (Grid 12) := box27686_15_gram176_run0Rows.map Grid.ofRows
private theorem box27686_15_gram176_run0_eq : (box27686_15_gram174_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a073907380739871974087a39143a471a37143717031)) = box27686_15_gram176_run0 := by decide +kernel

private theorem box27686_15_gram176_run : box27686_15_gram174_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a073907380739871974087a39143a471a37143717031) = box27686_15_gram176_run0 :=
  box27686_15_gram176_run0_eq

def box27686_15_gram176 : Tree 12 := .close 16 0xa094a0848493a9839873a073907380739871974087a39143a471a37143717031
private theorem box27686_15_gram176_checked : box27686_15_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram176_run (by decide +kernel)

def box27686_15_gram174 : Tree 12 := .split 2 0x87a3a371 1 7 (-125781897624852) box27686_15_gram175 box27686_15_gram176
private theorem box27686_15_gram174_checked : box27686_15_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram174_run box27686_15_gram174_left_eq box27686_15_gram174_right_eq box27686_15_gram175_checked box27686_15_gram176_checked

def box27686_15_gram170 : Tree 12 := .split 0 0x0 3 7 (3565060736462) box27686_15_gram171 box27686_15_gram174
private theorem box27686_15_gram170_checked : box27686_15_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram170_run box27686_15_gram170_left_eq box27686_15_gram170_right_eq box27686_15_gram171_checked box27686_15_gram174_checked

private def box27686_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram169_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_15_gram177_run0 : Option (Grid 12) := box27686_15_gram177_run0Rows.map Grid.ofRows
private theorem box27686_15_gram177_run0_eq : (box27686_15_gram169_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_15_gram177_run0 := by decide +kernel

private theorem box27686_15_gram177_run : box27686_15_gram169_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_15_gram177_run0 :=
  box27686_15_gram177_run0_eq

private def box27686_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram177_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram177_left : Option (Grid 12) := box27686_15_gram177_leftRows.map Grid.ofRows
private theorem box27686_15_gram177_left_eq : splitChild? row27686Orientation.signs box27686_15_gram177_run0 0 0 3 7 (3565060736462) false = box27686_15_gram177_left := by decide +kernel

private def box27686_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram177_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram177_right : Option (Grid 12) := box27686_15_gram177_rightRows.map Grid.ofRows
private theorem box27686_15_gram177_right_eq : splitChild? row27686Orientation.signs box27686_15_gram177_run0 0 0 3 7 (3565060736462) true = box27686_15_gram177_right := by decide +kernel

private def box27686_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram177_left.bind (run row27686Orientation.signs 28 0x8493807387939840847184a7879384939840974084a787938493984084a7879384939073807380919871974087a391734031974043717031))).map Grid.toRows)
private def box27686_15_gram178_run0 : Option (Grid 12) := box27686_15_gram178_run0Rows.map Grid.ofRows
private theorem box27686_15_gram178_run0_eq : (box27686_15_gram177_left.bind (run row27686Orientation.signs 28 0x8493807387939840847184a7879384939840974084a787938493984084a7879384939073807380919871974087a391734031974043717031)) = box27686_15_gram178_run0 := by decide +kernel

private theorem box27686_15_gram178_run : box27686_15_gram177_left.bind (run row27686Orientation.signs 28 0x8493807387939840847184a7879384939840974084a787938493984084a7879384939073807380919871974087a391734031974043717031) = box27686_15_gram178_run0 :=
  box27686_15_gram178_run0_eq

private def box27686_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram178_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram178_left : Option (Grid 12) := box27686_15_gram178_leftRows.map Grid.ofRows
private theorem box27686_15_gram178_left_eq : splitChild? row27686Orientation.signs box27686_15_gram178_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram178_left := by decide +kernel

private def box27686_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram178_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram178_right : Option (Grid 12) := box27686_15_gram178_rightRows.map Grid.ofRows
private theorem box27686_15_gram178_right_eq : splitChild? row27686Orientation.signs box27686_15_gram178_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram178_right := by decide +kernel

private def box27686_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram178_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b7a8b198b193b7839873917381739073a05150319740b3988793987352735371403132709840974084a787a3a98375a1a471a3714371753170319840))).map Grid.toRows)
private def box27686_15_gram179_run0 : Option (Grid 12) := box27686_15_gram179_run0Rows.map Grid.ofRows
private theorem box27686_15_gram179_run0_eq : (box27686_15_gram178_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b7a8b198b193b7839873917381739073a05150319740b3988793987352735371403132709840974084a787a3a98375a1a471a3714371753170319840)) = box27686_15_gram179_run0 := by decide +kernel

private def box27686_15_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram179_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b753b3a9a9b8b7a8b573))).map Grid.toRows)
private def box27686_15_gram179_run32 : Option (Grid 12) := box27686_15_gram179_run32Rows.map Grid.ofRows
private theorem box27686_15_gram179_run32_eq : (box27686_15_gram179_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b753b3a9a9b8b7a8b573)) = box27686_15_gram179_run32 := by decide +kernel

private theorem box27686_15_gram179_run : box27686_15_gram178_left.bind (run row27686Orientation.signs 40 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b7a8b198b193b7839873917381739073a05150319740b3988793987352735371403132709840974084a787a3a98375a1a471a3714371753170319840) = box27686_15_gram179_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b7a8b198b193b7839873917381739073a05150319740b3988793987352735371403132709840974084a787a3a98375a1a471a3714371753170319840 box27686_15_gram179_run0_eq (box27686_15_gram179_run32_eq)

def box27686_15_gram179 : Tree 12 := .close 40 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b7a8b198b193b7839873917381739073a05150319740b3988793987352735371403132709840974084a787a3a98375a1a471a3714371753170319840
private theorem box27686_15_gram179_checked : box27686_15_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram178_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram179_run (by decide +kernel)

private def box27686_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram178_right.bind (run row27686Orientation.signs 13 0x9173907350735371403132709740b783907375a1437170319840))).map Grid.toRows)
private def box27686_15_gram180_run0 : Option (Grid 12) := box27686_15_gram180_run0Rows.map Grid.ofRows
private theorem box27686_15_gram180_run0_eq : (box27686_15_gram178_right.bind (run row27686Orientation.signs 13 0x9173907350735371403132709740b783907375a1437170319840)) = box27686_15_gram180_run0 := by decide +kernel

private theorem box27686_15_gram180_run : box27686_15_gram178_right.bind (run row27686Orientation.signs 13 0x9173907350735371403132709740b783907375a1437170319840) = box27686_15_gram180_run0 :=
  box27686_15_gram180_run0_eq

private def box27686_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram180_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram180_left : Option (Grid 12) := box27686_15_gram180_leftRows.map Grid.ofRows
private theorem box27686_15_gram180_left_eq : splitChild? row27686Orientation.signs box27686_15_gram180_run0 0 0 1 10 (148913746987458) false = box27686_15_gram180_left := by decide +kernel

private def box27686_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram180_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram180_right : Option (Grid 12) := box27686_15_gram180_rightRows.map Grid.ofRows
private theorem box27686_15_gram180_right_eq : splitChild? row27686Orientation.signs box27686_15_gram180_run0 0 0 1 10 (148913746987458) true = box27686_15_gram180_right := by decide +kernel

private def box27686_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram180_left.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a273a341a490b3a9b398b79497a3a9839873a341a041a490a94087a3a983527375a1a471a371a051))).map Grid.toRows)
private def box27686_15_gram181_run0 : Option (Grid 12) := box27686_15_gram181_run0Rows.map Grid.ofRows
private theorem box27686_15_gram181_run0_eq : (box27686_15_gram180_left.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a273a341a490b3a9b398b79497a3a9839873a341a041a490a94087a3a983527375a1a471a371a051)) = box27686_15_gram181_run0 := by decide +kernel

private theorem box27686_15_gram181_run : box27686_15_gram180_left.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a273a341a490b3a9b398b79497a3a9839873a341a041a490a94087a3a983527375a1a471a371a051) = box27686_15_gram181_run0 :=
  box27686_15_gram181_run0_eq

def box27686_15_gram181 : Tree 12 := .close 24 0x52b6b265b2a3b573a273a341a490b3a9b398b79497a3a9839873a341a041a490a94087a3a983527375a1a471a371a051
private theorem box27686_15_gram181_checked : box27686_15_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram181_run (by decide +kernel)

private def box27686_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram180_right.bind (run row27686Orientation.signs 27 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1939873a0515031b7a8b39887a3987352735371a34187a375a1a471a371))).map Grid.toRows)
private def box27686_15_gram182_run0 : Option (Grid 12) := box27686_15_gram182_run0Rows.map Grid.ofRows
private theorem box27686_15_gram182_run0_eq : (box27686_15_gram180_right.bind (run row27686Orientation.signs 27 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1939873a0515031b7a8b39887a3987352735371a34187a375a1a471a371)) = box27686_15_gram182_run0 := by decide +kernel

private theorem box27686_15_gram182_run : box27686_15_gram180_right.bind (run row27686Orientation.signs 27 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1939873a0515031b7a8b39887a3987352735371a34187a375a1a471a371) = box27686_15_gram182_run0 :=
  box27686_15_gram182_run0_eq

def box27686_15_gram182 : Tree 12 := .close 27 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1939873a0515031b7a8b39887a3987352735371a34187a375a1a471a371
private theorem box27686_15_gram182_checked : box27686_15_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram182_run (by decide +kernel)

def box27686_15_gram180 : Tree 12 := .split 13 0x9173907350735371403132709740b783907375a1437170319840 1 10 (148913746987458) box27686_15_gram181 box27686_15_gram182
private theorem box27686_15_gram180_checked : box27686_15_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram180_run box27686_15_gram180_left_eq box27686_15_gram180_right_eq box27686_15_gram181_checked box27686_15_gram182_checked

def box27686_15_gram178 : Tree 12 := .split 28 0x8493807387939840847184a7879384939840974084a787938493984084a7879384939073807380919871974087a391734031974043717031 1 7 (-125781897624852) box27686_15_gram179 box27686_15_gram180
private theorem box27686_15_gram178_checked : box27686_15_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram178_run box27686_15_gram178_left_eq box27686_15_gram178_right_eq box27686_15_gram179_checked box27686_15_gram180_checked

private def box27686_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram177_right.bind (run row27686Orientation.signs 3 0x974087a37031))).map Grid.toRows)
private def box27686_15_gram183_run0 : Option (Grid 12) := box27686_15_gram183_run0Rows.map Grid.ofRows
private theorem box27686_15_gram183_run0_eq : (box27686_15_gram177_right.bind (run row27686Orientation.signs 3 0x974087a37031)) = box27686_15_gram183_run0 := by decide +kernel

private theorem box27686_15_gram183_run : box27686_15_gram177_right.bind (run row27686Orientation.signs 3 0x974087a37031) = box27686_15_gram183_run0 :=
  box27686_15_gram183_run0_eq

private def box27686_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram183_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram183_left : Option (Grid 12) := box27686_15_gram183_leftRows.map Grid.ofRows
private theorem box27686_15_gram183_left_eq : splitChild? row27686Orientation.signs box27686_15_gram183_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram183_left := by decide +kernel

private def box27686_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram183_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram183_right : Option (Grid 12) := box27686_15_gram183_rightRows.map Grid.ofRows
private theorem box27686_15_gram183_right_eq : splitChild? row27686Orientation.signs box27686_15_gram183_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram183_right := by decide +kernel

private def box27686_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram183_left.bind (run row27686Orientation.signs 32 0x97b5b79575b375a3b783b573b753b781a34197a0a490b3a9a9b895b8b7a8b19885a4b57385738173ba81a940b7a8b19884a78793b193b3988493819398739573917390739840974085a784a787a38793a983a341403198709740a07390738073a4715471a371437175317031))).map Grid.toRows)
private def box27686_15_gram184_run0 : Option (Grid 12) := box27686_15_gram184_run0Rows.map Grid.ofRows
private theorem box27686_15_gram184_run0_eq : (box27686_15_gram183_left.bind (run row27686Orientation.signs 32 0x97b5b79575b375a3b783b573b753b781a34197a0a490b3a9a9b895b8b7a8b19885a4b57385738173ba81a940b7a8b19884a78793b193b3988493819398739573917390739840974085a784a787a38793a983a341403198709740a07390738073a4715471a371437175317031)) = box27686_15_gram184_run0 := by decide +kernel

private def box27686_15_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram184_run0.bind (run row27686Orientation.signs 22 0x97b5b79575b375a3b783b573b753b781a34197a0a490b3a9a9b895b8b7a8b19885a4b57385738173ba81a940))).map Grid.toRows)
private def box27686_15_gram184_run32 : Option (Grid 12) := box27686_15_gram184_run32Rows.map Grid.ofRows
private theorem box27686_15_gram184_run32_eq : (box27686_15_gram184_run0.bind (run row27686Orientation.signs 22 0x97b5b79575b375a3b783b573b753b781a34197a0a490b3a9a9b895b8b7a8b19885a4b57385738173ba81a940)) = box27686_15_gram184_run32 := by decide +kernel

private theorem box27686_15_gram184_run : box27686_15_gram183_left.bind (run row27686Orientation.signs 54 0x97b5b79575b375a3b783b573b753b781a34197a0a490b3a9a9b895b8b7a8b19885a4b57385738173ba81a940b7a8b19884a78793b193b3988493819398739573917390739840974085a784a787a38793a983a341403198709740a07390738073a4715471a371437175317031) = box27686_15_gram184_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x97b5b79575b375a3b783b573b753b781a34197a0a490b3a9a9b895b8b7a8b19885a4b57385738173ba81a940b7a8b19884a78793b193b3988493819398739573917390739840974085a784a787a38793a983a341403198709740a07390738073a4715471a371437175317031 box27686_15_gram184_run0_eq (box27686_15_gram184_run32_eq)

def box27686_15_gram184 : Tree 12 := .close 54 0x97b5b79575b375a3b783b573b753b781a34197a0a490b3a9a9b895b8b7a8b19885a4b57385738173ba81a940b7a8b19884a78793b193b3988493819398739573917390739840974085a784a787a38793a983a341403198709740a07390738073a4715471a371437175317031
private theorem box27686_15_gram184_checked : box27686_15_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram183_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram184_run (by decide +kernel)

private def box27686_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram183_right.bind (run row27686Orientation.signs 24 0x8793b1939740b3989873917390739840974084a787a3879384939073a341403132709740981080739143a47143717031))).map Grid.toRows)
private def box27686_15_gram185_run0 : Option (Grid 12) := box27686_15_gram185_run0Rows.map Grid.ofRows
private theorem box27686_15_gram185_run0_eq : (box27686_15_gram183_right.bind (run row27686Orientation.signs 24 0x8793b1939740b3989873917390739840974084a787a3879384939073a341403132709740981080739143a47143717031)) = box27686_15_gram185_run0 := by decide +kernel

private theorem box27686_15_gram185_run : box27686_15_gram183_right.bind (run row27686Orientation.signs 24 0x8793b1939740b3989873917390739840974084a787a3879384939073a341403132709740981080739143a47143717031) = box27686_15_gram185_run0 :=
  box27686_15_gram185_run0_eq

private def box27686_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram185_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram185_left : Option (Grid 12) := box27686_15_gram185_leftRows.map Grid.ofRows
private theorem box27686_15_gram185_left_eq : splitChild? row27686Orientation.signs box27686_15_gram185_run0 0 0 1 10 (148913746987458) false = box27686_15_gram185_left := by decide +kernel

private def box27686_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram185_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram185_right : Option (Grid 12) := box27686_15_gram185_rightRows.map Grid.ofRows
private theorem box27686_15_gram185_right_eq : splitChild? row27686Orientation.signs box27686_15_gram185_run0 0 0 1 10 (148913746987458) true = box27686_15_gram185_right := by decide +kernel

private def box27686_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram185_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_15_gram186_run0 : Option (Grid 12) := box27686_15_gram186_run0Rows.map Grid.ofRows
private theorem box27686_15_gram186_run0_eq : (box27686_15_gram185_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341)) = box27686_15_gram186_run0 := by decide +kernel

private theorem box27686_15_gram186_run : box27686_15_gram185_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341) = box27686_15_gram186_run0 :=
  box27686_15_gram186_run0_eq

def box27686_15_gram186 : Tree 12 := .close 9 0xa983a341a490a940a983a073a471a051a341
private theorem box27686_15_gram186_checked : box27686_15_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram185_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram186_run (by decide +kernel)

private def box27686_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram185_right.bind (run row27686Orientation.signs 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a341))).map Grid.toRows)
private def box27686_15_gram187_run0 : Option (Grid 12) := box27686_15_gram187_run0Rows.map Grid.ofRows
private theorem box27686_15_gram187_run0_eq : (box27686_15_gram185_right.bind (run row27686Orientation.signs 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a341)) = box27686_15_gram187_run0 := by decide +kernel

private theorem box27686_15_gram187_run : box27686_15_gram185_right.bind (run row27686Orientation.signs 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a341) = box27686_15_gram187_run0 :=
  box27686_15_gram187_run0_eq

def box27686_15_gram187 : Tree 12 := .close 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a341
private theorem box27686_15_gram187_checked : box27686_15_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram185_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram187_run (by decide +kernel)

def box27686_15_gram185 : Tree 12 := .split 24 0x8793b1939740b3989873917390739840974084a787a3879384939073a341403132709740981080739143a47143717031 1 10 (148913746987458) box27686_15_gram186 box27686_15_gram187
private theorem box27686_15_gram185_checked : box27686_15_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram185_run box27686_15_gram185_left_eq box27686_15_gram185_right_eq box27686_15_gram186_checked box27686_15_gram187_checked

def box27686_15_gram183 : Tree 12 := .split 3 0x974087a37031 1 7 (-125781897624852) box27686_15_gram184 box27686_15_gram185
private theorem box27686_15_gram183_checked : box27686_15_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram183_run box27686_15_gram183_left_eq box27686_15_gram183_right_eq box27686_15_gram184_checked box27686_15_gram185_checked

def box27686_15_gram177 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (3565060736462) box27686_15_gram178 box27686_15_gram183
private theorem box27686_15_gram177_checked : box27686_15_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram177_run box27686_15_gram177_left_eq box27686_15_gram177_right_eq box27686_15_gram178_checked box27686_15_gram183_checked

def box27686_15_gram169 : Tree 12 := .split 5 0x97419541403143717031 1 10 (137347822306155) box27686_15_gram170 box27686_15_gram177
private theorem box27686_15_gram169_checked : box27686_15_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram157_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram169_run box27686_15_gram169_left_eq box27686_15_gram169_right_eq box27686_15_gram170_checked box27686_15_gram177_checked

def box27686_15_gram157 : Tree 12 := .split 0 0x0 1 7 (-137347822306155) box27686_15_gram158 box27686_15_gram169
theorem box27686_15_gram157_checked : box27686_15_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram157_run box27686_15_gram157_left_eq box27686_15_gram157_right_eq box27686_15_gram158_checked box27686_15_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
