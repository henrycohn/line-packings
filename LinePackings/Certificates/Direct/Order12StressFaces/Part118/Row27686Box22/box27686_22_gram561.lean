module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram560_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram561_run0 : Option (Grid 12) := box27686_22_gram561_run0Rows.map Grid.ofRows
private theorem box27686_22_gram561_run0_eq : (box27686_22_gram560_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram561_run0 := by decide +kernel

private theorem box27686_22_gram561_run : box27686_22_gram560_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram561_run0 :=
  box27686_22_gram561_run0_eq

private def box27686_22_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram561_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram561_left : Option (Grid 12) := box27686_22_gram561_leftRows.map Grid.ofRows
private theorem box27686_22_gram561_left_eq : splitChild? row27686Orientation.signs box27686_22_gram561_run0 0 0 3 7 (6571999275863) false = box27686_22_gram561_left := by decide +kernel

private def box27686_22_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram561_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram561_right : Option (Grid 12) := box27686_22_gram561_rightRows.map Grid.ofRows
private theorem box27686_22_gram561_right_eq : splitChild? row27686Orientation.signs box27686_22_gram561_run0 0 0 3 7 (6571999275863) true = box27686_22_gram561_right := by decide +kernel

private def box27686_22_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram561_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_22_gram562_run0 : Option (Grid 12) := box27686_22_gram562_run0Rows.map Grid.ofRows
private theorem box27686_22_gram562_run0_eq : (box27686_22_gram561_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_22_gram562_run0 := by decide +kernel

private theorem box27686_22_gram562_run : box27686_22_gram561_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_22_gram562_run0 :=
  box27686_22_gram562_run0_eq

private def box27686_22_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram562_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram562_left : Option (Grid 12) := box27686_22_gram562_leftRows.map Grid.ofRows
private theorem box27686_22_gram562_left_eq : splitChild? row27686Orientation.signs box27686_22_gram562_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram562_left := by decide +kernel

private def box27686_22_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram562_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram562_right : Option (Grid 12) := box27686_22_gram562_rightRows.map Grid.ofRows
private theorem box27686_22_gram562_right_eq : splitChild? row27686Orientation.signs box27686_22_gram562_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram562_right := by decide +kernel

private def box27686_22_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram562_left.bind (run row27686Orientation.signs 28 0xb78390738073b398879384939873a940984097408073847184a7879384932173a073987140313270974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_22_gram563_run0 : Option (Grid 12) := box27686_22_gram563_run0Rows.map Grid.ofRows
private theorem box27686_22_gram563_run0_eq : (box27686_22_gram562_left.bind (run row27686Orientation.signs 28 0xb78390738073b398879384939873a940984097408073847184a7879384932173a073987140313270974087a39143a471a371437197417031)) = box27686_22_gram563_run0 := by decide +kernel

private theorem box27686_22_gram563_run : box27686_22_gram562_left.bind (run row27686Orientation.signs 28 0xb78390738073b398879384939873a940984097408073847184a7879384932173a073987140313270974087a39143a471a371437197417031) = box27686_22_gram563_run0 :=
  box27686_22_gram563_run0_eq

private def box27686_22_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram563_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram563_left : Option (Grid 12) := box27686_22_gram563_leftRows.map Grid.ofRows
private theorem box27686_22_gram563_left_eq : splitChild? row27686Orientation.signs box27686_22_gram563_run0 0 0 1 10 (128174959840615) false = box27686_22_gram563_left := by decide +kernel

private def box27686_22_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram563_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram563_right : Option (Grid 12) := box27686_22_gram563_rightRows.map Grid.ofRows
private theorem box27686_22_gram563_right_eq : splitChild? row27686Orientation.signs box27686_22_gram563_run0 0 0 1 10 (128174959840615) true = box27686_22_gram563_right := by decide +kernel

private def box27686_22_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram563_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_22_gram564_run0 : Option (Grid 12) := box27686_22_gram564_run0Rows.map Grid.ofRows
private theorem box27686_22_gram564_run0_eq : (box27686_22_gram563_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a983a073a471a371a341)) = box27686_22_gram564_run0 := by decide +kernel

private theorem box27686_22_gram564_run : box27686_22_gram563_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a983a073a471a371a341) = box27686_22_gram564_run0 :=
  box27686_22_gram564_run0_eq

def box27686_22_gram564 : Tree 12 := .close 8 0xa094a08480a3a983a073a471a371a341
private theorem box27686_22_gram564_checked : box27686_22_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram563_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram564_run (by decide +kernel)

private def box27686_22_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram563_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193a9839873b573a051a3415031a490a9409740b3a9b398b79487a3a9839873a27352738173907350735371a341a041a94097a387a3a983a07375a1a471a341a041))).map Grid.toRows)
private def box27686_22_gram565_run0 : Option (Grid 12) := box27686_22_gram565_run0Rows.map Grid.ofRows
private theorem box27686_22_gram565_run0_eq : (box27686_22_gram563_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193a9839873b573a051a3415031a490a9409740b3a9b398b79487a3a9839873a27352738173907350735371a341a041a94097a387a3a983a07375a1a471a341a041)) = box27686_22_gram565_run0 := by decide +kernel

private def box27686_22_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram565_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193))).map Grid.toRows)
private def box27686_22_gram565_run32 : Option (Grid 12) := box27686_22_gram565_run32Rows.map Grid.ofRows
private theorem box27686_22_gram565_run32_eq : (box27686_22_gram565_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193)) = box27686_22_gram565_run32 := by decide +kernel

private def box27686_22_gram565_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram565_run32.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_22_gram565_run64 : Option (Grid 12) := box27686_22_gram565_run64Rows.map Grid.ofRows
private theorem box27686_22_gram565_run64_eq : (box27686_22_gram565_run32.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_22_gram565_run64 := by decide +kernel

private theorem box27686_22_gram565_run : box27686_22_gram563_right.bind (run row27686Orientation.signs 66 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193a9839873b573a051a3415031a490a9409740b3a9b398b79487a3a9839873a27352738173907350735371a341a041a94097a387a3a983a07375a1a471a341a041) = box27686_22_gram565_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193a9839873b573a051a3415031a490a9409740b3a9b398b79487a3a9839873a27352738173907350735371a341a041a94097a387a3a983a07375a1a471a341a041 box27686_22_gram565_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193 box27686_22_gram565_run32_eq (box27686_22_gram565_run64_eq))

def box27686_22_gram565 : Tree 12 := .close 66 0xb753b562b732b281b3a9b7a8b19852b6b1a5b265917497a3b2a3a9839873b573a27382738173ba32b732b781a341a490a940b3a9b198b265b794917497a387a38793b193a9839873b573a051a3415031a490a9409740b3a9b398b79487a3a9839873a27352738173907350735371a341a041a94097a387a3a983a07375a1a471a341a041
private theorem box27686_22_gram565_checked : box27686_22_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram563_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram565_run (by decide +kernel)

def box27686_22_gram563 : Tree 12 := .split 28 0xb78390738073b398879384939873a940984097408073847184a7879384932173a073987140313270974087a39143a471a371437197417031 1 10 (128174959840615) box27686_22_gram564 box27686_22_gram565
private theorem box27686_22_gram563_checked : box27686_22_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram562_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram563_run box27686_22_gram563_left_eq box27686_22_gram563_right_eq box27686_22_gram564_checked box27686_22_gram565_checked

private def box27686_22_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram562_right.bind (run row27686Orientation.signs 11 0x87939871974091409731403187a39143a37143717031))).map Grid.toRows)
private def box27686_22_gram566_run0 : Option (Grid 12) := box27686_22_gram566_run0Rows.map Grid.ofRows
private theorem box27686_22_gram566_run0_eq : (box27686_22_gram562_right.bind (run row27686Orientation.signs 11 0x87939871974091409731403187a39143a37143717031)) = box27686_22_gram566_run0 := by decide +kernel

private theorem box27686_22_gram566_run : box27686_22_gram562_right.bind (run row27686Orientation.signs 11 0x87939871974091409731403187a39143a37143717031) = box27686_22_gram566_run0 :=
  box27686_22_gram566_run0_eq

private def box27686_22_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram566_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram566_left : Option (Grid 12) := box27686_22_gram566_leftRows.map Grid.ofRows
private theorem box27686_22_gram566_left_eq : splitChild? row27686Orientation.signs box27686_22_gram566_run0 0 0 1 10 (128174959840615) false = box27686_22_gram566_left := by decide +kernel

private def box27686_22_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram566_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram566_right : Option (Grid 12) := box27686_22_gram566_rightRows.map Grid.ofRows
private theorem box27686_22_gram566_right_eq : splitChild? row27686Orientation.signs box27686_22_gram566_run0 0 0 1 10 (128174959840615) true = box27686_22_gram566_right := by decide +kernel

private def box27686_22_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram566_left.bind (run row27686Orientation.signs 17 0x93a898a3a341a490a940a09490a3a98398739871a341a041a94087a3a073a471a371))).map Grid.toRows)
private def box27686_22_gram567_run0 : Option (Grid 12) := box27686_22_gram567_run0Rows.map Grid.ofRows
private theorem box27686_22_gram567_run0_eq : (box27686_22_gram566_left.bind (run row27686Orientation.signs 17 0x93a898a3a341a490a940a09490a3a98398739871a341a041a94087a3a073a471a371)) = box27686_22_gram567_run0 := by decide +kernel

private theorem box27686_22_gram567_run : box27686_22_gram566_left.bind (run row27686Orientation.signs 17 0x93a898a3a341a490a940a09490a3a98398739871a341a041a94087a3a073a471a371) = box27686_22_gram567_run0 :=
  box27686_22_gram567_run0_eq

def box27686_22_gram567 : Tree 12 := .close 17 0x93a898a3a341a490a940a09490a3a98398739871a341a041a94087a3a073a471a371
private theorem box27686_22_gram567_checked : box27686_22_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram566_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram567_run (by decide +kernel)

private def box27686_22_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram566_right.bind (run row27686Orientation.signs 11 0x984087a3849380738471a34184a787a375a1a471a341))).map Grid.toRows)
private def box27686_22_gram568_run0 : Option (Grid 12) := box27686_22_gram568_run0Rows.map Grid.ofRows
private theorem box27686_22_gram568_run0_eq : (box27686_22_gram566_right.bind (run row27686Orientation.signs 11 0x984087a3849380738471a34184a787a375a1a471a341)) = box27686_22_gram568_run0 := by decide +kernel

private theorem box27686_22_gram568_run : box27686_22_gram566_right.bind (run row27686Orientation.signs 11 0x984087a3849380738471a34184a787a375a1a471a341) = box27686_22_gram568_run0 :=
  box27686_22_gram568_run0_eq

private def box27686_22_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram568_run0 0 0 3 7 (646575840793) false).map Grid.toRows)
private def box27686_22_gram568_left : Option (Grid 12) := box27686_22_gram568_leftRows.map Grid.ofRows
private theorem box27686_22_gram568_left_eq : splitChild? row27686Orientation.signs box27686_22_gram568_run0 0 0 3 7 (646575840793) false = box27686_22_gram568_left := by decide +kernel

private def box27686_22_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram568_run0 0 0 3 7 (646575840793) true).map Grid.toRows)
private def box27686_22_gram568_right : Option (Grid 12) := box27686_22_gram568_rightRows.map Grid.ofRows
private theorem box27686_22_gram568_right_eq : splitChild? row27686Orientation.signs box27686_22_gram568_run0 0 0 3 7 (646575840793) true = box27686_22_gram568_right := by decide +kernel

private def box27686_22_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram568_left.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a27352739173817332709740b39887a39873a37153717031))).map Grid.toRows)
private def box27686_22_gram569_run0 : Option (Grid 12) := box27686_22_gram569_run0Rows.map Grid.ofRows
private theorem box27686_22_gram569_run0_eq : (box27686_22_gram568_left.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a27352739173817332709740b39887a39873a37153717031)) = box27686_22_gram569_run0 := by decide +kernel

private theorem box27686_22_gram569_run : box27686_22_gram568_left.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a27352739173817332709740b39887a39873a37153717031) = box27686_22_gram569_run0 :=
  box27686_22_gram569_run0_eq

def box27686_22_gram569 : Tree 12 := .close 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a27352739173817332709740b39887a39873a37153717031
private theorem box27686_22_gram569_checked : box27686_22_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram569_run (by decide +kernel)

private def box27686_22_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram568_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a273527332709740b39887a398739143a371537143717031))).map Grid.toRows)
private def box27686_22_gram570_run0 : Option (Grid 12) := box27686_22_gram570_run0Rows.map Grid.ofRows
private theorem box27686_22_gram570_run0_eq : (box27686_22_gram568_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a273527332709740b39887a398739143a371537143717031)) = box27686_22_gram570_run0 := by decide +kernel

private theorem box27686_22_gram570_run : box27686_22_gram568_right.bind (run row27686Orientation.signs 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a273527332709740b39887a398739143a371537143717031) = box27686_22_gram570_run0 :=
  box27686_22_gram570_run0_eq

def box27686_22_gram570 : Tree 12 := .close 26 0x52b6b265b2a3b573ba81b781b398b198b79491748793b19397839873a273527332709740b39887a398739143a371537143717031
private theorem box27686_22_gram570_checked : box27686_22_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram568_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram570_run (by decide +kernel)

def box27686_22_gram568 : Tree 12 := .split 11 0x984087a3849380738471a34184a787a375a1a471a341 3 7 (646575840793) box27686_22_gram569 box27686_22_gram570
private theorem box27686_22_gram568_checked : box27686_22_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram566_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram568_run box27686_22_gram568_left_eq box27686_22_gram568_right_eq box27686_22_gram569_checked box27686_22_gram570_checked

def box27686_22_gram566 : Tree 12 := .split 11 0x87939871974091409731403187a39143a37143717031 1 10 (128174959840615) box27686_22_gram567 box27686_22_gram568
private theorem box27686_22_gram566_checked : box27686_22_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram566_run box27686_22_gram566_left_eq box27686_22_gram566_right_eq box27686_22_gram567_checked box27686_22_gram568_checked

def box27686_22_gram562 : Tree 12 := .split 2 0x91434371 1 7 (-105357406632723) box27686_22_gram563 box27686_22_gram566
private theorem box27686_22_gram562_checked : box27686_22_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram562_run box27686_22_gram562_left_eq box27686_22_gram562_right_eq box27686_22_gram563_checked box27686_22_gram566_checked

private def box27686_22_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram561_right.bind (run row27686Orientation.signs 6 0xa05140315073914343717031))).map Grid.toRows)
private def box27686_22_gram571_run0 : Option (Grid 12) := box27686_22_gram571_run0Rows.map Grid.ofRows
private theorem box27686_22_gram571_run0_eq : (box27686_22_gram561_right.bind (run row27686Orientation.signs 6 0xa05140315073914343717031)) = box27686_22_gram571_run0 := by decide +kernel

private theorem box27686_22_gram571_run : box27686_22_gram561_right.bind (run row27686Orientation.signs 6 0xa05140315073914343717031) = box27686_22_gram571_run0 :=
  box27686_22_gram571_run0_eq

private def box27686_22_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram571_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram571_left : Option (Grid 12) := box27686_22_gram571_leftRows.map Grid.ofRows
private theorem box27686_22_gram571_left_eq : splitChild? row27686Orientation.signs box27686_22_gram571_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram571_left := by decide +kernel

private def box27686_22_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram571_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram571_right : Option (Grid 12) := box27686_22_gram571_rightRows.map Grid.ofRows
private theorem box27686_22_gram571_right_eq : splitChild? row27686Orientation.signs box27686_22_gram571_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram571_right := by decide +kernel

private def box27686_22_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram571_left.bind (run row27686Orientation.signs 30 0xa983a0739073a341a49097a38493a9839073984097408073847184a787938493a0739871a3414031a940974087a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_22_gram572_run0 : Option (Grid 12) := box27686_22_gram572_run0Rows.map Grid.ofRows
private theorem box27686_22_gram572_run0_eq : (box27686_22_gram571_left.bind (run row27686Orientation.signs 30 0xa983a0739073a341a49097a38493a9839073984097408073847184a787938493a0739871a3414031a940974087a391739143a471a371437197417031)) = box27686_22_gram572_run0 := by decide +kernel

private theorem box27686_22_gram572_run : box27686_22_gram571_left.bind (run row27686Orientation.signs 30 0xa983a0739073a341a49097a38493a9839073984097408073847184a787938493a0739871a3414031a940974087a391739143a471a371437197417031) = box27686_22_gram572_run0 :=
  box27686_22_gram572_run0_eq

private def box27686_22_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram572_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram572_left : Option (Grid 12) := box27686_22_gram572_leftRows.map Grid.ofRows
private theorem box27686_22_gram572_left_eq : splitChild? row27686Orientation.signs box27686_22_gram572_run0 0 0 1 10 (128174959840615) false = box27686_22_gram572_left := by decide +kernel

private def box27686_22_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram572_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram572_right : Option (Grid 12) := box27686_22_gram572_rightRows.map Grid.ofRows
private theorem box27686_22_gram572_right_eq : splitChild? row27686Orientation.signs box27686_22_gram572_run0 0 0 1 10 (128174959840615) true = box27686_22_gram572_right := by decide +kernel

private def box27686_22_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram572_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_22_gram573_run0 : Option (Grid 12) := box27686_22_gram573_run0Rows.map Grid.ofRows
private theorem box27686_22_gram573_run0_eq : (box27686_22_gram572_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_22_gram573_run0 := by decide +kernel

private theorem box27686_22_gram573_run : box27686_22_gram572_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_22_gram573_run0 :=
  box27686_22_gram573_run0_eq

def box27686_22_gram573 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_22_gram573_checked : box27686_22_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram573_run (by decide +kernel)

private def box27686_22_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram572_right.bind (run row27686Orientation.signs 9 0x40a8a09480a3a983a073a471a051a341a490))).map Grid.toRows)
private def box27686_22_gram574_run0 : Option (Grid 12) := box27686_22_gram574_run0Rows.map Grid.ofRows
private theorem box27686_22_gram574_run0_eq : (box27686_22_gram572_right.bind (run row27686Orientation.signs 9 0x40a8a09480a3a983a073a471a051a341a490)) = box27686_22_gram574_run0 := by decide +kernel

private theorem box27686_22_gram574_run : box27686_22_gram572_right.bind (run row27686Orientation.signs 9 0x40a8a09480a3a983a073a471a051a341a490) = box27686_22_gram574_run0 :=
  box27686_22_gram574_run0_eq

def box27686_22_gram574 : Tree 12 := .close 9 0x40a8a09480a3a983a073a471a051a341a490
private theorem box27686_22_gram574_checked : box27686_22_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram572_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram574_run (by decide +kernel)

def box27686_22_gram572 : Tree 12 := .split 30 0xa983a0739073a341a49097a38493a9839073984097408073847184a787938493a0739871a3414031a940974087a391739143a471a371437197417031 1 10 (128174959840615) box27686_22_gram573 box27686_22_gram574
private theorem box27686_22_gram572_checked : box27686_22_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram571_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram572_run box27686_22_gram572_left_eq box27686_22_gram572_right_eq box27686_22_gram573_checked box27686_22_gram574_checked

private def box27686_22_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram571_right.bind (run row27686Orientation.signs 21 0x879384939840847184a787938493807398719740914087a32173a34140313270a471a371437197317031))).map Grid.toRows)
private def box27686_22_gram575_run0 : Option (Grid 12) := box27686_22_gram575_run0Rows.map Grid.ofRows
private theorem box27686_22_gram575_run0_eq : (box27686_22_gram571_right.bind (run row27686Orientation.signs 21 0x879384939840847184a787938493807398719740914087a32173a34140313270a471a371437197317031)) = box27686_22_gram575_run0 := by decide +kernel

private theorem box27686_22_gram575_run : box27686_22_gram571_right.bind (run row27686Orientation.signs 21 0x879384939840847184a787938493807398719740914087a32173a34140313270a471a371437197317031) = box27686_22_gram575_run0 :=
  box27686_22_gram575_run0_eq

private def box27686_22_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram575_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram575_left : Option (Grid 12) := box27686_22_gram575_leftRows.map Grid.ofRows
private theorem box27686_22_gram575_left_eq : splitChild? row27686Orientation.signs box27686_22_gram575_run0 0 0 1 10 (128174959840615) false = box27686_22_gram575_left := by decide +kernel

private def box27686_22_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram575_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram575_right : Option (Grid 12) := box27686_22_gram575_rightRows.map Grid.ofRows
private theorem box27686_22_gram575_right_eq : splitChild? row27686Orientation.signs box27686_22_gram575_run0 0 0 1 10 (128174959840615) true = box27686_22_gram575_right := by decide +kernel

private def box27686_22_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram575_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_22_gram576_run0 : Option (Grid 12) := box27686_22_gram576_run0Rows.map Grid.ofRows
private theorem box27686_22_gram576_run0_eq : (box27686_22_gram575_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a073a471a371a341)) = box27686_22_gram576_run0 := by decide +kernel

private theorem box27686_22_gram576_run : box27686_22_gram575_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a073a471a371a341) = box27686_22_gram576_run0 :=
  box27686_22_gram576_run0_eq

def box27686_22_gram576 : Tree 12 := .close 9 0x40a880a7a09480a3a983a073a471a371a341
private theorem box27686_22_gram576_checked : box27686_22_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram575_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram576_run (by decide +kernel)

private def box27686_22_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram575_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a8b19852b6b1a5b573b27382738173b792ba32b3a9b7a8b265b573ba81b781a9409740b398b198b794917490a38793b193978398738173a051503192a0a9409740b398917497a387a392a390a3a9839873a2735273a0735371a341a94087a375a1a471a341a041))).map Grid.toRows)
private def box27686_22_gram577_run0 : Option (Grid 12) := box27686_22_gram577_run0Rows.map Grid.ofRows
private theorem box27686_22_gram577_run0_eq : (box27686_22_gram575_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a8b19852b6b1a5b573b27382738173b792ba32b3a9b7a8b265b573ba81b781a9409740b398b198b794917490a38793b193978398738173a051503192a0a9409740b398917497a387a392a390a3a9839873a2735273a0735371a341a94087a375a1a471a341a041)) = box27686_22_gram577_run0 := by decide +kernel

private def box27686_22_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram577_run0.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b732b281b7a8b19852b6b1a5b573b27382738173b792ba32b3a9b7a8b265b573ba81b781a9409740b398b198))).map Grid.toRows)
private def box27686_22_gram577_run32 : Option (Grid 12) := box27686_22_gram577_run32Rows.map Grid.ofRows
private theorem box27686_22_gram577_run32_eq : (box27686_22_gram577_run0.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b732b281b7a8b19852b6b1a5b573b27382738173b792ba32b3a9b7a8b265b573ba81b781a9409740b398b198)) = box27686_22_gram577_run32 := by decide +kernel

private theorem box27686_22_gram577_run : box27686_22_gram575_right.bind (run row27686Orientation.signs 59 0xb265b573b273b753b562b732b281b7a8b19852b6b1a5b573b27382738173b792ba32b3a9b7a8b265b573ba81b781a9409740b398b198b794917490a38793b193978398738173a051503192a0a9409740b398917497a387a392a390a3a9839873a2735273a0735371a341a94087a375a1a471a341a041) = box27686_22_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb265b573b273b753b562b732b281b7a8b19852b6b1a5b573b27382738173b792ba32b3a9b7a8b265b573ba81b781a9409740b398b198b794917490a38793b193978398738173a051503192a0a9409740b398917497a387a392a390a3a9839873a2735273a0735371a341a94087a375a1a471a341a041 box27686_22_gram577_run0_eq (box27686_22_gram577_run32_eq)

def box27686_22_gram577 : Tree 12 := .close 59 0xb265b573b273b753b562b732b281b7a8b19852b6b1a5b573b27382738173b792ba32b3a9b7a8b265b573ba81b781a9409740b398b198b794917490a38793b193978398738173a051503192a0a9409740b398917497a387a392a390a3a9839873a2735273a0735371a341a94087a375a1a471a341a041
private theorem box27686_22_gram577_checked : box27686_22_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram575_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram577_run (by decide +kernel)

def box27686_22_gram575 : Tree 12 := .split 21 0x879384939840847184a787938493807398719740914087a32173a34140313270a471a371437197317031 1 10 (128174959840615) box27686_22_gram576 box27686_22_gram577
private theorem box27686_22_gram575_checked : box27686_22_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram571_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram575_run box27686_22_gram575_left_eq box27686_22_gram575_right_eq box27686_22_gram576_checked box27686_22_gram577_checked

def box27686_22_gram571 : Tree 12 := .split 6 0xa05140315073914343717031 1 7 (-105357406632723) box27686_22_gram572 box27686_22_gram575
private theorem box27686_22_gram571_checked : box27686_22_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram561_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram571_run box27686_22_gram571_left_eq box27686_22_gram571_right_eq box27686_22_gram572_checked box27686_22_gram575_checked

def box27686_22_gram561 : Tree 12 := .split 1 0x75a1 3 7 (6571999275863) box27686_22_gram562 box27686_22_gram571
theorem box27686_22_gram561_checked : box27686_22_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram560_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram561_run box27686_22_gram561_left_eq box27686_22_gram561_right_eq box27686_22_gram562_checked box27686_22_gram571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
