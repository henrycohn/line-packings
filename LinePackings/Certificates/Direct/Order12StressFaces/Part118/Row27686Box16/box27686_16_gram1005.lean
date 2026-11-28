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
private def box27686_16_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1004_left.bind (run row27686Orientation.signs 12 0x43714351a941974195419173507375a1a471547163717031))).map Grid.toRows)
private def box27686_16_gram1005_run0 : Option (Grid 12) := box27686_16_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1005_run0_eq : (box27686_16_gram1004_left.bind (run row27686Orientation.signs 12 0x43714351a941974195419173507375a1a471547163717031)) = box27686_16_gram1005_run0 := by decide +kernel

private theorem box27686_16_gram1005_run : box27686_16_gram1004_left.bind (run row27686Orientation.signs 12 0x43714351a941974195419173507375a1a471547163717031) = box27686_16_gram1005_run0 :=
  box27686_16_gram1005_run0_eq

private def box27686_16_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1005_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram1005_left : Option (Grid 12) := box27686_16_gram1005_leftRows.map Grid.ofRows
private theorem box27686_16_gram1005_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1005_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1005_left := by decide +kernel

private def box27686_16_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1005_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram1005_right : Option (Grid 12) := box27686_16_gram1005_rightRows.map Grid.ofRows
private theorem box27686_16_gram1005_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1005_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1005_right := by decide +kernel

private def box27686_16_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1005_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_16_gram1006_run0 : Option (Grid 12) := box27686_16_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1006_run0_eq : (box27686_16_gram1005_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_16_gram1006_run0 := by decide +kernel

private theorem box27686_16_gram1006_run : box27686_16_gram1005_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_16_gram1006_run0 :=
  box27686_16_gram1006_run0_eq

private def box27686_16_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1006_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1006_left : Option (Grid 12) := box27686_16_gram1006_leftRows.map Grid.ofRows
private theorem box27686_16_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1006_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1006_left := by decide +kernel

private def box27686_16_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1006_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1006_right : Option (Grid 12) := box27686_16_gram1006_rightRows.map Grid.ofRows
private theorem box27686_16_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1006_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1006_right := by decide +kernel

private def box27686_16_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1006_left.bind (run row27686Orientation.signs 14 0x98a084a0a98380739871a940974084a787a3a073a341403143717031))).map Grid.toRows)
private def box27686_16_gram1007_run0 : Option (Grid 12) := box27686_16_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1007_run0_eq : (box27686_16_gram1006_left.bind (run row27686Orientation.signs 14 0x98a084a0a98380739871a940974084a787a3a073a341403143717031)) = box27686_16_gram1007_run0 := by decide +kernel

private theorem box27686_16_gram1007_run : box27686_16_gram1006_left.bind (run row27686Orientation.signs 14 0x98a084a0a98380739871a940974084a787a3a073a341403143717031) = box27686_16_gram1007_run0 :=
  box27686_16_gram1007_run0_eq

private def box27686_16_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1007_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram1007_left : Option (Grid 12) := box27686_16_gram1007_leftRows.map Grid.ofRows
private theorem box27686_16_gram1007_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1007_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram1007_left := by decide +kernel

private def box27686_16_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1007_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram1007_right : Option (Grid 12) := box27686_16_gram1007_rightRows.map Grid.ofRows
private theorem box27686_16_gram1007_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1007_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram1007_right := by decide +kernel

private def box27686_16_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1007_left.bind (run row27686Orientation.signs 10 0xa083a34180a4a08484938073a471847143717031))).map Grid.toRows)
private def box27686_16_gram1008_run0 : Option (Grid 12) := box27686_16_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1008_run0_eq : (box27686_16_gram1007_left.bind (run row27686Orientation.signs 10 0xa083a34180a4a08484938073a471847143717031)) = box27686_16_gram1008_run0 := by decide +kernel

private theorem box27686_16_gram1008_run : box27686_16_gram1007_left.bind (run row27686Orientation.signs 10 0xa083a34180a4a08484938073a471847143717031) = box27686_16_gram1008_run0 :=
  box27686_16_gram1008_run0_eq

def box27686_16_gram1008 : Tree 12 := .close 10 0xa083a34180a4a08484938073a471847143717031
private theorem box27686_16_gram1008_checked : box27686_16_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1007_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1008_run (by decide +kernel)

private def box27686_16_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1007_right.bind (run row27686Orientation.signs 20 0x10a550a4a194a094917497a3a493a98391739073a34154314031974097a3a983a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1009_run0 : Option (Grid 12) := box27686_16_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1009_run0_eq : (box27686_16_gram1007_right.bind (run row27686Orientation.signs 20 0x10a550a4a194a094917497a3a493a98391739073a34154314031974097a3a983a471a37143717031)) = box27686_16_gram1009_run0 := by decide +kernel

private theorem box27686_16_gram1009_run : box27686_16_gram1007_right.bind (run row27686Orientation.signs 20 0x10a550a4a194a094917497a3a493a98391739073a34154314031974097a3a983a471a37143717031) = box27686_16_gram1009_run0 :=
  box27686_16_gram1009_run0_eq

def box27686_16_gram1009 : Tree 12 := .close 20 0x10a550a4a194a094917497a3a493a98391739073a34154314031974097a3a983a471a37143717031
private theorem box27686_16_gram1009_checked : box27686_16_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1007_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1009_run (by decide +kernel)

def box27686_16_gram1007 : Tree 12 := .split 14 0x98a084a0a98380739871a940974084a787a3a073a341403143717031 1 7 (-103035995500933) box27686_16_gram1008 box27686_16_gram1009
private theorem box27686_16_gram1007_checked : box27686_16_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1006_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1007_run box27686_16_gram1007_left_eq box27686_16_gram1007_right_eq box27686_16_gram1008_checked box27686_16_gram1009_checked

private def box27686_16_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1006_right.bind (run row27686Orientation.signs 3 0x403187a34371))).map Grid.toRows)
private def box27686_16_gram1010_run0 : Option (Grid 12) := box27686_16_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1010_run0_eq : (box27686_16_gram1006_right.bind (run row27686Orientation.signs 3 0x403187a34371)) = box27686_16_gram1010_run0 := by decide +kernel

private theorem box27686_16_gram1010_run : box27686_16_gram1006_right.bind (run row27686Orientation.signs 3 0x403187a34371) = box27686_16_gram1010_run0 :=
  box27686_16_gram1010_run0_eq

private def box27686_16_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1010_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram1010_left : Option (Grid 12) := box27686_16_gram1010_leftRows.map Grid.ofRows
private theorem box27686_16_gram1010_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1010_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram1010_left := by decide +kernel

private def box27686_16_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1010_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram1010_right : Option (Grid 12) := box27686_16_gram1010_rightRows.map Grid.ofRows
private theorem box27686_16_gram1010_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1010_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram1010_right := by decide +kernel

private def box27686_16_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1010_left.bind (run row27686Orientation.signs 22 0xa094a493a9839841a34184a0a940984084a7a37584939173a0738073914375a1a47153714371873175317031))).map Grid.toRows)
private def box27686_16_gram1011_run0 : Option (Grid 12) := box27686_16_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1011_run0_eq : (box27686_16_gram1010_left.bind (run row27686Orientation.signs 22 0xa094a493a9839841a34184a0a940984084a7a37584939173a0738073914375a1a47153714371873175317031)) = box27686_16_gram1011_run0 := by decide +kernel

private theorem box27686_16_gram1011_run : box27686_16_gram1010_left.bind (run row27686Orientation.signs 22 0xa094a493a9839841a34184a0a940984084a7a37584939173a0738073914375a1a47153714371873175317031) = box27686_16_gram1011_run0 :=
  box27686_16_gram1011_run0_eq

def box27686_16_gram1011 : Tree 12 := .close 22 0xa094a493a9839841a34184a0a940984084a7a37584939173a0738073914375a1a47153714371873175317031
private theorem box27686_16_gram1011_checked : box27686_16_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1010_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1011_run (by decide +kernel)

private def box27686_16_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1010_right.bind (run row27686Orientation.signs 26 0x91a4a194917497a3a98398739173a341a490a94097a387a38793a983a0739871a3414031a940974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1012_run0 : Option (Grid 12) := box27686_16_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1012_run0_eq : (box27686_16_gram1010_right.bind (run row27686Orientation.signs 26 0x91a4a194917497a3a98398739173a341a490a94097a387a38793a983a0739871a3414031a940974087a39143a471a37143717031)) = box27686_16_gram1012_run0 := by decide +kernel

private theorem box27686_16_gram1012_run : box27686_16_gram1010_right.bind (run row27686Orientation.signs 26 0x91a4a194917497a3a98398739173a341a490a94097a387a38793a983a0739871a3414031a940974087a39143a471a37143717031) = box27686_16_gram1012_run0 :=
  box27686_16_gram1012_run0_eq

def box27686_16_gram1012 : Tree 12 := .close 26 0x91a4a194917497a3a98398739173a341a490a94097a387a38793a983a0739871a3414031a940974087a39143a471a37143717031
private theorem box27686_16_gram1012_checked : box27686_16_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1010_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1012_run (by decide +kernel)

def box27686_16_gram1010 : Tree 12 := .split 3 0x403187a34371 1 7 (-103035995500933) box27686_16_gram1011 box27686_16_gram1012
private theorem box27686_16_gram1010_checked : box27686_16_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1006_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1010_run box27686_16_gram1010_left_eq box27686_16_gram1010_right_eq box27686_16_gram1011_checked box27686_16_gram1012_checked

def box27686_16_gram1006 : Tree 12 := .split 3 0xa341a471a051 3 7 (51741067376034) box27686_16_gram1007 box27686_16_gram1010
private theorem box27686_16_gram1006_checked : box27686_16_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1005_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1006_run box27686_16_gram1006_left_eq box27686_16_gram1006_right_eq box27686_16_gram1007_checked box27686_16_gram1010_checked

private def box27686_16_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1005_right.bind (run row27686Orientation.signs 5 0xa34161a575a1a471a051))).map Grid.toRows)
private def box27686_16_gram1013_run0 : Option (Grid 12) := box27686_16_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1013_run0_eq : (box27686_16_gram1005_right.bind (run row27686Orientation.signs 5 0xa34161a575a1a471a051)) = box27686_16_gram1013_run0 := by decide +kernel

private theorem box27686_16_gram1013_run : box27686_16_gram1005_right.bind (run row27686Orientation.signs 5 0xa34161a575a1a471a051) = box27686_16_gram1013_run0 :=
  box27686_16_gram1013_run0_eq

private def box27686_16_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1013_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1013_left : Option (Grid 12) := box27686_16_gram1013_leftRows.map Grid.ofRows
private theorem box27686_16_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1013_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1013_left := by decide +kernel

private def box27686_16_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1013_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1013_right : Option (Grid 12) := box27686_16_gram1013_rightRows.map Grid.ofRows
private theorem box27686_16_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1013_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1013_right := by decide +kernel

private def box27686_16_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1013_left.bind (run row27686Orientation.signs 24 0x84a787938493984084a78793a273984084939840974084a798a387a384938073a34140313270a94087a3a07343717031))).map Grid.toRows)
private def box27686_16_gram1014_run0 : Option (Grid 12) := box27686_16_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1014_run0_eq : (box27686_16_gram1013_left.bind (run row27686Orientation.signs 24 0x84a787938493984084a78793a273984084939840974084a798a387a384938073a34140313270a94087a3a07343717031)) = box27686_16_gram1014_run0 := by decide +kernel

private theorem box27686_16_gram1014_run : box27686_16_gram1013_left.bind (run row27686Orientation.signs 24 0x84a787938493984084a78793a273984084939840974084a798a387a384938073a34140313270a94087a3a07343717031) = box27686_16_gram1014_run0 :=
  box27686_16_gram1014_run0_eq

private def box27686_16_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1014_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1014_left : Option (Grid 12) := box27686_16_gram1014_leftRows.map Grid.ofRows
private theorem box27686_16_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1014_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1014_left := by decide +kernel

private def box27686_16_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1014_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1014_right : Option (Grid 12) := box27686_16_gram1014_rightRows.map Grid.ofRows
private theorem box27686_16_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1014_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1014_right := by decide +kernel

private def box27686_16_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1014_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a390a3a3414031a490a940b39843a790a39873a27332a0a490a940974087a390a3a983a073a341a940984084a787a387938493a073807375a1a471a051a3419840))).map Grid.toRows)
private def box27686_16_gram1015_run0 : Option (Grid 12) := box27686_16_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1015_run0_eq : (box27686_16_gram1014_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a390a3a3414031a490a940b39843a790a39873a27332a0a490a940974087a390a3a983a073a341a940984084a787a387938493a073807375a1a471a051a3419840)) = box27686_16_gram1015_run0 := by decide +kernel

private def box27686_16_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1015_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a3))).map Grid.toRows)
private def box27686_16_gram1015_run32 : Option (Grid 12) := box27686_16_gram1015_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1015_run32_eq : (box27686_16_gram1015_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a3)) = box27686_16_gram1015_run32 := by decide +kernel

private def box27686_16_gram1015_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1015_run32.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a2735273ba81b7818741))).map Grid.toRows)
private def box27686_16_gram1015_run64 : Option (Grid 12) := box27686_16_gram1015_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1015_run64_eq : (box27686_16_gram1015_run32.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a2735273ba81b7818741)) = box27686_16_gram1015_run64 := by decide +kernel

private theorem box27686_16_gram1015_run : box27686_16_gram1014_left.bind (run row27686Orientation.signs 72 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a390a3a3414031a490a940b39843a790a39873a27332a0a490a940974087a390a3a983a073a341a940984084a787a387938493a073807375a1a471a051a3419840) = box27686_16_gram1015_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a390a3a3414031a490a940b39843a790a39873a27332a0a490a940974087a390a3a983a073a341a940984084a787a387938493a073807375a1a471a051a3419840 box27686_16_gram1015_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a3 box27686_16_gram1015_run32_eq (box27686_16_gram1015_run64_eq))

def box27686_16_gram1015 : Tree 12 := .close 72 0x52b6b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19884a743a7917498a375a390a3b793b1938193a98397839873a273917380735371a34132a0a490a9409740b3a943a7917497a387a390a3a3414031a490a940b39843a790a39873a27332a0a490a940974087a390a3a983a073a341a940984084a787a387938493a073807375a1a471a051a3419840
private theorem box27686_16_gram1015_checked : box27686_16_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1014_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1015_run (by decide +kernel)

private def box27686_16_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1014_right.bind (run row27686Orientation.signs 32 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a62132a0a94097408793a2732173403132a0974043a7a273a341403132a0984084a743a761a5a67587a375a380a370a387938493a273a073a471a051a34132a09840))).map Grid.toRows)
private def box27686_16_gram1016_run0 : Option (Grid 12) := box27686_16_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1016_run0_eq : (box27686_16_gram1014_right.bind (run row27686Orientation.signs 32 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a62132a0a94097408793a2732173403132a0974043a7a273a341403132a0984084a743a761a5a67587a375a380a370a387938493a273a073a471a051a34132a09840)) = box27686_16_gram1016_run0 := by decide +kernel

private def box27686_16_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1016_run0.bind (run row27686Orientation.signs 32 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a621))).map Grid.toRows)
private def box27686_16_gram1016_run32 : Option (Grid 12) := box27686_16_gram1016_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1016_run32_eq : (box27686_16_gram1016_run0.bind (run row27686Orientation.signs 32 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a621)) = box27686_16_gram1016_run32 := by decide +kernel

private def box27686_16_gram1016_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1016_run32.bind (run row27686Orientation.signs 10 0x98b696838621632186b996b898b661a596738273))).map Grid.toRows)
private def box27686_16_gram1016_run64 : Option (Grid 12) := box27686_16_gram1016_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1016_run64_eq : (box27686_16_gram1016_run32.bind (run row27686Orientation.signs 10 0x98b696838621632186b996b898b661a596738273)) = box27686_16_gram1016_run64 := by decide +kernel

private theorem box27686_16_gram1016_run : box27686_16_gram1014_right.bind (run row27686Orientation.signs 74 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a62132a0a94097408793a2732173403132a0974043a7a273a341403132a0984084a743a761a5a67587a375a380a370a387938493a273a073a471a051a34132a09840) = box27686_16_gram1016_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a62132a0a94097408793a2732173403132a0974043a7a273a341403132a0984084a743a761a5a67587a375a380a370a387938493a273a073a471a051a34132a09840 box27686_16_gram1016_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a621 box27686_16_gram1016_run32_eq (box27686_16_gram1016_run64_eq))

def box27686_16_gram1016 : Tree 12 := .close 74 0x98b696838621632186b996b898b661a59673827321739671a62186217621632132a086b961a59671a651a621762191a561a59573a2738273217376a25371a62132a061a5a67575a39873a273217363725371a62132a0a94097408793a2732173403132a0974043a7a273a341403132a0984084a743a761a5a67587a375a380a370a387938493a273a073a471a051a34132a09840
private theorem box27686_16_gram1016_checked : box27686_16_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1014_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1016_run (by decide +kernel)

def box27686_16_gram1014 : Tree 12 := .split 24 0x84a787938493984084a78793a273984084939840974084a798a387a384938073a34140313270a94087a3a07343717031 1 10 (149210258988269) box27686_16_gram1015 box27686_16_gram1016
private theorem box27686_16_gram1014_checked : box27686_16_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1013_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1014_run box27686_16_gram1014_left_eq box27686_16_gram1014_right_eq box27686_16_gram1015_checked box27686_16_gram1016_checked

private def box27686_16_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1013_right.bind (run row27686Orientation.signs 22 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273917380735431327087a3a07353714371327175317031))).map Grid.toRows)
private def box27686_16_gram1017_run0 : Option (Grid 12) := box27686_16_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1017_run0_eq : (box27686_16_gram1013_right.bind (run row27686Orientation.signs 22 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273917380735431327087a3a07353714371327175317031)) = box27686_16_gram1017_run0 := by decide +kernel

private theorem box27686_16_gram1017_run : box27686_16_gram1013_right.bind (run row27686Orientation.signs 22 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273917380735431327087a3a07353714371327175317031) = box27686_16_gram1017_run0 :=
  box27686_16_gram1017_run0_eq

private def box27686_16_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1017_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1017_left : Option (Grid 12) := box27686_16_gram1017_leftRows.map Grid.ofRows
private theorem box27686_16_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1017_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1017_left := by decide +kernel

private def box27686_16_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1017_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1017_right : Option (Grid 12) := box27686_16_gram1017_rightRows.map Grid.ofRows
private theorem box27686_16_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1017_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1017_right := by decide +kernel

private def box27686_16_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1017_left.bind (run row27686Orientation.signs 32 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0a490a9409740954090a370a3a983a273a341403198a032a0a94098408493a273927353714351a341403184a032a0984084a78493a27375a154a1a471a05132a0))).map Grid.toRows)
private def box27686_16_gram1018_run0 : Option (Grid 12) := box27686_16_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1018_run0_eq : (box27686_16_gram1017_left.bind (run row27686Orientation.signs 32 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0a490a9409740954090a370a3a983a273a341403198a032a0a94098408493a273927353714351a341403184a032a0984084a78493a27375a154a1a471a05132a0)) = box27686_16_gram1018_run0 := by decide +kernel

private def box27686_16_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1018_run0.bind (run row27686Orientation.signs 32 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0))).map Grid.toRows)
private def box27686_16_gram1018_run32 : Option (Grid 12) := box27686_16_gram1018_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1018_run32_eq : (box27686_16_gram1018_run0.bind (run row27686Orientation.signs 32 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0)) = box27686_16_gram1018_run32 := by decide +kernel

private def box27686_16_gram1018_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1018_run32.bind (run row27686Orientation.signs 20 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a9409740))).map Grid.toRows)
private def box27686_16_gram1018_run64 : Option (Grid 12) := box27686_16_gram1018_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1018_run64_eq : (box27686_16_gram1018_run32.bind (run row27686Orientation.signs 20 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a9409740)) = box27686_16_gram1018_run64 := by decide +kernel

private theorem box27686_16_gram1018_run : box27686_16_gram1017_left.bind (run row27686Orientation.signs 84 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0a490a9409740954090a370a3a983a273a341403198a032a0a94098408493a273927353714351a341403184a032a0984084a78493a27375a154a1a471a05132a0) = box27686_16_gram1018_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0a490a9409740954090a370a3a983a273a341403198a032a0a94098408493a273927353714351a341403184a032a0984084a78493a27375a154a1a471a05132a0 box27686_16_gram1018_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0 box27686_16_gram1018_run32_eq (box27686_16_gram1018_run64_eq))

def box27686_16_gram1018 : Tree 12 := .close 84 0x98b696a5a621862186b996b861a598a395a3a98396728271a341a621862198a092a082a0a940974080a943a782a761a590a387938193a98398739573a273917321738073a341a62132a0a490a94091a597a387a395a390a3a983a2732173a07376536372a34132a0a490a9409740954090a370a3a983a273a341403198a032a0a94098408493a273927353714351a341403184a032a0984084a78493a27375a154a1a471a05132a0
private theorem box27686_16_gram1018_checked : box27686_16_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1017_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1018_run (by decide +kernel)

private def box27686_16_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1017_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a37587a375a390a38493a983a2732173a0735371a4514351a3415431403132a0a940984084a743a761a5a675a375437587a38493a27375a154a1a471a051a34132a0))).map Grid.toRows)
private def box27686_16_gram1019_run0 : Option (Grid 12) := box27686_16_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1019_run0_eq : (box27686_16_gram1017_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a37587a375a390a38493a983a2732173a0735371a4514351a3415431403132a0a940984084a743a761a5a675a375437587a38493a27375a154a1a471a051a34132a0)) = box27686_16_gram1019_run0 := by decide +kernel

private def box27686_16_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1019_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a375))).map Grid.toRows)
private def box27686_16_gram1019_run32 : Option (Grid 12) := box27686_16_gram1019_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1019_run32_eq : (box27686_16_gram1019_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a375)) = box27686_16_gram1019_run32 := by decide +kernel

private def box27686_16_gram1019_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1019_run32.bind (run row27686Orientation.signs 22 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a27321738073))).map Grid.toRows)
private def box27686_16_gram1019_run64 : Option (Grid 12) := box27686_16_gram1019_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1019_run64_eq : (box27686_16_gram1019_run32.bind (run row27686Orientation.signs 22 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a27321738073)) = box27686_16_gram1019_run64 := by decide +kernel

private theorem box27686_16_gram1019_run : box27686_16_gram1017_right.bind (run row27686Orientation.signs 86 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a37587a375a390a38493a983a2732173a0735371a4514351a3415431403132a0a940984084a743a761a5a675a375437587a38493a27375a154a1a471a051a34132a0) = box27686_16_gram1019_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a37587a375a390a38493a983a2732173a0735371a4514351a3415431403132a0a940984084a743a761a5a675a375437587a38493a27375a154a1a471a051a34132a0 box27686_16_gram1019_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a375 box27686_16_gram1019_run32_eq (box27686_16_gram1019_run64_eq))

def box27686_16_gram1019 : Tree 12 := .close 86 0xa283a2738273a382826182a032a086b996a561a5a675a37587a395a375a38193a98398739573a273217380735371a62132a0a940974091a561a5a675a37587a395a375a390a370a3a9839573a2732173a0735371a451a34154314031a62132a0a9409840974084a743a7a37587a375a390a38493a983a2732173a0735371a4514351a3415431403132a0a940984084a743a761a5a675a375437587a38493a27375a154a1a471a051a34132a0
private theorem box27686_16_gram1019_checked : box27686_16_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1017_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1019_run (by decide +kernel)

def box27686_16_gram1017 : Tree 12 := .split 22 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273917380735431327087a3a07353714371327175317031 1 10 (149210258988269) box27686_16_gram1018 box27686_16_gram1019
private theorem box27686_16_gram1017_checked : box27686_16_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1013_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1017_run box27686_16_gram1017_left_eq box27686_16_gram1017_right_eq box27686_16_gram1018_checked box27686_16_gram1019_checked

def box27686_16_gram1013 : Tree 12 := .split 5 0xa34161a575a1a471a051 3 7 (51741067376034) box27686_16_gram1014 box27686_16_gram1017
private theorem box27686_16_gram1013_checked : box27686_16_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1005_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1013_run box27686_16_gram1013_left_eq box27686_16_gram1013_right_eq box27686_16_gram1014_checked box27686_16_gram1017_checked

def box27686_16_gram1005 : Tree 12 := .split 12 0x43714351a941974195419173507375a1a471547163717031 1 10 (137666693116435) box27686_16_gram1006 box27686_16_gram1013
theorem box27686_16_gram1005_checked : box27686_16_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1004_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1005_run box27686_16_gram1005_left_eq box27686_16_gram1005_right_eq box27686_16_gram1006_checked box27686_16_gram1013_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
