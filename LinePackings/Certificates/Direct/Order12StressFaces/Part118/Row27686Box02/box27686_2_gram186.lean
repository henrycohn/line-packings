module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram185_left.bind (run row27686Orientation.signs 4 0x3270437575a37031))).map Grid.toRows)
private def box27686_2_gram186_run0 : Option (Grid 12) := box27686_2_gram186_run0Rows.map Grid.ofRows
private theorem box27686_2_gram186_run0_eq : (box27686_2_gram185_left.bind (run row27686Orientation.signs 4 0x3270437575a37031)) = box27686_2_gram186_run0 := by decide +kernel

private theorem box27686_2_gram186_run : box27686_2_gram185_left.bind (run row27686Orientation.signs 4 0x3270437575a37031) = box27686_2_gram186_run0 :=
  box27686_2_gram186_run0_eq

private def box27686_2_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram186_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram186_left : Option (Grid 12) := box27686_2_gram186_leftRows.map Grid.ofRows
private theorem box27686_2_gram186_left_eq : splitChild? row27686Orientation.signs box27686_2_gram186_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram186_left := by decide +kernel

private def box27686_2_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram186_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram186_right : Option (Grid 12) := box27686_2_gram186_rightRows.map Grid.ofRows
private theorem box27686_2_gram186_right_eq : splitChild? row27686Orientation.signs box27686_2_gram186_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram186_right := by decide +kernel

private def box27686_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram186_left.bind (run row27686Orientation.signs 13 0x8741974091402130849397419831403132709143437173417031))).map Grid.toRows)
private def box27686_2_gram187_run0 : Option (Grid 12) := box27686_2_gram187_run0Rows.map Grid.ofRows
private theorem box27686_2_gram187_run0_eq : (box27686_2_gram186_left.bind (run row27686Orientation.signs 13 0x8741974091402130849397419831403132709143437173417031)) = box27686_2_gram187_run0 := by decide +kernel

private theorem box27686_2_gram187_run : box27686_2_gram186_left.bind (run row27686Orientation.signs 13 0x8741974091402130849397419831403132709143437173417031) = box27686_2_gram187_run0 :=
  box27686_2_gram187_run0_eq

private def box27686_2_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram187_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram187_left : Option (Grid 12) := box27686_2_gram187_leftRows.map Grid.ofRows
private theorem box27686_2_gram187_left_eq : splitChild? row27686Orientation.signs box27686_2_gram187_run0 0 0 1 10 (133219048460435) false = box27686_2_gram187_left := by decide +kernel

private def box27686_2_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram187_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram187_right : Option (Grid 12) := box27686_2_gram187_rightRows.map Grid.ofRows
private theorem box27686_2_gram187_right_eq : splitChild? row27686Orientation.signs box27686_2_gram187_run0 0 0 1 10 (133219048460435) true = box27686_2_gram187_right := by decide +kernel

private def box27686_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram187_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7813270b7a873a8b398b1988793987387a1ba81974073a8b19887939873917381737031974073a8b19387417031b3988493987398409783807387a18471537187a375a3a34175a1a471a371))).map Grid.toRows)
private def box27686_2_gram188_run0 : Option (Grid 12) := box27686_2_gram188_run0Rows.map Grid.ofRows
private theorem box27686_2_gram188_run0_eq : (box27686_2_gram187_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7813270b7a873a8b398b1988793987387a1ba81974073a8b19887939873917381737031974073a8b19387417031b3988493987398409783807387a18471537187a375a3a34175a1a471a371)) = box27686_2_gram188_run0 := by decide +kernel

private def box27686_2_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram188_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b2735273b7813270b7a873a8b398b198))).map Grid.toRows)
private def box27686_2_gram188_run32 : Option (Grid 12) := box27686_2_gram188_run32Rows.map Grid.ofRows
private theorem box27686_2_gram188_run32_eq : (box27686_2_gram188_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b2735273b7813270b7a873a8b398b198)) = box27686_2_gram188_run32 := by decide +kernel

private theorem box27686_2_gram188_run : box27686_2_gram187_left.bind (run row27686Orientation.signs 43 0x52b6b265b573b2735273b7813270b7a873a8b398b1988793987387a1ba81974073a8b19887939873917381737031974073a8b19387417031b3988493987398409783807387a18471537187a375a3a34175a1a471a371) = box27686_2_gram188_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b265b573b2735273b7813270b7a873a8b398b1988793987387a1ba81974073a8b19887939873917381737031974073a8b19387417031b3988493987398409783807387a18471537187a375a3a34175a1a471a371 box27686_2_gram188_run0_eq (box27686_2_gram188_run32_eq)

def box27686_2_gram188 : Tree 12 := .close 43 0x52b6b265b573b2735273b7813270b7a873a8b398b1988793987387a1ba81974073a8b19887939873917381737031974073a8b19387417031b3988493987398409783807387a18471537187a375a3a34175a1a471a371
private theorem box27686_2_gram188_checked : box27686_2_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram188_run (by decide +kernel)

private def box27686_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram187_right.bind (run row27686Orientation.signs 12 0x9840849398408493984080a38471a04187a375a1a471a371))).map Grid.toRows)
private def box27686_2_gram189_run0 : Option (Grid 12) := box27686_2_gram189_run0Rows.map Grid.ofRows
private theorem box27686_2_gram189_run0_eq : (box27686_2_gram187_right.bind (run row27686Orientation.signs 12 0x9840849398408493984080a38471a04187a375a1a471a371)) = box27686_2_gram189_run0 := by decide +kernel

private theorem box27686_2_gram189_run : box27686_2_gram187_right.bind (run row27686Orientation.signs 12 0x9840849398408493984080a38471a04187a375a1a471a371) = box27686_2_gram189_run0 :=
  box27686_2_gram189_run0_eq

private def box27686_2_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram189_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram189_left : Option (Grid 12) := box27686_2_gram189_leftRows.map Grid.ofRows
private theorem box27686_2_gram189_left_eq : splitChild? row27686Orientation.signs box27686_2_gram189_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram189_left := by decide +kernel

private def box27686_2_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram189_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram189_right : Option (Grid 12) := box27686_2_gram189_rightRows.map Grid.ofRows
private theorem box27686_2_gram189_right_eq : splitChild? row27686Orientation.signs box27686_2_gram189_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram189_right := by decide +kernel

private def box27686_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram189_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a27352733270b398b794b78398737031974087a3a3718741734197317031))).map Grid.toRows)
private def box27686_2_gram190_run0 : Option (Grid 12) := box27686_2_gram190_run0Rows.map Grid.ofRows
private theorem box27686_2_gram190_run0_eq : (box27686_2_gram189_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a27352733270b398b794b78398737031974087a3a3718741734197317031)) = box27686_2_gram190_run0 := by decide +kernel

private theorem box27686_2_gram190_run : box27686_2_gram189_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a27352733270b398b794b78398737031974087a3a3718741734197317031) = box27686_2_gram190_run0 :=
  box27686_2_gram190_run0_eq

def box27686_2_gram190 : Tree 12 := .close 18 0x52b6b2a3b573a27352733270b398b794b78398737031974087a3a3718741734197317031
private theorem box27686_2_gram190_checked : box27686_2_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram189_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram190_run (by decide +kernel)

private def box27686_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram189_right.bind (run row27686Orientation.signs 32 0x705275325021213052b6b2a3b573a2735273217350413210b398b794b783987321735471874170313270974021303210b39887a384939873217375a1a371537143718741734197317031))).map Grid.toRows)
private def box27686_2_gram191_run0 : Option (Grid 12) := box27686_2_gram191_run0Rows.map Grid.ofRows
private theorem box27686_2_gram191_run0_eq : (box27686_2_gram189_right.bind (run row27686Orientation.signs 32 0x705275325021213052b6b2a3b573a2735273217350413210b398b794b783987321735471874170313270974021303210b39887a384939873217375a1a371537143718741734197317031)) = box27686_2_gram191_run0 := by decide +kernel

private def box27686_2_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram191_run0.bind (run row27686Orientation.signs 5 0x705275325021213052b6))).map Grid.toRows)
private def box27686_2_gram191_run32 : Option (Grid 12) := box27686_2_gram191_run32Rows.map Grid.ofRows
private theorem box27686_2_gram191_run32_eq : (box27686_2_gram191_run0.bind (run row27686Orientation.signs 5 0x705275325021213052b6)) = box27686_2_gram191_run32 := by decide +kernel

private theorem box27686_2_gram191_run : box27686_2_gram189_right.bind (run row27686Orientation.signs 37 0x705275325021213052b6b2a3b573a2735273217350413210b398b794b783987321735471874170313270974021303210b39887a384939873217375a1a371537143718741734197317031) = box27686_2_gram191_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x705275325021213052b6b2a3b573a2735273217350413210b398b794b783987321735471874170313270974021303210b39887a384939873217375a1a371537143718741734197317031 box27686_2_gram191_run0_eq (box27686_2_gram191_run32_eq)

def box27686_2_gram191 : Tree 12 := .close 37 0x705275325021213052b6b2a3b573a2735273217350413210b398b794b783987321735471874170313270974021303210b39887a384939873217375a1a371537143718741734197317031
private theorem box27686_2_gram191_checked : box27686_2_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram189_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram191_run (by decide +kernel)

def box27686_2_gram189 : Tree 12 := .split 12 0x9840849398408493984080a38471a04187a375a1a471a371 1 7 (-97657554191197) box27686_2_gram190 box27686_2_gram191
private theorem box27686_2_gram189_checked : box27686_2_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram187_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram189_run box27686_2_gram189_left_eq box27686_2_gram189_right_eq box27686_2_gram190_checked box27686_2_gram191_checked

def box27686_2_gram187 : Tree 12 := .split 13 0x8741974091402130849397419831403132709143437173417031 1 10 (133219048460435) box27686_2_gram188 box27686_2_gram189
private theorem box27686_2_gram187_checked : box27686_2_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram187_run box27686_2_gram187_left_eq box27686_2_gram187_right_eq box27686_2_gram188_checked box27686_2_gram189_checked

private def box27686_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram186_right.bind (run row27686Orientation.signs 32 0x21732130321021732130321021732130321021732130321021739741983197319140213032102173537140312130a97487a3914375a1a471a371437173419731))).map Grid.toRows)
private def box27686_2_gram192_run0 : Option (Grid 12) := box27686_2_gram192_run0Rows.map Grid.ofRows
private theorem box27686_2_gram192_run0_eq : (box27686_2_gram186_right.bind (run row27686Orientation.signs 32 0x21732130321021732130321021732130321021732130321021739741983197319140213032102173537140312130a97487a3914375a1a471a371437173419731)) = box27686_2_gram192_run0 := by decide +kernel

private theorem box27686_2_gram192_run : box27686_2_gram186_right.bind (run row27686Orientation.signs 32 0x21732130321021732130321021732130321021732130321021739741983197319140213032102173537140312130a97487a3914375a1a471a371437173419731) = box27686_2_gram192_run0 :=
  box27686_2_gram192_run0_eq

private def box27686_2_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram192_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram192_left : Option (Grid 12) := box27686_2_gram192_leftRows.map Grid.ofRows
private theorem box27686_2_gram192_left_eq : splitChild? row27686Orientation.signs box27686_2_gram192_run0 0 0 1 10 (133219048460435) false = box27686_2_gram192_left := by decide +kernel

private def box27686_2_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram192_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram192_right : Option (Grid 12) := box27686_2_gram192_rightRows.map Grid.ofRows
private theorem box27686_2_gram192_right_eq : splitChild? row27686Orientation.signs box27686_2_gram192_run0 0 0 1 10 (133219048460435) true = box27686_2_gram192_right := by decide +kernel

private def box27686_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram192_left.bind (run row27686Orientation.signs 14 0x61a5a62161a5a62163203210a273615260525021527387a175a1a471))).map Grid.toRows)
private def box27686_2_gram193_run0 : Option (Grid 12) := box27686_2_gram193_run0Rows.map Grid.ofRows
private theorem box27686_2_gram193_run0_eq : (box27686_2_gram192_left.bind (run row27686Orientation.signs 14 0x61a5a62161a5a62163203210a273615260525021527387a175a1a471)) = box27686_2_gram193_run0 := by decide +kernel

private theorem box27686_2_gram193_run : box27686_2_gram192_left.bind (run row27686Orientation.signs 14 0x61a5a62161a5a62163203210a273615260525021527387a175a1a471) = box27686_2_gram193_run0 :=
  box27686_2_gram193_run0_eq

private def box27686_2_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram193_run0 0 0 3 7 (-25879555490225) false).map Grid.toRows)
private def box27686_2_gram193_left : Option (Grid 12) := box27686_2_gram193_leftRows.map Grid.ofRows
private theorem box27686_2_gram193_left_eq : splitChild? row27686Orientation.signs box27686_2_gram193_run0 0 0 3 7 (-25879555490225) false = box27686_2_gram193_left := by decide +kernel

private def box27686_2_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram193_run0 0 0 3 7 (-25879555490225) true).map Grid.toRows)
private def box27686_2_gram193_right : Option (Grid 12) := box27686_2_gram193_rightRows.map Grid.ofRows
private theorem box27686_2_gram193_right_eq : splitChild? row27686Orientation.signs box27686_2_gram193_run0 0 0 3 7 (-25879555490225) true = box27686_2_gram193_right := by decide +kernel

private def box27686_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram193_left.bind (run row27686Orientation.signs 5 0x90749743703243719731))).map Grid.toRows)
private def box27686_2_gram194_run0 : Option (Grid 12) := box27686_2_gram194_run0Rows.map Grid.ofRows
private theorem box27686_2_gram194_run0_eq : (box27686_2_gram193_left.bind (run row27686Orientation.signs 5 0x90749743703243719731)) = box27686_2_gram194_run0 := by decide +kernel

private theorem box27686_2_gram194_run : box27686_2_gram193_left.bind (run row27686Orientation.signs 5 0x90749743703243719731) = box27686_2_gram194_run0 :=
  box27686_2_gram194_run0_eq

def box27686_2_gram194 : Tree 12 := .close 5 0x90749743703243719731
private theorem box27686_2_gram194_checked : box27686_2_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram194_run (by decide +kernel)

private def box27686_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram193_right.bind (run row27686Orientation.signs 32 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621862176216321a021602198402130321061a58493a27382732173a073807376a2763284327032547153714231a62163212130321075a3a27382732173a3717031))).map Grid.toRows)
private def box27686_2_gram195_run0 : Option (Grid 12) := box27686_2_gram195_run0Rows.map Grid.ofRows
private theorem box27686_2_gram195_run0_eq : (box27686_2_gram193_right.bind (run row27686Orientation.signs 32 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621862176216321a021602198402130321061a58493a27382732173a073807376a2763284327032547153714231a62163212130321075a3a27382732173a3717031)) = box27686_2_gram195_run0 := by decide +kernel

private def box27686_2_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram195_run0.bind (run row27686Orientation.signs 32 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621))).map Grid.toRows)
private def box27686_2_gram195_run32 : Option (Grid 12) := box27686_2_gram195_run32Rows.map Grid.ofRows
private theorem box27686_2_gram195_run32_eq : (box27686_2_gram195_run0.bind (run row27686Orientation.signs 32 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621)) = box27686_2_gram195_run32 := by decide +kernel

private def box27686_2_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram195_run32.bind (run row27686Orientation.signs 1 0x9176))).map Grid.toRows)
private def box27686_2_gram195_run64 : Option (Grid 12) := box27686_2_gram195_run64Rows.map Grid.ofRows
private theorem box27686_2_gram195_run64_eq : (box27686_2_gram195_run32.bind (run row27686Orientation.signs 1 0x9176)) = box27686_2_gram195_run64 := by decide +kernel

private theorem box27686_2_gram195_run : box27686_2_gram193_right.bind (run row27686Orientation.signs 65 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621862176216321a021602198402130321061a58493a27382732173a073807376a2763284327032547153714231a62163212130321075a3a27382732173a3717031) = box27686_2_gram195_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621862176216321a021602198402130321061a58493a27382732173a073807376a2763284327032547153714231a62163212130321075a3a27382732173a3717031 box27686_2_gram195_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621 box27686_2_gram195_run32_eq (box27686_2_gram195_run64_eq))

def box27686_2_gram195 : Tree 12 := .close 65 0x917696a576a561a5a695a6757694a9749574a174917497a395a375a3a693a493a983a382647182616321a940961086b998b661a5a27382736472607276329671a621862176216321a021602198402130321061a58493a27382732173a073807376a2763284327032547153714231a62163212130321075a3a27382732173a3717031
private theorem box27686_2_gram195_checked : box27686_2_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram195_run (by decide +kernel)

def box27686_2_gram193 : Tree 12 := .split 14 0x61a5a62161a5a62163203210a273615260525021527387a175a1a471 3 7 (-25879555490225) box27686_2_gram194 box27686_2_gram195
private theorem box27686_2_gram193_checked : box27686_2_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram193_run box27686_2_gram193_left_eq box27686_2_gram193_right_eq box27686_2_gram194_checked box27686_2_gram195_checked

private def box27686_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram192_right.bind (run row27686Orientation.signs 32 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a9402130321061a5a27382732173a051504142315031a6212130321061a5a2732173a6536352547153712130321087a352732173637287a175a1a471a37121303210))).map Grid.toRows)
private def box27686_2_gram196_run0 : Option (Grid 12) := box27686_2_gram196_run0Rows.map Grid.ofRows
private theorem box27686_2_gram196_run0_eq : (box27686_2_gram192_right.bind (run row27686Orientation.signs 32 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a9402130321061a5a27382732173a051504142315031a6212130321061a5a2732173a6536352547153712130321087a352732173637287a175a1a471a37121303210)) = box27686_2_gram196_run0 := by decide +kernel

private def box27686_2_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram196_run0.bind (run row27686Orientation.signs 32 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a940))).map Grid.toRows)
private def box27686_2_gram196_run32 : Option (Grid 12) := box27686_2_gram196_run32Rows.map Grid.ofRows
private theorem box27686_2_gram196_run32_eq : (box27686_2_gram196_run0.bind (run row27686Orientation.signs 32 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a940)) = box27686_2_gram196_run32 := by decide +kernel

private def box27686_2_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram196_run32.bind (run row27686Orientation.signs 17 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9))).map Grid.toRows)
private def box27686_2_gram196_run64 : Option (Grid 12) := box27686_2_gram196_run64Rows.map Grid.ofRows
private theorem box27686_2_gram196_run64_eq : (box27686_2_gram196_run32.bind (run row27686Orientation.signs 17 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9)) = box27686_2_gram196_run64 := by decide +kernel

private theorem box27686_2_gram196_run : box27686_2_gram192_right.bind (run row27686Orientation.signs 81 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a9402130321061a5a27382732173a051504142315031a6212130321061a5a2732173a6536352547153712130321087a352732173637287a175a1a471a37121303210) = box27686_2_gram196_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a9402130321061a5a27382732173a051504142315031a6212130321061a5a2732173a6536352547153712130321087a352732173637287a175a1a471a37121303210 box27686_2_gram196_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a940 box27686_2_gram196_run32_eq (box27686_2_gram196_run64_eq))

def box27686_2_gram196 : Tree 12 := .close 81 0x769497a39673a9639763a653a3826472a63276328261763164316321961086b963b9b39898b661a5a693a983647286216321961086b998b661a5a693a98382618621961086b998b6827376328261862163216021961061a58261a62186216021a9402130321061a5a27382732173a051504142315031a6212130321061a5a2732173a6536352547153712130321087a352732173637287a175a1a471a37121303210
private theorem box27686_2_gram196_checked : box27686_2_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram192_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram196_run (by decide +kernel)

def box27686_2_gram192 : Tree 12 := .split 32 0x21732130321021732130321021732130321021732130321021739741983197319140213032102173537140312130a97487a3914375a1a471a371437173419731 1 10 (133219048460435) box27686_2_gram193 box27686_2_gram196
private theorem box27686_2_gram192_checked : box27686_2_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram192_run box27686_2_gram192_left_eq box27686_2_gram192_right_eq box27686_2_gram193_checked box27686_2_gram196_checked

def box27686_2_gram186 : Tree 12 := .split 4 0x3270437575a37031 1 7 (-85803722768117) box27686_2_gram187 box27686_2_gram192
theorem box27686_2_gram186_checked : box27686_2_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram186_run box27686_2_gram186_left_eq box27686_2_gram186_right_eq box27686_2_gram187_checked box27686_2_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
