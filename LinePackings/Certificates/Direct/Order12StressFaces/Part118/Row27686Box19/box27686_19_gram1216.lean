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
private def box27686_19_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1215_left.bind (run row27686Orientation.signs 17 0x84a798a397a387a381a3a9409230a0519541a3413270507375a1a471547143717031))).map Grid.toRows)
private def box27686_19_gram1216_run0 : Option (Grid 12) := box27686_19_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1216_run0_eq : (box27686_19_gram1215_left.bind (run row27686Orientation.signs 17 0x84a798a397a387a381a3a9409230a0519541a3413270507375a1a471547143717031)) = box27686_19_gram1216_run0 := by decide +kernel

private theorem box27686_19_gram1216_run : box27686_19_gram1215_left.bind (run row27686Orientation.signs 17 0x84a798a397a387a381a3a9409230a0519541a3413270507375a1a471547143717031) = box27686_19_gram1216_run0 :=
  box27686_19_gram1216_run0_eq

private def box27686_19_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1216_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram1216_left : Option (Grid 12) := box27686_19_gram1216_leftRows.map Grid.ofRows
private theorem box27686_19_gram1216_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1216_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1216_left := by decide +kernel

private def box27686_19_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1216_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram1216_right : Option (Grid 12) := box27686_19_gram1216_rightRows.map Grid.ofRows
private theorem box27686_19_gram1216_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1216_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1216_right := by decide +kernel

private def box27686_19_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1216_left.bind (run row27686Orientation.signs 6 0x9840849380738471403187a3))).map Grid.toRows)
private def box27686_19_gram1217_run0 : Option (Grid 12) := box27686_19_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1217_run0_eq : (box27686_19_gram1216_left.bind (run row27686Orientation.signs 6 0x9840849380738471403187a3)) = box27686_19_gram1217_run0 := by decide +kernel

private theorem box27686_19_gram1217_run : box27686_19_gram1216_left.bind (run row27686Orientation.signs 6 0x9840849380738471403187a3) = box27686_19_gram1217_run0 :=
  box27686_19_gram1217_run0_eq

private def box27686_19_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1217_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1217_left : Option (Grid 12) := box27686_19_gram1217_leftRows.map Grid.ofRows
private theorem box27686_19_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1217_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1217_left := by decide +kernel

private def box27686_19_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1217_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1217_right : Option (Grid 12) := box27686_19_gram1217_rightRows.map Grid.ofRows
private theorem box27686_19_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1217_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1217_right := by decide +kernel

private def box27686_19_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1217_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b7a8b375ba93b793b792a9b8b398b375b2659873b573b792ba32b2658793b573b79292a09740b265b57352739073a0515031b7a8ba83b783b39875a392a38793a97398735371974087a375a3a983a273a34140313270a471537143717031))).map Grid.toRows)
private def box27686_19_gram1218_run0 : Option (Grid 12) := box27686_19_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1218_run0_eq : (box27686_19_gram1217_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b7a8b375ba93b793b792a9b8b398b375b2659873b573b792ba32b2658793b573b79292a09740b265b57352739073a0515031b7a8ba83b783b39875a392a38793a97398735371974087a375a3a983a273a34140313270a471537143717031)) = box27686_19_gram1218_run0 := by decide +kernel

private def box27686_19_gram1218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1218_run0.bind (run row27686Orientation.signs 18 0x52b6b573b273b7a8b375ba93b793b792a9b8b398b375b2659873b573b792ba32b2658793))).map Grid.toRows)
private def box27686_19_gram1218_run32 : Option (Grid 12) := box27686_19_gram1218_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1218_run32_eq : (box27686_19_gram1218_run0.bind (run row27686Orientation.signs 18 0x52b6b573b273b7a8b375ba93b793b792a9b8b398b375b2659873b573b792ba32b2658793)) = box27686_19_gram1218_run32 := by decide +kernel

private theorem box27686_19_gram1218_run : box27686_19_gram1217_left.bind (run row27686Orientation.signs 50 0x52b6b573b273b7a8b375ba93b793b792a9b8b398b375b2659873b573b792ba32b2658793b573b79292a09740b265b57352739073a0515031b7a8ba83b783b39875a392a38793a97398735371974087a375a3a983a273a34140313270a471537143717031) = box27686_19_gram1218_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b573b273b7a8b375ba93b793b792a9b8b398b375b2659873b573b792ba32b2658793b573b79292a09740b265b57352739073a0515031b7a8ba83b783b39875a392a38793a97398735371974087a375a3a983a273a34140313270a471537143717031 box27686_19_gram1218_run0_eq (box27686_19_gram1218_run32_eq)

def box27686_19_gram1218 : Tree 12 := .close 50 0x52b6b573b273b7a8b375ba93b793b792a9b8b398b375b2659873b573b792ba32b2658793b573b79292a09740b265b57352739073a0515031b7a8ba83b783b39875a392a38793a97398735371974087a375a3a983a273a34140313270a471537143717031
private theorem box27686_19_gram1218_checked : box27686_19_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1217_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1218_run (by decide +kernel)

private def box27686_19_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1217_right.bind (run row27686Orientation.signs 6 0x50313270a471537143717031))).map Grid.toRows)
private def box27686_19_gram1219_run0 : Option (Grid 12) := box27686_19_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1219_run0_eq : (box27686_19_gram1217_right.bind (run row27686Orientation.signs 6 0x50313270a471537143717031)) = box27686_19_gram1219_run0 := by decide +kernel

private theorem box27686_19_gram1219_run : box27686_19_gram1217_right.bind (run row27686Orientation.signs 6 0x50313270a471537143717031) = box27686_19_gram1219_run0 :=
  box27686_19_gram1219_run0_eq

private def box27686_19_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1219_run0 0 0 1 10 (172443315948347) false).map Grid.toRows)
private def box27686_19_gram1219_left : Option (Grid 12) := box27686_19_gram1219_leftRows.map Grid.ofRows
private theorem box27686_19_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1219_run0 0 0 1 10 (172443315948347) false = box27686_19_gram1219_left := by decide +kernel

private def box27686_19_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1219_run0 0 0 1 10 (172443315948347) true).map Grid.toRows)
private def box27686_19_gram1219_right : Option (Grid 12) := box27686_19_gram1219_rightRows.map Grid.ofRows
private theorem box27686_19_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1219_run0 0 0 1 10 (172443315948347) true = box27686_19_gram1219_right := by decide +kernel

private def box27686_19_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1219_left.bind (run row27686Orientation.signs 32 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8b3a8b39890a39873a27352736372ba815371403132a0a940974043a787a375a381a390a3b193a2739143a341403132a0a940b3a843a7a27382a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1220_run0 : Option (Grid 12) := box27686_19_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1220_run0_eq : (box27686_19_gram1219_left.bind (run row27686Orientation.signs 32 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8b3a8b39890a39873a27352736372ba815371403132a0a940974043a787a375a381a390a3b193a2739143a341403132a0a940b3a843a7a27382a1a471a051a341)) = box27686_19_gram1220_run0 := by decide +kernel

private def box27686_19_gram1220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1220_run0.bind (run row27686Orientation.signs 32 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8))).map Grid.toRows)
private def box27686_19_gram1220_run32 : Option (Grid 12) := box27686_19_gram1220_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1220_run32_eq : (box27686_19_gram1220_run0.bind (run row27686Orientation.signs 32 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8)) = box27686_19_gram1220_run32 := by decide +kernel

private def box27686_19_gram1220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1220_run32.bind (run row27686Orientation.signs 9 0xb754b793b493b753b3a2ba92b5625471b261))).map Grid.toRows)
private def box27686_19_gram1220_run64 : Option (Grid 12) := box27686_19_gram1220_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1220_run64_eq : (box27686_19_gram1220_run32.bind (run row27686Orientation.signs 9 0xb754b793b493b753b3a2ba92b5625471b261)) = box27686_19_gram1220_run64 := by decide +kernel

private theorem box27686_19_gram1220_run : box27686_19_gram1219_left.bind (run row27686Orientation.signs 73 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8b3a8b39890a39873a27352736372ba815371403132a0a940974043a787a375a381a390a3b193a2739143a341403132a0a940b3a843a7a27382a1a471a051a341) = box27686_19_gram1220_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8b3a8b39890a39873a27352736372ba815371403132a0a940974043a787a375a381a390a3b193a2739143a341403132a0a940b3a843a7a27382a1a471a051a341 box27686_19_gram1220_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8 box27686_19_gram1220_run32_eq (box27686_19_gram1220_run64_eq))

def box27686_19_gram1220 : Tree 12 := .close 73 0xb754b793b493b753b3a2ba92b5625471b26132a0a9b8b7a8b2a8b39861a5a675b265b16575a392a3b573a273827352732173ba81b781a62132a0b19861a5a675b19398732173a6539143635297409140b7a8b3a8b39890a39873a27352736372ba815371403132a0a940974043a787a375a381a390a3b193a2739143a341403132a0a940b3a843a7a27382a1a471a051a341
private theorem box27686_19_gram1220_checked : box27686_19_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1219_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1220_run (by decide +kernel)

private def box27686_19_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1219_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1221_run0 : Option (Grid 12) := box27686_19_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1221_run0_eq : (box27686_19_gram1219_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1221_run0 := by decide +kernel

private theorem box27686_19_gram1221_run : box27686_19_gram1219_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1221_run0 :=
  box27686_19_gram1221_run0_eq

def box27686_19_gram1221 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1221_checked : box27686_19_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1219_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1221_run (by decide +kernel)

def box27686_19_gram1219 : Tree 12 := .split 6 0x50313270a471537143717031 1 10 (172443315948347) box27686_19_gram1220 box27686_19_gram1221
private theorem box27686_19_gram1219_checked : box27686_19_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1217_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1219_run box27686_19_gram1219_left_eq box27686_19_gram1219_right_eq box27686_19_gram1220_checked box27686_19_gram1221_checked

def box27686_19_gram1217 : Tree 12 := .split 6 0x9840849380738471403187a3 1 7 (-104195473702613) box27686_19_gram1218 box27686_19_gram1219
private theorem box27686_19_gram1217_checked : box27686_19_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1216_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1217_run box27686_19_gram1217_left_eq box27686_19_gram1217_right_eq box27686_19_gram1218_checked box27686_19_gram1219_checked

private def box27686_19_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1216_right.bind (run row27686Orientation.signs 24 0x4031974043a787a375a3a2735371a341403132a0984043a775a3a27380738471a341403132a087a38493a27343717031))).map Grid.toRows)
private def box27686_19_gram1222_run0 : Option (Grid 12) := box27686_19_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1222_run0_eq : (box27686_19_gram1216_right.bind (run row27686Orientation.signs 24 0x4031974043a787a375a3a2735371a341403132a0984043a775a3a27380738471a341403132a087a38493a27343717031)) = box27686_19_gram1222_run0 := by decide +kernel

private theorem box27686_19_gram1222_run : box27686_19_gram1216_right.bind (run row27686Orientation.signs 24 0x4031974043a787a375a3a2735371a341403132a0984043a775a3a27380738471a341403132a087a38493a27343717031) = box27686_19_gram1222_run0 :=
  box27686_19_gram1222_run0_eq

private def box27686_19_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1222_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1222_left : Option (Grid 12) := box27686_19_gram1222_leftRows.map Grid.ofRows
private theorem box27686_19_gram1222_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1222_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1222_left := by decide +kernel

private def box27686_19_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1222_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1222_right : Option (Grid 12) := box27686_19_gram1222_rightRows.map Grid.ofRows
private theorem box27686_19_gram1222_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1222_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1222_right := by decide +kernel

private def box27686_19_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1222_left.bind (run row27686Orientation.signs 32 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a67587a375a39873a2735273a07390736052537170516051a3415031403132a0a940974061a5a67575a3a2735273a0739073a47163715371437132717531703132a0))).map Grid.toRows)
private def box27686_19_gram1223_run0 : Option (Grid 12) := box27686_19_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1223_run0_eq : (box27686_19_gram1222_left.bind (run row27686Orientation.signs 32 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a67587a375a39873a2735273a07390736052537170516051a3415031403132a0a940974061a5a67575a3a2735273a0739073a47163715371437132717531703132a0)) = box27686_19_gram1223_run0 := by decide +kernel

private def box27686_19_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1223_run0.bind (run row27686Orientation.signs 32 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a675))).map Grid.toRows)
private def box27686_19_gram1223_run32 : Option (Grid 12) := box27686_19_gram1223_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1223_run32_eq : (box27686_19_gram1223_run0.bind (run row27686Orientation.signs 32 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a675)) = box27686_19_gram1223_run32 := by decide +kernel

private def box27686_19_gram1223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1223_run32.bind (run row27686Orientation.signs 20 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352))).map Grid.toRows)
private def box27686_19_gram1223_run64 : Option (Grid 12) := box27686_19_gram1223_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1223_run64_eq : (box27686_19_gram1223_run32.bind (run row27686Orientation.signs 20 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352)) = box27686_19_gram1223_run64 := by decide +kernel

private theorem box27686_19_gram1223_run : box27686_19_gram1222_left.bind (run row27686Orientation.signs 84 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a67587a375a39873a2735273a07390736052537170516051a3415031403132a0a940974061a5a67575a3a2735273a0739073a47163715371437132717531703132a0) = box27686_19_gram1223_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a67587a375a39873a2735273a07390736052537170516051a3415031403132a0a940974061a5a67575a3a2735273a0739073a47163715371437132717531703132a0 box27686_19_gram1223_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a675 box27686_19_gram1223_run32_eq (box27686_19_gram1223_run64_eq))

def box27686_19_gram1223 : Tree 12 := .close 84 0xb795b785b57385738753b562b73285b9b7a8b2a895b6b26596a3a973b57395738573a27382736352ba81b7818571827132a096709740b7a8b398b19875a38793b1938193ba839873a273527391739073a653765363526052537132a0974091406320b3a8b398a67587a375a39873a2735273a07390736052537170516051a3415031403132a0a940974061a5a67575a3a2735273a0739073a47163715371437132717531703132a0
private theorem box27686_19_gram1223_checked : box27686_19_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1222_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1223_run (by decide +kernel)

private def box27686_19_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1222_right.bind (run row27686Orientation.signs 29 0x403132a0a9409740b39843a7b1939873a273a0739143a34140319740b3a843a787a390a3a973a051a34150314031a940974043a7a471703132a0))).map Grid.toRows)
private def box27686_19_gram1224_run0 : Option (Grid 12) := box27686_19_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1224_run0_eq : (box27686_19_gram1222_right.bind (run row27686Orientation.signs 29 0x403132a0a9409740b39843a7b1939873a273a0739143a34140319740b3a843a787a390a3a973a051a34150314031a940974043a7a471703132a0)) = box27686_19_gram1224_run0 := by decide +kernel

private theorem box27686_19_gram1224_run : box27686_19_gram1222_right.bind (run row27686Orientation.signs 29 0x403132a0a9409740b39843a7b1939873a273a0739143a34140319740b3a843a787a390a3a973a051a34150314031a940974043a7a471703132a0) = box27686_19_gram1224_run0 :=
  box27686_19_gram1224_run0_eq

private def box27686_19_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1224_run0 0 0 1 10 (173053319372764) false).map Grid.toRows)
private def box27686_19_gram1224_left : Option (Grid 12) := box27686_19_gram1224_leftRows.map Grid.ofRows
private theorem box27686_19_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1224_run0 0 0 1 10 (173053319372764) false = box27686_19_gram1224_left := by decide +kernel

private def box27686_19_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1224_run0 0 0 1 10 (173053319372764) true).map Grid.toRows)
private def box27686_19_gram1224_right : Option (Grid 12) := box27686_19_gram1224_rightRows.map Grid.ofRows
private theorem box27686_19_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1224_run0 0 0 1 10 (173053319372764) true = box27686_19_gram1224_right := by decide +kernel

private def box27686_19_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1224_left.bind (run row27686Orientation.signs 32 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a375a392a381a390a38493b1939873a2735273a073914363725371a341403132a0a94097409140b7a8b3a843a787a375a390a3a973a27382a1ba81a471a051a341))).map Grid.toRows)
private def box27686_19_gram1225_run0 : Option (Grid 12) := box27686_19_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1225_run0_eq : (box27686_19_gram1224_left.bind (run row27686Orientation.signs 32 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a375a392a381a390a38493b1939873a2735273a073914363725371a341403132a0a94097409140b7a8b3a843a787a375a390a3a973a27382a1ba81a471a051a341)) = box27686_19_gram1225_run0 := by decide +kernel

private def box27686_19_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1225_run0.bind (run row27686Orientation.signs 32 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a3))).map Grid.toRows)
private def box27686_19_gram1225_run32 : Option (Grid 12) := box27686_19_gram1225_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1225_run32_eq : (box27686_19_gram1225_run0.bind (run row27686Orientation.signs 32 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a3)) = box27686_19_gram1225_run32 := by decide +kernel

private def box27686_19_gram1225_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1225_run32.bind (run row27686Orientation.signs 3 0xb793b753b3a2))).map Grid.toRows)
private def box27686_19_gram1225_run64 : Option (Grid 12) := box27686_19_gram1225_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1225_run64_eq : (box27686_19_gram1225_run32.bind (run row27686Orientation.signs 3 0xb793b753b3a2)) = box27686_19_gram1225_run64 := by decide +kernel

private theorem box27686_19_gram1225_run : box27686_19_gram1224_left.bind (run row27686Orientation.signs 67 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a375a392a381a390a38493b1939873a2735273a073914363725371a341403132a0a94097409140b7a8b3a843a787a375a390a3a973a27382a1ba81a471a051a341) = box27686_19_gram1225_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a375a392a381a390a38493b1939873a2735273a073914363725371a341403132a0a94097409140b7a8b3a843a787a375a390a3a973a27382a1ba81a471a051a341 box27686_19_gram1225_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a3 box27686_19_gram1225_run32_eq (box27686_19_gram1225_run64_eq))

def box27686_19_gram1225 : Tree 12 := .close 67 0xb793b753b3a2ba92b562b26192a032a0a940b7a8b2a8b398b19861a5a675b265b1849873b573a273827352732173a65391436352ba81b781537132a09740b19884a743a787a375a392a381a390a38493b1939873a2735273a073914363725371a341403132a0a94097409140b7a8b3a843a787a375a390a3a973a27382a1ba81a471a051a341
private theorem box27686_19_gram1225_checked : box27686_19_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1224_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1225_run (by decide +kernel)

private def box27686_19_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1224_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1226_run0 : Option (Grid 12) := box27686_19_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1226_run0_eq : (box27686_19_gram1224_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1226_run0 := by decide +kernel

private theorem box27686_19_gram1226_run : box27686_19_gram1224_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1226_run0 :=
  box27686_19_gram1226_run0_eq

def box27686_19_gram1226 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1226_checked : box27686_19_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1224_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1226_run (by decide +kernel)

def box27686_19_gram1224 : Tree 12 := .split 29 0x403132a0a9409740b39843a7b1939873a273a0739143a34140319740b3a843a787a390a3a973a051a34150314031a940974043a7a471703132a0 1 10 (173053319372764) box27686_19_gram1225 box27686_19_gram1226
private theorem box27686_19_gram1224_checked : box27686_19_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1222_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1224_run box27686_19_gram1224_left_eq box27686_19_gram1224_right_eq box27686_19_gram1225_checked box27686_19_gram1226_checked

def box27686_19_gram1222 : Tree 12 := .split 24 0x4031974043a787a375a3a2735371a341403132a0984043a775a3a27380738471a341403132a087a38493a27343717031 1 7 (-104195473702613) box27686_19_gram1223 box27686_19_gram1224
private theorem box27686_19_gram1222_checked : box27686_19_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1216_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1222_run box27686_19_gram1222_left_eq box27686_19_gram1222_right_eq box27686_19_gram1223_checked box27686_19_gram1224_checked

def box27686_19_gram1216 : Tree 12 := .split 17 0x84a798a397a387a381a3a9409230a0519541a3413270507375a1a471547143717031 3 7 (29065400273049) box27686_19_gram1217 box27686_19_gram1222
theorem box27686_19_gram1216_checked : box27686_19_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1215_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1216_run box27686_19_gram1216_left_eq box27686_19_gram1216_right_eq box27686_19_gram1217_checked box27686_19_gram1222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
