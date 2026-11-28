module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram540_right.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_27_gram562_run0 : Option (Grid 12) := box27686_27_gram562_run0Rows.map Grid.ofRows
private theorem box27686_27_gram562_run0_eq : (box27686_27_gram540_right.bind (run row27686Orientation.signs 1 0xa931)) = box27686_27_gram562_run0 := by decide +kernel

private theorem box27686_27_gram562_run : box27686_27_gram540_right.bind (run row27686Orientation.signs 1 0xa931) = box27686_27_gram562_run0 :=
  box27686_27_gram562_run0_eq

private def box27686_27_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram562_run0 0 0 1 7 (-99841689864211) false).map Grid.toRows)
private def box27686_27_gram562_left : Option (Grid 12) := box27686_27_gram562_leftRows.map Grid.ofRows
private theorem box27686_27_gram562_left_eq : splitChild? row27686Orientation.signs box27686_27_gram562_run0 0 0 1 7 (-99841689864211) false = box27686_27_gram562_left := by decide +kernel

private def box27686_27_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram562_run0 0 0 1 7 (-99841689864211) true).map Grid.toRows)
private def box27686_27_gram562_right : Option (Grid 12) := box27686_27_gram562_rightRows.map Grid.ofRows
private theorem box27686_27_gram562_right_eq : splitChild? row27686Orientation.signs box27686_27_gram562_run0 0 0 1 7 (-99841689864211) true = box27686_27_gram562_right := by decide +kernel

private def box27686_27_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram562_left.bind (run row27686Orientation.signs 19 0x32709840974080a38493809184719741a041983184317031403187a39143a471a37143717341))).map Grid.toRows)
private def box27686_27_gram563_run0 : Option (Grid 12) := box27686_27_gram563_run0Rows.map Grid.ofRows
private theorem box27686_27_gram563_run0_eq : (box27686_27_gram562_left.bind (run row27686Orientation.signs 19 0x32709840974080a38493809184719741a041983184317031403187a39143a471a37143717341)) = box27686_27_gram563_run0 := by decide +kernel

private theorem box27686_27_gram563_run : box27686_27_gram562_left.bind (run row27686Orientation.signs 19 0x32709840974080a38493809184719741a041983184317031403187a39143a471a37143717341) = box27686_27_gram563_run0 :=
  box27686_27_gram563_run0_eq

private def box27686_27_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram563_run0 0 0 1 10 (148778815876487) false).map Grid.toRows)
private def box27686_27_gram563_left : Option (Grid 12) := box27686_27_gram563_leftRows.map Grid.ofRows
private theorem box27686_27_gram563_left_eq : splitChild? row27686Orientation.signs box27686_27_gram563_run0 0 0 1 10 (148778815876487) false = box27686_27_gram563_left := by decide +kernel

private def box27686_27_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram563_run0 0 0 1 10 (148778815876487) true).map Grid.toRows)
private def box27686_27_gram563_right : Option (Grid 12) := box27686_27_gram563_rightRows.map Grid.ofRows
private theorem box27686_27_gram563_right_eq : splitChild? row27686Orientation.signs box27686_27_gram563_run0 0 0 1 10 (148778815876487) true = box27686_27_gram563_right := by decide +kernel

private def box27686_27_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram563_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram564_run0 : Option (Grid 12) := box27686_27_gram564_run0Rows.map Grid.ofRows
private theorem box27686_27_gram564_run0_eq : (box27686_27_gram563_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram564_run0 := by decide +kernel

private theorem box27686_27_gram564_run : box27686_27_gram563_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram564_run0 :=
  box27686_27_gram564_run0_eq

private def box27686_27_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram564_run0 0 0 1 7 (-109218362575550) false).map Grid.toRows)
private def box27686_27_gram564_left : Option (Grid 12) := box27686_27_gram564_leftRows.map Grid.ofRows
private theorem box27686_27_gram564_left_eq : splitChild? row27686Orientation.signs box27686_27_gram564_run0 0 0 1 7 (-109218362575550) false = box27686_27_gram564_left := by decide +kernel

private def box27686_27_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram564_run0 0 0 1 7 (-109218362575550) true).map Grid.toRows)
private def box27686_27_gram564_right : Option (Grid 12) := box27686_27_gram564_rightRows.map Grid.ofRows
private theorem box27686_27_gram564_right_eq : splitChild? row27686Orientation.signs box27686_27_gram564_run0 0 0 1 7 (-109218362575550) true = box27686_27_gram564_right := by decide +kernel

private def box27686_27_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram564_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b19398739731327097409140b398987352739173a0739043a041703140313270974075a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_27_gram565_run0 : Option (Grid 12) := box27686_27_gram565_run0Rows.map Grid.ofRows
private theorem box27686_27_gram565_run0_eq : (box27686_27_gram564_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b19398739731327097409140b398987352739173a0739043a041703140313270974075a1a471a3715371437173417031)) = box27686_27_gram565_run0 := by decide +kernel

private def box27686_27_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram565_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b732b3a9a9b8b7a8b265))).map Grid.toRows)
private def box27686_27_gram565_run32 : Option (Grid 12) := box27686_27_gram565_run32Rows.map Grid.ofRows
private theorem box27686_27_gram565_run32_eq : (box27686_27_gram565_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b732b3a9a9b8b7a8b265)) = box27686_27_gram565_run32 := by decide +kernel

private theorem box27686_27_gram565_run : box27686_27_gram564_left.bind (run row27686Orientation.signs 41 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b19398739731327097409140b398987352739173a0739043a041703140313270974075a1a471a3715371437173417031) = box27686_27_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b19398739731327097409140b398987352739173a0739043a041703140313270974075a1a471a3715371437173417031 box27686_27_gram565_run0_eq (box27686_27_gram565_run32_eq)

def box27686_27_gram565 : Tree 12 := .close 41 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b19398739731327097409140b398987352739173a0739043a041703140313270974075a1a471a3715371437173417031
private theorem box27686_27_gram565_checked : box27686_27_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram565_run (by decide +kernel)

private def box27686_27_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram564_right.bind (run row27686Orientation.signs 32 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320b398b794b7839873a2735273a0739043a04150419731703150314031327097409140b39887a387939873904375a154a1a471a371637153714371734197317031))).map Grid.toRows)
private def box27686_27_gram566_run0 : Option (Grid 12) := box27686_27_gram566_run0Rows.map Grid.ofRows
private theorem box27686_27_gram566_run0_eq : (box27686_27_gram564_right.bind (run row27686Orientation.signs 32 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320b398b794b7839873a2735273a0739043a04150419731703150314031327097409140b39887a387939873904375a154a1a471a371637153714371734197317031)) = box27686_27_gram566_run0 := by decide +kernel

private def box27686_27_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram566_run0.bind (run row27686Orientation.signs 32 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320))).map Grid.toRows)
private def box27686_27_gram566_run32 : Option (Grid 12) := box27686_27_gram566_run32Rows.map Grid.ofRows
private theorem box27686_27_gram566_run32_eq : (box27686_27_gram566_run0.bind (run row27686Orientation.signs 32 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320)) = box27686_27_gram566_run32 := by decide +kernel

private def box27686_27_gram566_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram566_run32.bind (run row27686Orientation.signs 14 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8))).map Grid.toRows)
private def box27686_27_gram566_run64 : Option (Grid 12) := box27686_27_gram566_run64Rows.map Grid.ofRows
private theorem box27686_27_gram566_run64_eq : (box27686_27_gram566_run32.bind (run row27686Orientation.signs 14 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8)) = box27686_27_gram566_run64 := by decide +kernel

private theorem box27686_27_gram566_run : box27686_27_gram564_right.bind (run row27686Orientation.signs 78 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320b398b794b7839873a2735273a0739043a04150419731703150314031327097409140b39887a387939873904375a154a1a471a371637153714371734197317031) = box27686_27_gram566_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320b398b794b7839873a2735273a0739043a04150419731703150314031327097409140b39887a387939873904375a154a1a471a371637153714371734197317031 box27686_27_gram566_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320 box27686_27_gram566_run32_eq (box27686_27_gram566_run64_eq))

def box27686_27_gram566 : Tree 12 := .close 78 0x10535362509163b995b6b37596a390a3b793b573a653961063b9a9b8b7a861a5b375a653b7926352ba909670a6206320b398b265b065b7948793b093ba839873b57392735273917376536052973192a092703270a940974091406320b398b794b7839873a2735273a0739043a04150419731703150314031327097409140b39887a387939873904375a154a1a471a371637153714371734197317031
private theorem box27686_27_gram566_checked : box27686_27_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram566_run (by decide +kernel)

def box27686_27_gram564 : Tree 12 := .split 1 0x75a1 1 7 (-109218362575550) box27686_27_gram565 box27686_27_gram566
private theorem box27686_27_gram564_checked : box27686_27_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram563_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram564_run box27686_27_gram564_left_eq box27686_27_gram564_right_eq box27686_27_gram565_checked box27686_27_gram566_checked

private def box27686_27_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram563_right.bind (run row27686Orientation.signs 3 0x87a375a1a371))).map Grid.toRows)
private def box27686_27_gram567_run0 : Option (Grid 12) := box27686_27_gram567_run0Rows.map Grid.ofRows
private theorem box27686_27_gram567_run0_eq : (box27686_27_gram563_right.bind (run row27686Orientation.signs 3 0x87a375a1a371)) = box27686_27_gram567_run0 := by decide +kernel

private theorem box27686_27_gram567_run : box27686_27_gram563_right.bind (run row27686Orientation.signs 3 0x87a375a1a371) = box27686_27_gram567_run0 :=
  box27686_27_gram567_run0_eq

private def box27686_27_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram567_run0 0 0 1 7 (-109218362575550) false).map Grid.toRows)
private def box27686_27_gram567_left : Option (Grid 12) := box27686_27_gram567_leftRows.map Grid.ofRows
private theorem box27686_27_gram567_left_eq : splitChild? row27686Orientation.signs box27686_27_gram567_run0 0 0 1 7 (-109218362575550) false = box27686_27_gram567_left := by decide +kernel

private def box27686_27_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram567_run0 0 0 1 7 (-109218362575550) true).map Grid.toRows)
private def box27686_27_gram567_right : Option (Grid 12) := box27686_27_gram567_rightRows.map Grid.ofRows
private theorem box27686_27_gram567_right_eq : splitChild? row27686Orientation.signs box27686_27_gram567_run0 0 0 1 7 (-109218362575550) true = box27686_27_gram567_right := by decide +kernel

private def box27686_27_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram567_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8a9739873b57395738573ba818571a9409740b7a8b398b1988793b193ba83b7839873a031703140319740b3a8b39887a3987375a1a3715371437173417031))).map Grid.toRows)
private def box27686_27_gram568_run0 : Option (Grid 12) := box27686_27_gram568_run0Rows.map Grid.ofRows
private theorem box27686_27_gram568_run0_eq : (box27686_27_gram567_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8a9739873b57395738573ba818571a9409740b7a8b398b1988793b193ba83b7839873a031703140319740b3a8b39887a3987375a1a3715371437173417031)) = box27686_27_gram568_run0 := by decide +kernel

private def box27686_27_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram568_run0.bind (run row27686Orientation.signs 7 0xb783b753875385b9b3a9a9b895b8))).map Grid.toRows)
private def box27686_27_gram568_run32 : Option (Grid 12) := box27686_27_gram568_run32Rows.map Grid.ofRows
private theorem box27686_27_gram568_run32_eq : (box27686_27_gram568_run0.bind (run row27686Orientation.signs 7 0xb783b753875385b9b3a9a9b895b8)) = box27686_27_gram568_run32 := by decide +kernel

private theorem box27686_27_gram568_run : box27686_27_gram567_left.bind (run row27686Orientation.signs 39 0xb783b753875385b9b3a9a9b895b8b7a8a9739873b57395738573ba818571a9409740b7a8b398b1988793b193ba83b7839873a031703140319740b3a8b39887a3987375a1a3715371437173417031) = box27686_27_gram568_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb783b753875385b9b3a9a9b895b8b7a8a9739873b57395738573ba818571a9409740b7a8b398b1988793b193ba83b7839873a031703140319740b3a8b39887a3987375a1a3715371437173417031 box27686_27_gram568_run0_eq (box27686_27_gram568_run32_eq)

def box27686_27_gram568 : Tree 12 := .close 39 0xb783b753875385b9b3a9a9b895b8b7a8a9739873b57395738573ba818571a9409740b7a8b398b1988793b193ba83b7839873a031703140319740b3a8b39887a3987375a1a3715371437173417031
private theorem box27686_27_gram568_checked : box27686_27_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram567_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram568_run (by decide +kernel)

private def box27686_27_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram567_right.bind (run row27686Orientation.signs 32 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398b198b193ba83b0839873a273527391732173a073605287a1a0317031503132709740b3a8b39887a381a380a39873527375a154a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_27_gram569_run0 : Option (Grid 12) := box27686_27_gram569_run0Rows.map Grid.ofRows
private theorem box27686_27_gram569_run0_eq : (box27686_27_gram567_right.bind (run row27686Orientation.signs 32 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398b198b193ba83b0839873a273527391732173a073605287a1a0317031503132709740b3a8b39887a381a380a39873527375a154a1a471a3715371437173417031)) = box27686_27_gram569_run0 := by decide +kernel

private def box27686_27_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram569_run0.bind (run row27686Orientation.signs 32 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398))).map Grid.toRows)
private def box27686_27_gram569_run32 : Option (Grid 12) := box27686_27_gram569_run32Rows.map Grid.ofRows
private theorem box27686_27_gram569_run32_eq : (box27686_27_gram569_run0.bind (run row27686Orientation.signs 32 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398)) = box27686_27_gram569_run32 := by decide +kernel

private def box27686_27_gram569_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram569_run32.bind (run row27686Orientation.signs 10 0xb253b562b352b571b26132a0b790b7a8b2a8b398))).map Grid.toRows)
private def box27686_27_gram569_run64 : Option (Grid 12) := box27686_27_gram569_run64Rows.map Grid.ofRows
private theorem box27686_27_gram569_run64_eq : (box27686_27_gram569_run32.bind (run row27686Orientation.signs 10 0xb253b562b352b571b26132a0b790b7a8b2a8b398)) = box27686_27_gram569_run64 := by decide +kernel

private theorem box27686_27_gram569_run : box27686_27_gram567_right.bind (run row27686Orientation.signs 74 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398b198b193ba83b0839873a273527391732173a073605287a1a0317031503132709740b3a8b39887a381a380a39873527375a154a1a471a3715371437173417031) = box27686_27_gram569_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398b198b193ba83b0839873a273527391732173a073605287a1a0317031503132709740b3a8b39887a381a380a39873527375a154a1a471a3715371437173417031 box27686_27_gram569_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398 box27686_27_gram569_run32_eq (box27686_27_gram569_run64_eq))

def box27686_27_gram569 : Tree 12 := .close 74 0xb253b562b352b571b26132a0b790b7a8b2a8b398b198b1a561a5b265b065b08490a3b49384939873b573a2738273527391732173a6536352605282a1ba81b78153715041973132a0a940974091406320b7a8b398b198b193ba83b0839873a273527391732173a073605287a1a0317031503132709740b3a8b39887a381a380a39873527375a154a1a471a3715371437173417031
private theorem box27686_27_gram569_checked : box27686_27_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram567_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram569_run (by decide +kernel)

def box27686_27_gram567 : Tree 12 := .split 3 0x87a375a1a371 1 7 (-109218362575550) box27686_27_gram568 box27686_27_gram569
private theorem box27686_27_gram567_checked : box27686_27_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram567_run box27686_27_gram567_left_eq box27686_27_gram567_right_eq box27686_27_gram568_checked box27686_27_gram569_checked

def box27686_27_gram563 : Tree 12 := .split 19 0x32709840974080a38493809184719741a041983184317031403187a39143a471a37143717341 1 10 (148778815876487) box27686_27_gram564 box27686_27_gram567
private theorem box27686_27_gram563_checked : box27686_27_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram562_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram563_run box27686_27_gram563_left_eq box27686_27_gram563_right_eq box27686_27_gram564_checked box27686_27_gram567_checked

private def box27686_27_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram562_right.bind (run row27686Orientation.signs 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031))).map Grid.toRows)
private def box27686_27_gram570_run0 : Option (Grid 12) := box27686_27_gram570_run0Rows.map Grid.ofRows
private theorem box27686_27_gram570_run0_eq : (box27686_27_gram562_right.bind (run row27686Orientation.signs 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031)) = box27686_27_gram570_run0 := by decide +kernel

private theorem box27686_27_gram570_run : box27686_27_gram562_right.bind (run row27686Orientation.signs 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031) = box27686_27_gram570_run0 :=
  box27686_27_gram570_run0_eq

private def box27686_27_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram570_run0 0 0 1 10 (148778815876487) false).map Grid.toRows)
private def box27686_27_gram570_left : Option (Grid 12) := box27686_27_gram570_leftRows.map Grid.ofRows
private theorem box27686_27_gram570_left_eq : splitChild? row27686Orientation.signs box27686_27_gram570_run0 0 0 1 10 (148778815876487) false = box27686_27_gram570_left := by decide +kernel

private def box27686_27_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram570_run0 0 0 1 10 (148778815876487) true).map Grid.toRows)
private def box27686_27_gram570_right : Option (Grid 12) := box27686_27_gram570_rightRows.map Grid.ofRows
private theorem box27686_27_gram570_right_eq : splitChild? row27686Orientation.signs box27686_27_gram570_run0 0 0 1 10 (148778815876487) true = box27686_27_gram570_right := by decide +kernel

private def box27686_27_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram570_left.bind (run row27686Orientation.signs 4 0x984080a375a1a031))).map Grid.toRows)
private def box27686_27_gram571_run0 : Option (Grid 12) := box27686_27_gram571_run0Rows.map Grid.ofRows
private theorem box27686_27_gram571_run0_eq : (box27686_27_gram570_left.bind (run row27686Orientation.signs 4 0x984080a375a1a031)) = box27686_27_gram571_run0 := by decide +kernel

private theorem box27686_27_gram571_run : box27686_27_gram570_left.bind (run row27686Orientation.signs 4 0x984080a375a1a031) = box27686_27_gram571_run0 :=
  box27686_27_gram571_run0_eq

private def box27686_27_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram571_run0 0 0 3 7 (-35983902748733) false).map Grid.toRows)
private def box27686_27_gram571_left : Option (Grid 12) := box27686_27_gram571_leftRows.map Grid.ofRows
private theorem box27686_27_gram571_left_eq : splitChild? row27686Orientation.signs box27686_27_gram571_run0 0 0 3 7 (-35983902748733) false = box27686_27_gram571_left := by decide +kernel

private def box27686_27_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram571_run0 0 0 3 7 (-35983902748733) true).map Grid.toRows)
private def box27686_27_gram571_right : Option (Grid 12) := box27686_27_gram571_rightRows.map Grid.ofRows
private theorem box27686_27_gram571_right_eq : splitChild? row27686Orientation.signs box27686_27_gram571_run0 0 0 3 7 (-35983902748733) true = box27686_27_gram571_right := by decide +kernel

private def box27686_27_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram571_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_27_gram572_run0 : Option (Grid 12) := box27686_27_gram572_run0Rows.map Grid.ofRows
private theorem box27686_27_gram572_run0_eq : (box27686_27_gram571_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_27_gram572_run0 := by decide +kernel

private theorem box27686_27_gram572_run : box27686_27_gram571_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_27_gram572_run0 :=
  box27686_27_gram572_run0_eq

def box27686_27_gram572 : Tree 12 := .close 1 0x3174
private theorem box27686_27_gram572_checked : box27686_27_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram571_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram572_run (by decide +kernel)

private def box27686_27_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram571_right.bind (run row27686Orientation.signs 20 0xa273635232a0a273527332a0a27332a091406320a2736052a03132a0a2735273a073a37170313270))).map Grid.toRows)
private def box27686_27_gram573_run0 : Option (Grid 12) := box27686_27_gram573_run0Rows.map Grid.ofRows
private theorem box27686_27_gram573_run0_eq : (box27686_27_gram571_right.bind (run row27686Orientation.signs 20 0xa273635232a0a273527332a0a27332a091406320a2736052a03132a0a2735273a073a37170313270)) = box27686_27_gram573_run0 := by decide +kernel

private theorem box27686_27_gram573_run : box27686_27_gram571_right.bind (run row27686Orientation.signs 20 0xa273635232a0a273527332a0a27332a091406320a2736052a03132a0a2735273a073a37170313270) = box27686_27_gram573_run0 :=
  box27686_27_gram573_run0_eq

private def box27686_27_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram573_run0 0 0 1 7 (-90465017152872) false).map Grid.toRows)
private def box27686_27_gram573_left : Option (Grid 12) := box27686_27_gram573_leftRows.map Grid.ofRows
private theorem box27686_27_gram573_left_eq : splitChild? row27686Orientation.signs box27686_27_gram573_run0 0 0 1 7 (-90465017152872) false = box27686_27_gram573_left := by decide +kernel

private def box27686_27_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram573_run0 0 0 1 7 (-90465017152872) true).map Grid.toRows)
private def box27686_27_gram573_right : Option (Grid 12) := box27686_27_gram573_rightRows.map Grid.ofRows
private theorem box27686_27_gram573_right_eq : splitChild? row27686Orientation.signs box27686_27_gram573_run0 0 0 1 7 (-90465017152872) true = box27686_27_gram573_right := by decide +kernel

private def box27686_27_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram573_left.bind (run row27686Orientation.signs 32 0x926592a3a2735273a9539562965295b6529692a39673b5737653635276329571962132a0a940974091409610b39861a5b79492a390a3b783a9739873a273527391732173a6536352605287a16371a0419731403132a0a9409740a2735273a073763275a1a471a371537143719741703132a0))).map Grid.toRows)
private def box27686_27_gram574_run0 : Option (Grid 12) := box27686_27_gram574_run0Rows.map Grid.ofRows
private theorem box27686_27_gram574_run0_eq : (box27686_27_gram573_left.bind (run row27686Orientation.signs 32 0x926592a3a2735273a9539562965295b6529692a39673b5737653635276329571962132a0a940974091409610b39861a5b79492a390a3b783a9739873a273527391732173a6536352605287a16371a0419731403132a0a9409740a2735273a073763275a1a471a371537143719741703132a0)) = box27686_27_gram574_run0 := by decide +kernel

private def box27686_27_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram574_run0.bind (run row27686Orientation.signs 25 0x926592a3a2735273a9539562965295b6529692a39673b5737653635276329571962132a0a940974091409610b39861a5b794))).map Grid.toRows)
private def box27686_27_gram574_run32 : Option (Grid 12) := box27686_27_gram574_run32Rows.map Grid.ofRows
private theorem box27686_27_gram574_run32_eq : (box27686_27_gram574_run0.bind (run row27686Orientation.signs 25 0x926592a3a2735273a9539562965295b6529692a39673b5737653635276329571962132a0a940974091409610b39861a5b794)) = box27686_27_gram574_run32 := by decide +kernel

private theorem box27686_27_gram574_run : box27686_27_gram573_left.bind (run row27686Orientation.signs 57 0x926592a3a2735273a9539562965295b6529692a39673b5737653635276329571962132a0a940974091409610b39861a5b79492a390a3b783a9739873a273527391732173a6536352605287a16371a0419731403132a0a9409740a2735273a073763275a1a471a371537143719741703132a0) = box27686_27_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x926592a3a2735273a9539562965295b6529692a39673b5737653635276329571962132a0a940974091409610b39861a5b79492a390a3b783a9739873a273527391732173a6536352605287a16371a0419731403132a0a9409740a2735273a073763275a1a471a371537143719741703132a0 box27686_27_gram574_run0_eq (box27686_27_gram574_run32_eq)

def box27686_27_gram574 : Tree 12 := .close 57 0x926592a3a2735273a9539562965295b6529692a39673b5737653635276329571962132a0a940974091409610b39861a5b79492a390a3b783a9739873a273527391732173a6536352605287a16371a0419731403132a0a9409740a2735273a073763275a1a471a371537143719741703132a0
private theorem box27686_27_gram574_checked : box27686_27_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram573_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram574_run (by decide +kernel)

private def box27686_27_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram573_right.bind (run row27686Orientation.signs 32 0x5493956296525296957496a392a39573a2735273a65363525471637132a0a9409740961061a5a67590a3a973a2735273a073a65391436052763275a1a971a471a37153714371974197317031))).map Grid.toRows)
private def box27686_27_gram575_run0 : Option (Grid 12) := box27686_27_gram575_run0Rows.map Grid.ofRows
private theorem box27686_27_gram575_run0_eq : (box27686_27_gram573_right.bind (run row27686Orientation.signs 32 0x5493956296525296957496a392a39573a2735273a65363525471637132a0a9409740961061a5a67590a3a973a2735273a073a65391436052763275a1a971a471a37153714371974197317031)) = box27686_27_gram575_run0 := by decide +kernel

private def box27686_27_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram575_run0.bind (run row27686Orientation.signs 6 0x5493956296525296957496a3))).map Grid.toRows)
private def box27686_27_gram575_run32 : Option (Grid 12) := box27686_27_gram575_run32Rows.map Grid.ofRows
private theorem box27686_27_gram575_run32_eq : (box27686_27_gram575_run0.bind (run row27686Orientation.signs 6 0x5493956296525296957496a3)) = box27686_27_gram575_run32 := by decide +kernel

private theorem box27686_27_gram575_run : box27686_27_gram573_right.bind (run row27686Orientation.signs 38 0x5493956296525296957496a392a39573a2735273a65363525471637132a0a9409740961061a5a67590a3a973a2735273a073a65391436052763275a1a971a471a37153714371974197317031) = box27686_27_gram575_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x5493956296525296957496a392a39573a2735273a65363525471637132a0a9409740961061a5a67590a3a973a2735273a073a65391436052763275a1a971a471a37153714371974197317031 box27686_27_gram575_run0_eq (box27686_27_gram575_run32_eq)

def box27686_27_gram575 : Tree 12 := .close 38 0x5493956296525296957496a392a39573a2735273a65363525471637132a0a9409740961061a5a67590a3a973a2735273a073a65391436052763275a1a971a471a37153714371974197317031
private theorem box27686_27_gram575_checked : box27686_27_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram573_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram575_run (by decide +kernel)

def box27686_27_gram573 : Tree 12 := .split 20 0xa273635232a0a273527332a0a27332a091406320a2736052a03132a0a2735273a073a37170313270 1 7 (-90465017152872) box27686_27_gram574 box27686_27_gram575
private theorem box27686_27_gram573_checked : box27686_27_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram571_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram573_run box27686_27_gram573_left_eq box27686_27_gram573_right_eq box27686_27_gram574_checked box27686_27_gram575_checked

def box27686_27_gram571 : Tree 12 := .split 4 0x984080a375a1a031 3 7 (-35983902748733) box27686_27_gram572 box27686_27_gram573
private theorem box27686_27_gram571_checked : box27686_27_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram570_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram571_run box27686_27_gram571_left_eq box27686_27_gram571_right_eq box27686_27_gram572_checked box27686_27_gram573_checked

private def box27686_27_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram570_right.bind (run row27686Orientation.signs 32 0x95629652964264a19571973192a042706450a940974042a797a375a390a3a2735273a173a0735073a9439143605275a1a4715471a37153714371a03170313270a94064a571a370a35273a17375a154a173a1a471a371a431a031))).map Grid.toRows)
private def box27686_27_gram576_run0 : Option (Grid 12) := box27686_27_gram576_run0Rows.map Grid.ofRows
private theorem box27686_27_gram576_run0_eq : (box27686_27_gram570_right.bind (run row27686Orientation.signs 32 0x95629652964264a19571973192a042706450a940974042a797a375a390a3a2735273a173a0735073a9439143605275a1a4715471a37153714371a03170313270a94064a571a370a35273a17375a154a173a1a471a371a431a031)) = box27686_27_gram576_run0 := by decide +kernel

private def box27686_27_gram576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram576_run0.bind (run row27686Orientation.signs 13 0x95629652964264a19571973192a042706450a940974042a797a3))).map Grid.toRows)
private def box27686_27_gram576_run32 : Option (Grid 12) := box27686_27_gram576_run32Rows.map Grid.ofRows
private theorem box27686_27_gram576_run32_eq : (box27686_27_gram576_run0.bind (run row27686Orientation.signs 13 0x95629652964264a19571973192a042706450a940974042a797a3)) = box27686_27_gram576_run32 := by decide +kernel

private theorem box27686_27_gram576_run : box27686_27_gram570_right.bind (run row27686Orientation.signs 45 0x95629652964264a19571973192a042706450a940974042a797a375a390a3a2735273a173a0735073a9439143605275a1a4715471a37153714371a03170313270a94064a571a370a35273a17375a154a173a1a471a371a431a031) = box27686_27_gram576_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x95629652964264a19571973192a042706450a940974042a797a375a390a3a2735273a173a0735073a9439143605275a1a4715471a37153714371a03170313270a94064a571a370a35273a17375a154a173a1a471a371a431a031 box27686_27_gram576_run0_eq (box27686_27_gram576_run32_eq)

def box27686_27_gram576 : Tree 12 := .close 45 0x95629652964264a19571973192a042706450a940974042a797a375a390a3a2735273a173a0735073a9439143605275a1a4715471a37153714371a03170313270a94064a571a370a35273a17375a154a173a1a471a371a431a031
private theorem box27686_27_gram576_checked : box27686_27_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram570_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram576_run (by decide +kernel)

def box27686_27_gram570 : Tree 12 := .split 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031 1 10 (148778815876487) box27686_27_gram571 box27686_27_gram576
private theorem box27686_27_gram570_checked : box27686_27_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram570_run box27686_27_gram570_left_eq box27686_27_gram570_right_eq box27686_27_gram571_checked box27686_27_gram576_checked

def box27686_27_gram562 : Tree 12 := .split 1 0xa931 1 7 (-99841689864211) box27686_27_gram563 box27686_27_gram570
theorem box27686_27_gram562_checked : box27686_27_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram562_run box27686_27_gram562_left_eq box27686_27_gram562_right_eq box27686_27_gram563_checked box27686_27_gram570_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
