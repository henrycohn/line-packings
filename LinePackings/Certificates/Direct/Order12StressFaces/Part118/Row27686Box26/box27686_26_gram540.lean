module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram540_run : box27686_26_gram522_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram522_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram522_right

private def box27686_26_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram522_right 0 0 1 7 (-99249943738787) false).map Grid.toRows)
private def box27686_26_gram540_left : Option (Grid 12) := box27686_26_gram540_leftRows.map Grid.ofRows
private theorem box27686_26_gram540_left_eq : splitChild? row27686Orientation.signs box27686_26_gram522_right 0 0 1 7 (-99249943738787) false = box27686_26_gram540_left := by decide +kernel

private def box27686_26_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram522_right 0 0 1 7 (-99249943738787) true).map Grid.toRows)
private def box27686_26_gram540_right : Option (Grid 12) := box27686_26_gram540_rightRows.map Grid.ofRows
private theorem box27686_26_gram540_right_eq : splitChild? row27686Orientation.signs box27686_26_gram522_right 0 0 1 7 (-99249943738787) true = box27686_26_gram540_right := by decide +kernel

private def box27686_26_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram540_left.bind (run row27686Orientation.signs 19 0x32709840974080a3849380918471a041983184317031403187a39143a471a371437197417341))).map Grid.toRows)
private def box27686_26_gram541_run0 : Option (Grid 12) := box27686_26_gram541_run0Rows.map Grid.ofRows
private theorem box27686_26_gram541_run0_eq : (box27686_26_gram540_left.bind (run row27686Orientation.signs 19 0x32709840974080a3849380918471a041983184317031403187a39143a471a371437197417341)) = box27686_26_gram541_run0 := by decide +kernel

private theorem box27686_26_gram541_run : box27686_26_gram540_left.bind (run row27686Orientation.signs 19 0x32709840974080a3849380918471a041983184317031403187a39143a471a371437197417341) = box27686_26_gram541_run0 :=
  box27686_26_gram541_run0_eq

private def box27686_26_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram541_run0 0 0 1 10 (148671205520145) false).map Grid.toRows)
private def box27686_26_gram541_left : Option (Grid 12) := box27686_26_gram541_leftRows.map Grid.ofRows
private theorem box27686_26_gram541_left_eq : splitChild? row27686Orientation.signs box27686_26_gram541_run0 0 0 1 10 (148671205520145) false = box27686_26_gram541_left := by decide +kernel

private def box27686_26_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram541_run0 0 0 1 10 (148671205520145) true).map Grid.toRows)
private def box27686_26_gram541_right : Option (Grid 12) := box27686_26_gram541_rightRows.map Grid.ofRows
private theorem box27686_26_gram541_right_eq : splitChild? row27686Orientation.signs box27686_26_gram541_run0 0 0 1 10 (148671205520145) true = box27686_26_gram541_right := by decide +kernel

private def box27686_26_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram541_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram542_run0 : Option (Grid 12) := box27686_26_gram542_run0Rows.map Grid.ofRows
private theorem box27686_26_gram542_run0_eq : (box27686_26_gram541_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram542_run0 := by decide +kernel

private theorem box27686_26_gram542_run : box27686_26_gram541_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram542_run0 :=
  box27686_26_gram542_run0_eq

private def box27686_26_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram542_run0 0 0 1 7 (-108739361865502) false).map Grid.toRows)
private def box27686_26_gram542_left : Option (Grid 12) := box27686_26_gram542_leftRows.map Grid.ofRows
private theorem box27686_26_gram542_left_eq : splitChild? row27686Orientation.signs box27686_26_gram542_run0 0 0 1 7 (-108739361865502) false = box27686_26_gram542_left := by decide +kernel

private def box27686_26_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram542_run0 0 0 1 7 (-108739361865502) true).map Grid.toRows)
private def box27686_26_gram542_right : Option (Grid 12) := box27686_26_gram542_rightRows.map Grid.ofRows
private theorem box27686_26_gram542_right_eq : splitChild? row27686Orientation.signs box27686_26_gram542_run0 0 0 1 7 (-108739361865502) true = box27686_26_gram542_right := by decide +kernel

private def box27686_26_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram542_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8b398b1988173ba813270a940b1988793b1939873527391738173a0735371a0417031327097409140b39887a38793a9839873a471a37173417031))).map Grid.toRows)
private def box27686_26_gram543_run0 : Option (Grid 12) := box27686_26_gram543_run0Rows.map Grid.ofRows
private theorem box27686_26_gram543_run0_eq : (box27686_26_gram542_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8b398b1988173ba813270a940b1988793b1939873527391738173a0735371a0417031327097409140b39887a38793a9839873a471a37173417031)) = box27686_26_gram543_run0 := by decide +kernel

private def box27686_26_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram543_run0.bind (run row27686Orientation.signs 5 0xb265b573b273b753b781))).map Grid.toRows)
private def box27686_26_gram543_run32 : Option (Grid 12) := box27686_26_gram543_run32Rows.map Grid.ofRows
private theorem box27686_26_gram543_run32_eq : (box27686_26_gram543_run0.bind (run row27686Orientation.signs 5 0xb265b573b273b753b781)) = box27686_26_gram543_run32 := by decide +kernel

private theorem box27686_26_gram543_run : box27686_26_gram542_left.bind (run row27686Orientation.signs 37 0xb265b573b273b753b781b3a9a9b8b7a8b398b1988173ba813270a940b1988793b1939873527391738173a0735371a0417031327097409140b39887a38793a9839873a471a37173417031) = box27686_26_gram543_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b573b273b753b781b3a9a9b8b7a8b398b1988173ba813270a940b1988793b1939873527391738173a0735371a0417031327097409140b39887a38793a9839873a471a37173417031 box27686_26_gram543_run0_eq (box27686_26_gram543_run32_eq)

def box27686_26_gram543 : Tree 12 := .close 37 0xb265b573b273b753b781b3a9a9b8b7a8b398b1988173ba813270a940b1988793b1939873527391738173a0735371a0417031327097409140b39887a38793a9839873a471a37173417031
private theorem box27686_26_gram543_checked : box27686_26_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram542_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram543_run (by decide +kernel)

private def box27686_26_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram542_right.bind (run row27686Orientation.signs 32 0xb7a3ba73b753b791b3a9a9b8b375b175b7a3b793b573b352b781ba90b398b198b265b065b794b1848493b193b0839873b573527391736052504197313270a94097409140b398b794b78398735273a0739043a0419731703150314031327097409140b39887a387939873904375a154a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_26_gram544_run0 : Option (Grid 12) := box27686_26_gram544_run0Rows.map Grid.ofRows
private theorem box27686_26_gram544_run0_eq : (box27686_26_gram542_right.bind (run row27686Orientation.signs 32 0xb7a3ba73b753b791b3a9a9b8b375b175b7a3b793b573b352b781ba90b398b198b265b065b794b1848493b193b0839873b573527391736052504197313270a94097409140b398b794b78398735273a0739043a0419731703150314031327097409140b39887a387939873904375a154a1a471a3715371437173417031)) = box27686_26_gram544_run0 := by decide +kernel

private def box27686_26_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram544_run0.bind (run row27686Orientation.signs 30 0xb7a3ba73b753b791b3a9a9b8b375b175b7a3b793b573b352b781ba90b398b198b265b065b794b1848493b193b0839873b57352739173605250419731))).map Grid.toRows)
private def box27686_26_gram544_run32 : Option (Grid 12) := box27686_26_gram544_run32Rows.map Grid.ofRows
private theorem box27686_26_gram544_run32_eq : (box27686_26_gram544_run0.bind (run row27686Orientation.signs 30 0xb7a3ba73b753b791b3a9a9b8b375b175b7a3b793b573b352b781ba90b398b198b265b065b794b1848493b193b0839873b57352739173605250419731)) = box27686_26_gram544_run32 := by decide +kernel

private theorem box27686_26_gram544_run : box27686_26_gram542_right.bind (run row27686Orientation.signs 62 0xb7a3ba73b753b791b3a9a9b8b375b175b7a3b793b573b352b781ba90b398b198b265b065b794b1848493b193b0839873b573527391736052504197313270a94097409140b398b794b78398735273a0739043a0419731703150314031327097409140b39887a387939873904375a154a1a471a3715371437173417031) = box27686_26_gram544_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb7a3ba73b753b791b3a9a9b8b375b175b7a3b793b573b352b781ba90b398b198b265b065b794b1848493b193b0839873b573527391736052504197313270a94097409140b398b794b78398735273a0739043a0419731703150314031327097409140b39887a387939873904375a154a1a471a3715371437173417031 box27686_26_gram544_run0_eq (box27686_26_gram544_run32_eq)

def box27686_26_gram544 : Tree 12 := .close 62 0xb7a3ba73b753b791b3a9a9b8b375b175b7a3b793b573b352b781ba90b398b198b265b065b794b1848493b193b0839873b573527391736052504197313270a94097409140b398b794b78398735273a0739043a0419731703150314031327097409140b39887a387939873904375a154a1a471a3715371437173417031
private theorem box27686_26_gram544_checked : box27686_26_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram542_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram544_run (by decide +kernel)

def box27686_26_gram542 : Tree 12 := .split 1 0x75a1 1 7 (-108739361865502) box27686_26_gram543 box27686_26_gram544
private theorem box27686_26_gram542_checked : box27686_26_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram542_run box27686_26_gram542_left_eq box27686_26_gram542_right_eq box27686_26_gram543_checked box27686_26_gram544_checked

private def box27686_26_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram541_right.bind (run row27686Orientation.signs 11 0x9140b3989083987380919731914087a380a3a371a041))).map Grid.toRows)
private def box27686_26_gram545_run0 : Option (Grid 12) := box27686_26_gram545_run0Rows.map Grid.ofRows
private theorem box27686_26_gram545_run0_eq : (box27686_26_gram541_right.bind (run row27686Orientation.signs 11 0x9140b3989083987380919731914087a380a3a371a041)) = box27686_26_gram545_run0 := by decide +kernel

private theorem box27686_26_gram545_run : box27686_26_gram541_right.bind (run row27686Orientation.signs 11 0x9140b3989083987380919731914087a380a3a371a041) = box27686_26_gram545_run0 :=
  box27686_26_gram545_run0_eq

private def box27686_26_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram545_run0 0 0 1 7 (-108739361865502) false).map Grid.toRows)
private def box27686_26_gram545_left : Option (Grid 12) := box27686_26_gram545_leftRows.map Grid.ofRows
private theorem box27686_26_gram545_left_eq : splitChild? row27686Orientation.signs box27686_26_gram545_run0 0 0 1 7 (-108739361865502) false = box27686_26_gram545_left := by decide +kernel

private def box27686_26_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram545_run0 0 0 1 7 (-108739361865502) true).map Grid.toRows)
private def box27686_26_gram545_right : Option (Grid 12) := box27686_26_gram545_rightRows.map Grid.ofRows
private theorem box27686_26_gram545_right_eq : splitChild? row27686Orientation.signs box27686_26_gram545_run0 0 0 1 7 (-108739361865502) true = box27686_26_gram545_right := by decide +kernel

private def box27686_26_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram545_left.bind (run row27686Orientation.signs 32 0xb753b732b3a9a9b8b7a8b375b265a9739873b5735273ba81b78153713270a9409740b398b198b7948793b193a9739873a0419731a0317031403197409140b3a89143904375a1a371437173417031))).map Grid.toRows)
private def box27686_26_gram546_run0 : Option (Grid 12) := box27686_26_gram546_run0Rows.map Grid.ofRows
private theorem box27686_26_gram546_run0_eq : (box27686_26_gram545_left.bind (run row27686Orientation.signs 32 0xb753b732b3a9a9b8b7a8b375b265a9739873b5735273ba81b78153713270a9409740b398b198b7948793b193a9739873a0419731a0317031403197409140b3a89143904375a1a371437173417031)) = box27686_26_gram546_run0 := by decide +kernel

private def box27686_26_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram546_run0.bind (run row27686Orientation.signs 7 0xb753b732b3a9a9b8b7a8b375b265))).map Grid.toRows)
private def box27686_26_gram546_run32 : Option (Grid 12) := box27686_26_gram546_run32Rows.map Grid.ofRows
private theorem box27686_26_gram546_run32_eq : (box27686_26_gram546_run0.bind (run row27686Orientation.signs 7 0xb753b732b3a9a9b8b7a8b375b265)) = box27686_26_gram546_run32 := by decide +kernel

private theorem box27686_26_gram546_run : box27686_26_gram545_left.bind (run row27686Orientation.signs 39 0xb753b732b3a9a9b8b7a8b375b265a9739873b5735273ba81b78153713270a9409740b398b198b7948793b193a9739873a0419731a0317031403197409140b3a89143904375a1a371437173417031) = box27686_26_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b732b3a9a9b8b7a8b375b265a9739873b5735273ba81b78153713270a9409740b398b198b7948793b193a9739873a0419731a0317031403197409140b3a89143904375a1a371437173417031 box27686_26_gram546_run0_eq (box27686_26_gram546_run32_eq)

def box27686_26_gram546 : Tree 12 := .close 39 0xb753b732b3a9a9b8b7a8b375b265a9739873b5735273ba81b78153713270a9409740b398b198b7948793b193a9739873a0419731a0317031403197409140b3a89143904375a1a371437173417031
private theorem box27686_26_gram546_checked : box27686_26_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram546_run (by decide +kernel)

private def box27686_26_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram545_right.bind (run row27686Orientation.signs 32 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573a273527391732173a073605254715371a04170315031403132709740b3a8b398b79487a381a3a983b7839873527387a175a1a471a37153714371734197317031))).map Grid.toRows)
private def box27686_26_gram547_run0 : Option (Grid 12) := box27686_26_gram547_run0Rows.map Grid.ofRows
private theorem box27686_26_gram547_run0_eq : (box27686_26_gram545_right.bind (run row27686Orientation.signs 32 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573a273527391732173a073605254715371a04170315031403132709740b3a8b398b79487a381a3a983b7839873527387a175a1a471a37153714371734197317031)) = box27686_26_gram547_run0 := by decide +kernel

private def box27686_26_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram547_run0.bind (run row27686Orientation.signs 32 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573))).map Grid.toRows)
private def box27686_26_gram547_run32 : Option (Grid 12) := box27686_26_gram547_run32Rows.map Grid.ofRows
private theorem box27686_26_gram547_run32_eq : (box27686_26_gram547_run0.bind (run row27686Orientation.signs 32 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573)) = box27686_26_gram547_run32 := by decide +kernel

private def box27686_26_gram547_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram547_run32.bind (run row27686Orientation.signs 26 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a27382735273))).map Grid.toRows)
private def box27686_26_gram547_run64 : Option (Grid 12) := box27686_26_gram547_run64Rows.map Grid.ofRows
private theorem box27686_26_gram547_run64_eq : (box27686_26_gram547_run32.bind (run row27686Orientation.signs 26 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a27382735273)) = box27686_26_gram547_run64 := by decide +kernel

private theorem box27686_26_gram547_run : box27686_26_gram545_right.bind (run row27686Orientation.signs 90 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573a273527391732173a073605254715371a04170315031403132709740b3a8b398b79487a381a3a983b7839873527387a175a1a471a37153714371734197317031) = box27686_26_gram547_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573a273527391732173a073605254715371a04170315031403132709740b3a8b398b79487a381a3a983b7839873527387a175a1a471a37153714371734197317031 box27686_26_gram547_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573 box27686_26_gram547_run32_eq (box27686_26_gram547_run64_eq))

def box27686_26_gram547 : Tree 12 := .close 90 0xb06260525081b2615031b19085b9b0a9a9b895b8b2a852b6b1a561a5b065b2a3b0a390a3a9739873b57395738573a273827352732173a65363526052b73282a1ba81b78185715371504132a0a94097406320b7a8b398b198b265b08475a390a380a38793b4938493b193ba83b083a9739873b573a273527391732173a073605254715371a04170315031403132709740b3a8b398b79487a381a3a983b7839873527387a175a1a471a37153714371734197317031
private theorem box27686_26_gram547_checked : box27686_26_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram547_run (by decide +kernel)

def box27686_26_gram545 : Tree 12 := .split 11 0x9140b3989083987380919731914087a380a3a371a041 1 7 (-108739361865502) box27686_26_gram546 box27686_26_gram547
private theorem box27686_26_gram545_checked : box27686_26_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram545_run box27686_26_gram545_left_eq box27686_26_gram545_right_eq box27686_26_gram546_checked box27686_26_gram547_checked

def box27686_26_gram541 : Tree 12 := .split 19 0x32709840974080a3849380918471a041983184317031403187a39143a471a371437197417341 1 10 (148671205520145) box27686_26_gram542 box27686_26_gram545
private theorem box27686_26_gram541_checked : box27686_26_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram541_run box27686_26_gram541_left_eq box27686_26_gram541_right_eq box27686_26_gram542_checked box27686_26_gram545_checked

private def box27686_26_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram540_right.bind (run row27686Orientation.signs 18 0x503132708493a07398539543847154715371843170314031923087a375a1a37143717341))).map Grid.toRows)
private def box27686_26_gram548_run0 : Option (Grid 12) := box27686_26_gram548_run0Rows.map Grid.ofRows
private theorem box27686_26_gram548_run0_eq : (box27686_26_gram540_right.bind (run row27686Orientation.signs 18 0x503132708493a07398539543847154715371843170314031923087a375a1a37143717341)) = box27686_26_gram548_run0 := by decide +kernel

private theorem box27686_26_gram548_run : box27686_26_gram540_right.bind (run row27686Orientation.signs 18 0x503132708493a07398539543847154715371843170314031923087a375a1a37143717341) = box27686_26_gram548_run0 :=
  box27686_26_gram548_run0_eq

private def box27686_26_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram548_run0 0 0 1 10 (148671205520145) false).map Grid.toRows)
private def box27686_26_gram548_left : Option (Grid 12) := box27686_26_gram548_leftRows.map Grid.ofRows
private theorem box27686_26_gram548_left_eq : splitChild? row27686Orientation.signs box27686_26_gram548_run0 0 0 1 10 (148671205520145) false = box27686_26_gram548_left := by decide +kernel

private def box27686_26_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram548_run0 0 0 1 10 (148671205520145) true).map Grid.toRows)
private def box27686_26_gram548_right : Option (Grid 12) := box27686_26_gram548_rightRows.map Grid.ofRows
private theorem box27686_26_gram548_right_eq : splitChild? row27686Orientation.signs box27686_26_gram548_run0 0 0 1 10 (148671205520145) true = box27686_26_gram548_right := by decide +kernel

private def box27686_26_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram548_left.bind (run row27686Orientation.signs 10 0x527332a0a27332a0984080a3a27387a175a1a031))).map Grid.toRows)
private def box27686_26_gram549_run0 : Option (Grid 12) := box27686_26_gram549_run0Rows.map Grid.ofRows
private theorem box27686_26_gram549_run0_eq : (box27686_26_gram548_left.bind (run row27686Orientation.signs 10 0x527332a0a27332a0984080a3a27387a175a1a031)) = box27686_26_gram549_run0 := by decide +kernel

private theorem box27686_26_gram549_run : box27686_26_gram548_left.bind (run row27686Orientation.signs 10 0x527332a0a27332a0984080a3a27387a175a1a031) = box27686_26_gram549_run0 :=
  box27686_26_gram549_run0_eq

private def box27686_26_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram549_run0 0 0 1 7 (-89760525612072) false).map Grid.toRows)
private def box27686_26_gram549_left : Option (Grid 12) := box27686_26_gram549_leftRows.map Grid.ofRows
private theorem box27686_26_gram549_left_eq : splitChild? row27686Orientation.signs box27686_26_gram549_run0 0 0 1 7 (-89760525612072) false = box27686_26_gram549_left := by decide +kernel

private def box27686_26_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram549_run0 0 0 1 7 (-89760525612072) true).map Grid.toRows)
private def box27686_26_gram549_right : Option (Grid 12) := box27686_26_gram549_rightRows.map Grid.ofRows
private theorem box27686_26_gram549_right_eq : splitChild? row27686Orientation.signs box27686_26_gram549_run0 0 0 1 7 (-89760525612072) true = box27686_26_gram549_right := by decide +kernel

private def box27686_26_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram549_left.bind (run row27686Orientation.signs 32 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041973132a0a940974091406320b398b7949873a2735273a07390435471a041703140313270974087a3b7839043605275a1a471a371637153714371974173417031))).map Grid.toRows)
private def box27686_26_gram550_run0 : Option (Grid 12) := box27686_26_gram550_run0Rows.map Grid.ofRows
private theorem box27686_26_gram550_run0_eq : (box27686_26_gram549_left.bind (run row27686Orientation.signs 32 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041973132a0a940974091406320b398b7949873a2735273a07390435471a041703140313270974087a3b7839043605275a1a471a371637153714371974173417031)) = box27686_26_gram550_run0 := by decide +kernel

private def box27686_26_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram550_run0.bind (run row27686Orientation.signs 32 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041))).map Grid.toRows)
private def box27686_26_gram550_run32 : Option (Grid 12) := box27686_26_gram550_run32Rows.map Grid.ofRows
private theorem box27686_26_gram550_run32_eq : (box27686_26_gram550_run0.bind (run row27686Orientation.signs 32 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041)) = box27686_26_gram550_run32 := by decide +kernel

private def box27686_26_gram550_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram550_run32.bind (run row27686Orientation.signs 3 0x5072758185b9))).map Grid.toRows)
private def box27686_26_gram550_run64 : Option (Grid 12) := box27686_26_gram550_run64Rows.map Grid.ofRows
private theorem box27686_26_gram550_run64_eq : (box27686_26_gram550_run32.bind (run row27686Orientation.signs 3 0x5072758185b9)) = box27686_26_gram550_run64 := by decide +kernel

private theorem box27686_26_gram550_run : box27686_26_gram549_left.bind (run row27686Orientation.signs 67 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041973132a0a940974091406320b398b7949873a2735273a07390435471a041703140313270974087a3b7839043605275a1a471a371637153714371974173417031) = box27686_26_gram550_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041973132a0a940974091406320b398b7949873a2735273a07390435471a041703140313270974087a3b7839043605275a1a471a371637153714371974173417031 box27686_26_gram550_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041 box27686_26_gram550_run32_eq (box27686_26_gram550_run64_eq))

def box27686_26_gram550 : Tree 12 := .close 67 0x5072758185b995b652969673b5738173b7927692956263527632962132a09610b39861a5b265b79492a387939873b5739573a2739273527391732173a6536352605285715041973132a0a940974091406320b398b7949873a2735273a07390435471a041703140313270974087a3b7839043605275a1a471a371637153714371974173417031
private theorem box27686_26_gram550_checked : box27686_26_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram549_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram550_run (by decide +kernel)

private def box27686_26_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram549_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2735273635295719731a940974091409610321061a590a3927352732173a073a653635260529731a03170315031403132a0a940213063203210a27352732173a07391439043605275a1a471a371637153714371734170312130))).map Grid.toRows)
private def box27686_26_gram551_run0 : Option (Grid 12) := box27686_26_gram551_run0Rows.map Grid.ofRows
private theorem box27686_26_gram551_run0_eq : (box27686_26_gram549_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2735273635295719731a940974091409610321061a590a3927352732173a073a653635260529731a03170315031403132a0a940213063203210a27352732173a07391439043605275a1a471a371637153714371734170312130)) = box27686_26_gram551_run0 := by decide +kernel

private def box27686_26_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram551_run0.bind (run row27686Orientation.signs 19 0x529696a5a67592a3a6939573a2735273635295719731a940974091409610321061a590a39273))).map Grid.toRows)
private def box27686_26_gram551_run32 : Option (Grid 12) := box27686_26_gram551_run32Rows.map Grid.ofRows
private theorem box27686_26_gram551_run32_eq : (box27686_26_gram551_run0.bind (run row27686Orientation.signs 19 0x529696a5a67592a3a6939573a2735273635295719731a940974091409610321061a590a39273)) = box27686_26_gram551_run32 := by decide +kernel

private theorem box27686_26_gram551_run : box27686_26_gram549_right.bind (run row27686Orientation.signs 51 0x529696a5a67592a3a6939573a2735273635295719731a940974091409610321061a590a3927352732173a073a653635260529731a03170315031403132a0a940213063203210a27352732173a07391439043605275a1a471a371637153714371734170312130) = box27686_26_gram551_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x529696a5a67592a3a6939573a2735273635295719731a940974091409610321061a590a3927352732173a073a653635260529731a03170315031403132a0a940213063203210a27352732173a07391439043605275a1a471a371637153714371734170312130 box27686_26_gram551_run0_eq (box27686_26_gram551_run32_eq)

def box27686_26_gram551 : Tree 12 := .close 51 0x529696a5a67592a3a6939573a2735273635295719731a940974091409610321061a590a3927352732173a073a653635260529731a03170315031403132a0a940213063203210a27352732173a07391439043605275a1a471a371637153714371734170312130
private theorem box27686_26_gram551_checked : box27686_26_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram549_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram551_run (by decide +kernel)

def box27686_26_gram549 : Tree 12 := .split 10 0x527332a0a27332a0984080a3a27387a175a1a031 1 7 (-89760525612072) box27686_26_gram550 box27686_26_gram551
private theorem box27686_26_gram549_checked : box27686_26_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram548_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram549_run box27686_26_gram549_left_eq box27686_26_gram549_right_eq box27686_26_gram550_checked box27686_26_gram551_checked

private def box27686_26_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram548_right.bind (run row27686Orientation.signs 32 0x95629652964264a1957192a042a06450a940974042a775a352a390a350a3a2735273a0735073a94391436052a4715471a37153714371645173419731a031703132a071a3a2735273a07375a173a1a371a931))).map Grid.toRows)
private def box27686_26_gram552_run0 : Option (Grid 12) := box27686_26_gram552_run0Rows.map Grid.ofRows
private theorem box27686_26_gram552_run0_eq : (box27686_26_gram548_right.bind (run row27686Orientation.signs 32 0x95629652964264a1957192a042a06450a940974042a775a352a390a350a3a2735273a0735073a94391436052a4715471a37153714371645173419731a031703132a071a3a2735273a07375a173a1a371a931)) = box27686_26_gram552_run0 := by decide +kernel

private def box27686_26_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram552_run0.bind (run row27686Orientation.signs 9 0x95629652964264a1957192a042a06450a940))).map Grid.toRows)
private def box27686_26_gram552_run32 : Option (Grid 12) := box27686_26_gram552_run32Rows.map Grid.ofRows
private theorem box27686_26_gram552_run32_eq : (box27686_26_gram552_run0.bind (run row27686Orientation.signs 9 0x95629652964264a1957192a042a06450a940)) = box27686_26_gram552_run32 := by decide +kernel

private theorem box27686_26_gram552_run : box27686_26_gram548_right.bind (run row27686Orientation.signs 41 0x95629652964264a1957192a042a06450a940974042a775a352a390a350a3a2735273a0735073a94391436052a4715471a37153714371645173419731a031703132a071a3a2735273a07375a173a1a371a931) = box27686_26_gram552_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x95629652964264a1957192a042a06450a940974042a775a352a390a350a3a2735273a0735073a94391436052a4715471a37153714371645173419731a031703132a071a3a2735273a07375a173a1a371a931 box27686_26_gram552_run0_eq (box27686_26_gram552_run32_eq)

def box27686_26_gram552 : Tree 12 := .close 41 0x95629652964264a1957192a042a06450a940974042a775a352a390a350a3a2735273a0735073a94391436052a4715471a37153714371645173419731a031703132a071a3a2735273a07375a173a1a371a931
private theorem box27686_26_gram552_checked : box27686_26_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram548_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram552_run (by decide +kernel)

def box27686_26_gram548 : Tree 12 := .split 18 0x503132708493a07398539543847154715371843170314031923087a375a1a37143717341 1 10 (148671205520145) box27686_26_gram549 box27686_26_gram552
private theorem box27686_26_gram548_checked : box27686_26_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram548_run box27686_26_gram548_left_eq box27686_26_gram548_right_eq box27686_26_gram549_checked box27686_26_gram552_checked

def box27686_26_gram540 : Tree 12 := .split 0 0x0 1 7 (-99249943738787) box27686_26_gram541 box27686_26_gram548
theorem box27686_26_gram540_checked : box27686_26_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram522_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram540_run box27686_26_gram540_left_eq box27686_26_gram540_right_eq box27686_26_gram541_checked box27686_26_gram548_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
