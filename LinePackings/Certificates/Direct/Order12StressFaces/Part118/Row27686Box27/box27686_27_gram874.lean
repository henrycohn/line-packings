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
private def box27686_27_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram592_right.bind (run row27686Orientation.signs 8 0x73a1a17343a771a382a1a471a351a931))).map Grid.toRows)
private def box27686_27_gram874_run0 : Option (Grid 12) := box27686_27_gram874_run0Rows.map Grid.ofRows
private theorem box27686_27_gram874_run0_eq : (box27686_27_gram592_right.bind (run row27686Orientation.signs 8 0x73a1a17343a771a382a1a471a351a931)) = box27686_27_gram874_run0 := by decide +kernel

private theorem box27686_27_gram874_run : box27686_27_gram592_right.bind (run row27686Orientation.signs 8 0x73a1a17343a771a382a1a471a351a931) = box27686_27_gram874_run0 :=
  box27686_27_gram874_run0_eq

private def box27686_27_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram874_run0 0 0 3 7 (1070748092297) false).map Grid.toRows)
private def box27686_27_gram874_left : Option (Grid 12) := box27686_27_gram874_leftRows.map Grid.ofRows
private theorem box27686_27_gram874_left_eq : splitChild? row27686Orientation.signs box27686_27_gram874_run0 0 0 3 7 (1070748092297) false = box27686_27_gram874_left := by decide +kernel

private def box27686_27_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram874_run0 0 0 3 7 (1070748092297) true).map Grid.toRows)
private def box27686_27_gram874_right : Option (Grid 12) := box27686_27_gram874_rightRows.map Grid.ofRows
private theorem box27686_27_gram874_right_eq : splitChild? row27686Orientation.signs box27686_27_gram874_run0 0 0 3 7 (1070748092297) true = box27686_27_gram874_right := by decide +kernel

private def box27686_27_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram874_left.bind (run row27686Orientation.signs 32 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a175a173a1a4714371a341a031703140313270a94097409810b3a887a380a3a173a073914373a180a1a471a371437197417031403171a3a173a073914343717031))).map Grid.toRows)
private def box27686_27_gram875_run0 : Option (Grid 12) := box27686_27_gram875_run0Rows.map Grid.ofRows
private theorem box27686_27_gram875_run0_eq : (box27686_27_gram874_left.bind (run row27686Orientation.signs 32 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a175a173a1a4714371a341a031703140313270a94097409810b3a887a380a3a173a073914373a180a1a471a371437197417031403171a3a173a073914343717031)) = box27686_27_gram875_run0 := by decide +kernel

private def box27686_27_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram875_run0.bind (run row27686Orientation.signs 32 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a1))).map Grid.toRows)
private def box27686_27_gram875_run32 : Option (Grid 12) := box27686_27_gram875_run32Rows.map Grid.ofRows
private theorem box27686_27_gram875_run32_eq : (box27686_27_gram875_run0.bind (run row27686Orientation.signs 32 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a1)) = box27686_27_gram875_run32 := by decide +kernel

private def box27686_27_gram875_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram875_run32.bind (run row27686Orientation.signs 32 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3))).map Grid.toRows)
private def box27686_27_gram875_run64 : Option (Grid 12) := box27686_27_gram875_run64Rows.map Grid.ofRows
private theorem box27686_27_gram875_run64_eq : (box27686_27_gram875_run32.bind (run row27686Orientation.signs 32 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3)) = box27686_27_gram875_run64 := by decide +kernel

private def box27686_27_gram875_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram875_run64.bind (run row27686Orientation.signs 1 0xb253))).map Grid.toRows)
private def box27686_27_gram875_run96 : Option (Grid 12) := box27686_27_gram875_run96Rows.map Grid.ofRows
private theorem box27686_27_gram875_run96_eq : (box27686_27_gram875_run64.bind (run row27686Orientation.signs 1 0xb253)) = box27686_27_gram875_run96 := by decide +kernel

private theorem box27686_27_gram875_run : box27686_27_gram874_left.bind (run row27686Orientation.signs 97 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a175a173a1a4714371a341a031703140313270a94097409810b3a887a380a3a173a073914373a180a1a471a371437197417031403171a3a173a073914343717031) = box27686_27_gram875_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a175a173a1a4714371a341a031703140313270a94097409810b3a887a380a3a173a073914373a180a1a471a371437197417031403171a3a173a073914343717031 box27686_27_gram875_run0_eq (run_from_eq row27686Orientation.signs 32 33 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a1 box27686_27_gram875_run32_eq (run_from_eq row27686Orientation.signs 32 1 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3 box27686_27_gram875_run64_eq (box27686_27_gram875_run96_eq)))

def box27686_27_gram875 : Tree 12 := .close 97 0xb253b5623270b3a9a9b8b2a8b398b375b2659873b573a273527375a173a182a1ba81b7815371a341703132a082703270a9409740b7a8b398b19887a375a390a380a3b1939873a273a173a0738073914387a175a173a1ba81a47153714371a341a0317031403132a0a9409740b39887a381a371a390a3b19398738273a173914387a175a173a1a4714371a341a031703140313270a94097409810b3a887a380a3a173a073914373a180a1a471a371437197417031403171a3a173a073914343717031
private theorem box27686_27_gram875_checked : box27686_27_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram874_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram875_run (by decide +kernel)

private def box27686_27_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram874_right.bind (run row27686Orientation.signs 3 0x507375a37031))).map Grid.toRows)
private def box27686_27_gram876_run0 : Option (Grid 12) := box27686_27_gram876_run0Rows.map Grid.ofRows
private theorem box27686_27_gram876_run0_eq : (box27686_27_gram874_right.bind (run row27686Orientation.signs 3 0x507375a37031)) = box27686_27_gram876_run0 := by decide +kernel

private theorem box27686_27_gram876_run : box27686_27_gram874_right.bind (run row27686Orientation.signs 3 0x507375a37031) = box27686_27_gram876_run0 :=
  box27686_27_gram876_run0_eq

private def box27686_27_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram876_run0 0 0 1 10 (175766386385919) false).map Grid.toRows)
private def box27686_27_gram876_left : Option (Grid 12) := box27686_27_gram876_leftRows.map Grid.ofRows
private theorem box27686_27_gram876_left_eq : splitChild? row27686Orientation.signs box27686_27_gram876_run0 0 0 1 10 (175766386385919) false = box27686_27_gram876_left := by decide +kernel

private def box27686_27_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram876_run0 0 0 1 10 (175766386385919) true).map Grid.toRows)
private def box27686_27_gram876_right : Option (Grid 12) := box27686_27_gram876_rightRows.map Grid.ofRows
private theorem box27686_27_gram876_right_eq : splitChild? row27686Orientation.signs box27686_27_gram876_run0 0 0 1 10 (175766386385919) true = box27686_27_gram876_right := by decide +kernel

private def box27686_27_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram876_left.bind (run row27686Orientation.signs 24 0xa341a0314031a94043a781a371a390a3a983a4714371a341a031403143a797a371a387a1a341a94043a7a471a051a031))).map Grid.toRows)
private def box27686_27_gram877_run0 : Option (Grid 12) := box27686_27_gram877_run0Rows.map Grid.ofRows
private theorem box27686_27_gram877_run0_eq : (box27686_27_gram876_left.bind (run row27686Orientation.signs 24 0xa341a0314031a94043a781a371a390a3a983a4714371a341a031403143a797a371a387a1a341a94043a7a471a051a031)) = box27686_27_gram877_run0 := by decide +kernel

private theorem box27686_27_gram877_run : box27686_27_gram876_left.bind (run row27686Orientation.signs 24 0xa341a0314031a94043a781a371a390a3a983a4714371a341a031403143a797a371a387a1a341a94043a7a471a051a031) = box27686_27_gram877_run0 :=
  box27686_27_gram877_run0_eq

private def box27686_27_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram877_run0 0 0 1 7 (-106726754755654) false).map Grid.toRows)
private def box27686_27_gram877_left : Option (Grid 12) := box27686_27_gram877_leftRows.map Grid.ofRows
private theorem box27686_27_gram877_left_eq : splitChild? row27686Orientation.signs box27686_27_gram877_run0 0 0 1 7 (-106726754755654) false = box27686_27_gram877_left := by decide +kernel

private def box27686_27_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram877_run0 0 0 1 7 (-106726754755654) true).map Grid.toRows)
private def box27686_27_gram877_right : Option (Grid 12) := box27686_27_gram877_rightRows.map Grid.ofRows
private theorem box27686_27_gram877_right_eq : splitChild? row27686Orientation.signs box27686_27_gram877_run0 0 0 1 7 (-106726754755654) true = box27686_27_gram877_right := by decide +kernel

private def box27686_27_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram877_left.bind (run row27686Orientation.signs 12 0x984097408471b3a887a380a3a34140318493a47143717031))).map Grid.toRows)
private def box27686_27_gram878_run0 : Option (Grid 12) := box27686_27_gram878_run0Rows.map Grid.ofRows
private theorem box27686_27_gram878_run0_eq : (box27686_27_gram877_left.bind (run row27686Orientation.signs 12 0x984097408471b3a887a380a3a34140318493a47143717031)) = box27686_27_gram878_run0 := by decide +kernel

private theorem box27686_27_gram878_run : box27686_27_gram877_left.bind (run row27686Orientation.signs 12 0x984097408471b3a887a380a3a34140318493a47143717031) = box27686_27_gram878_run0 :=
  box27686_27_gram878_run0_eq

private def box27686_27_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram878_run0 0 0 3 7 (10800790203066) false).map Grid.toRows)
private def box27686_27_gram878_left : Option (Grid 12) := box27686_27_gram878_leftRows.map Grid.ofRows
private theorem box27686_27_gram878_left_eq : splitChild? row27686Orientation.signs box27686_27_gram878_run0 0 0 3 7 (10800790203066) false = box27686_27_gram878_left := by decide +kernel

private def box27686_27_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram878_run0 0 0 3 7 (10800790203066) true).map Grid.toRows)
private def box27686_27_gram878_right : Option (Grid 12) := box27686_27_gram878_rightRows.map Grid.ofRows
private theorem box27686_27_gram878_right_eq : splitChild? row27686Orientation.signs box27686_27_gram878_run0 0 0 3 7 (10800790203066) true = box27686_27_gram878_right := by decide +kernel

private def box27686_27_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram878_left.bind (run row27686Orientation.signs 25 0x52b6b265b5735273b7a8b2a887a182a1ba81b398b198b1939873a27382739173327097409140b39887a375a390a398737031))).map Grid.toRows)
private def box27686_27_gram879_run0 : Option (Grid 12) := box27686_27_gram879_run0Rows.map Grid.ofRows
private theorem box27686_27_gram879_run0_eq : (box27686_27_gram878_left.bind (run row27686Orientation.signs 25 0x52b6b265b5735273b7a8b2a887a182a1ba81b398b198b1939873a27382739173327097409140b39887a375a390a398737031)) = box27686_27_gram879_run0 := by decide +kernel

private theorem box27686_27_gram879_run : box27686_27_gram878_left.bind (run row27686Orientation.signs 25 0x52b6b265b5735273b7a8b2a887a182a1ba81b398b198b1939873a27382739173327097409140b39887a375a390a398737031) = box27686_27_gram879_run0 :=
  box27686_27_gram879_run0_eq

def box27686_27_gram879 : Tree 12 := .close 25 0x52b6b265b5735273b7a8b2a887a182a1ba81b398b198b1939873a27382739173327097409140b39887a375a390a398737031
private theorem box27686_27_gram879_checked : box27686_27_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram878_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram879_run (by decide +kernel)

private def box27686_27_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram878_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b781b7a8b2a8b398b198ba93b193a9739873827352739173217387a1ba8132a09740b3a8b39887a375a381a390a3b193a9839873a273a341403132709740b3989873917343717031))).map Grid.toRows)
private def box27686_27_gram880_run0 : Option (Grid 12) := box27686_27_gram880_run0Rows.map Grid.ofRows
private theorem box27686_27_gram880_run0_eq : (box27686_27_gram878_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b781b7a8b2a8b398b198ba93b193a9739873827352739173217387a1ba8132a09740b3a8b39887a375a381a390a3b193a9839873a273a341403132709740b3989873917343717031)) = box27686_27_gram880_run0 := by decide +kernel

private def box27686_27_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram880_run0.bind (run row27686Orientation.signs 8 0xa15252b6b265b573b781b7a8b2a8b398))).map Grid.toRows)
private def box27686_27_gram880_run32 : Option (Grid 12) := box27686_27_gram880_run32Rows.map Grid.ofRows
private theorem box27686_27_gram880_run32_eq : (box27686_27_gram880_run0.bind (run row27686Orientation.signs 8 0xa15252b6b265b573b781b7a8b2a8b398)) = box27686_27_gram880_run32 := by decide +kernel

private theorem box27686_27_gram880_run : box27686_27_gram878_right.bind (run row27686Orientation.signs 40 0xa15252b6b265b573b781b7a8b2a8b398b198ba93b193a9739873827352739173217387a1ba8132a09740b3a8b39887a375a381a390a3b193a9839873a273a341403132709740b3989873917343717031) = box27686_27_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa15252b6b265b573b781b7a8b2a8b398b198ba93b193a9739873827352739173217387a1ba8132a09740b3a8b39887a375a381a390a3b193a9839873a273a341403132709740b3989873917343717031 box27686_27_gram880_run0_eq (box27686_27_gram880_run32_eq)

def box27686_27_gram880 : Tree 12 := .close 40 0xa15252b6b265b573b781b7a8b2a8b398b198ba93b193a9739873827352739173217387a1ba8132a09740b3a8b39887a375a381a390a3b193a9839873a273a341403132709740b3989873917343717031
private theorem box27686_27_gram880_checked : box27686_27_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram878_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram880_run (by decide +kernel)

def box27686_27_gram878 : Tree 12 := .split 12 0x984097408471b3a887a380a3a34140318493a47143717031 3 7 (10800790203066) box27686_27_gram879 box27686_27_gram880
private theorem box27686_27_gram878_checked : box27686_27_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram877_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram878_run box27686_27_gram878_left_eq box27686_27_gram878_right_eq box27686_27_gram879_checked box27686_27_gram880_checked

private def box27686_27_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram877_right.bind (run row27686Orientation.signs 32 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341a0317031403132a0a940984043a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a743a787a390a3a07387a173a1a47143717031))).map Grid.toRows)
private def box27686_27_gram881_run0 : Option (Grid 12) := box27686_27_gram881_run0Rows.map Grid.ofRows
private theorem box27686_27_gram881_run0_eq : (box27686_27_gram877_right.bind (run row27686Orientation.signs 32 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341a0317031403132a0a940984043a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a743a787a390a3a07387a173a1a47143717031)) = box27686_27_gram881_run0 := by decide +kernel

private def box27686_27_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram881_run0.bind (run row27686Orientation.signs 32 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341))).map Grid.toRows)
private def box27686_27_gram881_run32 : Option (Grid 12) := box27686_27_gram881_run32Rows.map Grid.ofRows
private theorem box27686_27_gram881_run32_eq : (box27686_27_gram881_run0.bind (run row27686Orientation.signs 32 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341)) = box27686_27_gram881_run32 := by decide +kernel

private def box27686_27_gram881_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram881_run32.bind (run row27686Orientation.signs 32 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93))).map Grid.toRows)
private def box27686_27_gram881_run64 : Option (Grid 12) := box27686_27_gram881_run64Rows.map Grid.ofRows
private theorem box27686_27_gram881_run64_eq : (box27686_27_gram881_run32.bind (run row27686Orientation.signs 32 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93)) = box27686_27_gram881_run64 := by decide +kernel

private def box27686_27_gram881_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram881_run64.bind (run row27686Orientation.signs 29 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7))).map Grid.toRows)
private def box27686_27_gram881_run96 : Option (Grid 12) := box27686_27_gram881_run96Rows.map Grid.ofRows
private theorem box27686_27_gram881_run96_eq : (box27686_27_gram881_run64.bind (run row27686Orientation.signs 29 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7)) = box27686_27_gram881_run96 := by decide +kernel

private theorem box27686_27_gram881_run : box27686_27_gram877_right.bind (run row27686Orientation.signs 125 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341a0317031403132a0a940984043a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a743a787a390a3a07387a173a1a47143717031) = box27686_27_gram881_run96 :=
  run_from_eq row27686Orientation.signs 32 93 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341a0317031403132a0a940984043a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a743a787a390a3a07387a173a1a47143717031 box27686_27_gram881_run0_eq (run_from_eq row27686Orientation.signs 32 61 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341 box27686_27_gram881_run32_eq (run_from_eq row27686Orientation.signs 32 29 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93 box27686_27_gram881_run64_eq (box27686_27_gram881_run96_eq)))

def box27686_27_gram881 : Tree 12 := .close 125 0x85b4b562b490b2a852b6b26590a3b57382735273b562b062605250a1ba81b781857184715471a341a031403132a0a940a9b8b2a8b398b19843a7b09752b6b26581a371a390a3ba93b493b193b573a27382735273917332a0a94098409740a9b8b7a8b3a8b2a8b398b09884a797a387a375a390a380a370a3ba93b083a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a8b39884a743a787a381a371a390a380a3a273a073807387a1a4718471a341a0317031403132a0a940984043a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a743a787a390a3a07387a173a1a47143717031
private theorem box27686_27_gram881_checked : box27686_27_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram877_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram881_run (by decide +kernel)

def box27686_27_gram877 : Tree 12 := .split 24 0xa341a0314031a94043a781a371a390a3a983a4714371a341a031403143a797a371a387a1a341a94043a7a471a051a031 1 7 (-106726754755654) box27686_27_gram878 box27686_27_gram881
private theorem box27686_27_gram877_checked : box27686_27_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram876_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram877_run box27686_27_gram877_left_eq box27686_27_gram877_right_eq box27686_27_gram878_checked box27686_27_gram881_checked

private def box27686_27_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram876_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram882_run0 : Option (Grid 12) := box27686_27_gram882_run0Rows.map Grid.ofRows
private theorem box27686_27_gram882_run0_eq : (box27686_27_gram876_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram882_run0 := by decide +kernel

private theorem box27686_27_gram882_run : box27686_27_gram876_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram882_run0 :=
  box27686_27_gram882_run0_eq

def box27686_27_gram882 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram882_checked : box27686_27_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram876_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram882_run (by decide +kernel)

def box27686_27_gram876 : Tree 12 := .split 3 0x507375a37031 1 10 (175766386385919) box27686_27_gram877 box27686_27_gram882
private theorem box27686_27_gram876_checked : box27686_27_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram874_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram876_run box27686_27_gram876_left_eq box27686_27_gram876_right_eq box27686_27_gram877_checked box27686_27_gram882_checked

def box27686_27_gram874 : Tree 12 := .split 8 0x73a1a17343a771a382a1a471a351a931 3 7 (1070748092297) box27686_27_gram875 box27686_27_gram876
theorem box27686_27_gram874_checked : box27686_27_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram592_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram874_run box27686_27_gram874_left_eq box27686_27_gram874_right_eq box27686_27_gram875_checked box27686_27_gram876_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
