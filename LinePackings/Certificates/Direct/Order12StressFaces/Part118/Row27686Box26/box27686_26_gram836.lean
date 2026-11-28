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
private def box27686_26_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram568_right.bind (run row27686Orientation.signs 8 0x73a1a173a93143a771a382a1a471a351))).map Grid.toRows)
private def box27686_26_gram836_run0 : Option (Grid 12) := box27686_26_gram836_run0Rows.map Grid.ofRows
private theorem box27686_26_gram836_run0_eq : (box27686_26_gram568_right.bind (run row27686Orientation.signs 8 0x73a1a173a93143a771a382a1a471a351)) = box27686_26_gram836_run0 := by decide +kernel

private theorem box27686_26_gram836_run : box27686_26_gram568_right.bind (run row27686Orientation.signs 8 0x73a1a173a93143a771a382a1a471a351) = box27686_26_gram836_run0 :=
  box27686_26_gram836_run0_eq

private def box27686_26_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram836_run0 0 0 3 7 (-684248878212) false).map Grid.toRows)
private def box27686_26_gram836_left : Option (Grid 12) := box27686_26_gram836_leftRows.map Grid.ofRows
private theorem box27686_26_gram836_left_eq : splitChild? row27686Orientation.signs box27686_26_gram836_run0 0 0 3 7 (-684248878212) false = box27686_26_gram836_left := by decide +kernel

private def box27686_26_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram836_run0 0 0 3 7 (-684248878212) true).map Grid.toRows)
private def box27686_26_gram836_right : Option (Grid 12) := box27686_26_gram836_rightRows.map Grid.ofRows
private theorem box27686_26_gram836_right_eq : splitChild? row27686Orientation.signs box27686_26_gram836_run0 0 0 3 7 (-684248878212) true = box27686_26_gram836_right := by decide +kernel

private def box27686_26_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram836_left.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a4714371a341a0317031403132a097409810b3a887a391a3a9839283a173a073914373a1a471a37143719741a03170314031327071a380a3a17391434371a0317031))).map Grid.toRows)
private def box27686_26_gram837_run0 : Option (Grid 12) := box27686_26_gram837_run0Rows.map Grid.ofRows
private theorem box27686_26_gram837_run0_eq : (box27686_26_gram836_left.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a4714371a341a0317031403132a097409810b3a887a391a3a9839283a173a073914373a1a471a37143719741a03170314031327071a380a3a17391434371a0317031)) = box27686_26_gram837_run0 := by decide +kernel

private def box27686_26_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram837_run0.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a471))).map Grid.toRows)
private def box27686_26_gram837_run32 : Option (Grid 12) := box27686_26_gram837_run32Rows.map Grid.ofRows
private theorem box27686_26_gram837_run32_eq : (box27686_26_gram837_run0.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a471)) = box27686_26_gram837_run32 := by decide +kernel

private def box27686_26_gram837_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram837_run32.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273))).map Grid.toRows)
private def box27686_26_gram837_run64 : Option (Grid 12) := box27686_26_gram837_run64Rows.map Grid.ofRows
private theorem box27686_26_gram837_run64_eq : (box27686_26_gram837_run32.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273)) = box27686_26_gram837_run64 := by decide +kernel

private def box27686_26_gram837_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram837_run64.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173))).map Grid.toRows)
private def box27686_26_gram837_run96 : Option (Grid 12) := box27686_26_gram837_run96Rows.map Grid.ofRows
private theorem box27686_26_gram837_run96_eq : (box27686_26_gram837_run64.bind (run row27686Orientation.signs 32 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173)) = box27686_26_gram837_run96 := by decide +kernel

private def box27686_26_gram837_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram837_run96.bind (run row27686Orientation.signs 8 0x97b5b795b78585b487a375a3b493b573))).map Grid.toRows)
private def box27686_26_gram837_run128 : Option (Grid 12) := box27686_26_gram837_run128Rows.map Grid.ofRows
private theorem box27686_26_gram837_run128_eq : (box27686_26_gram837_run96.bind (run row27686Orientation.signs 8 0x97b5b795b78585b487a375a3b493b573)) = box27686_26_gram837_run128 := by decide +kernel

private theorem box27686_26_gram837_run : box27686_26_gram836_left.bind (run row27686Orientation.signs 136 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a4714371a341a0317031403132a097409810b3a887a391a3a9839283a173a073914373a1a471a37143719741a03170314031327071a380a3a17391434371a0317031) = box27686_26_gram837_run128 :=
  run_from_eq row27686Orientation.signs 32 104 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a4714371a341a0317031403132a097409810b3a887a391a3a9839283a173a073914373a1a471a37143719741a03170314031327071a380a3a17391434371a0317031 box27686_26_gram837_run0_eq (run_from_eq row27686Orientation.signs 32 72 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a471 box27686_26_gram837_run32_eq (run_from_eq row27686Orientation.signs 32 40 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273 box27686_26_gram837_run64_eq (run_from_eq row27686Orientation.signs 32 8 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173 box27686_26_gram837_run96_eq (box27686_26_gram837_run128_eq))))

def box27686_26_gram837 : Tree 12 := .close 136 0x97b5b795b78585b487a375a3b493b5739573b792b56275a173a185718471547153714371a34192a0a940974095b8b7a8b2a8b398b375b26597a387a375a392a381a390a384939873b573a2735273a173a07387a185a175a173a182a1ba81b7818571a47153714371a341a0317031403132a082703270a9409740b7a8b398b19887a375a381a390a380a3b1939873a273a1739173a073807387a175a173a1ba81a47153714371a341a031703132a0a9409740b39887a381a3b19390839873a2738273a1739173a07375a173a180a1a4714371a341a0317031403132a097409810b3a887a391a3a9839283a173a073914373a1a471a37143719741a03170314031327071a380a3a17391434371a0317031
private theorem box27686_26_gram837_checked : box27686_26_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram836_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram837_run (by decide +kernel)

private theorem box27686_26_gram838_run : box27686_26_gram836_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram836_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram836_right

private def box27686_26_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram836_right 0 0 1 10 (176534135380192) false).map Grid.toRows)
private def box27686_26_gram838_left : Option (Grid 12) := box27686_26_gram838_leftRows.map Grid.ofRows
private theorem box27686_26_gram838_left_eq : splitChild? row27686Orientation.signs box27686_26_gram836_right 0 0 1 10 (176534135380192) false = box27686_26_gram838_left := by decide +kernel

private def box27686_26_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram836_right 0 0 1 10 (176534135380192) true).map Grid.toRows)
private def box27686_26_gram838_right : Option (Grid 12) := box27686_26_gram838_rightRows.map Grid.ofRows
private theorem box27686_26_gram838_right_eq : splitChild? row27686Orientation.signs box27686_26_gram836_right 0 0 1 10 (176534135380192) true = box27686_26_gram838_right := by decide +kernel

private def box27686_26_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram838_left.bind (run row27686Orientation.signs 9 0xb3a897a3a341a94087a1a4714371a03181a3))).map Grid.toRows)
private def box27686_26_gram839_run0 : Option (Grid 12) := box27686_26_gram839_run0Rows.map Grid.ofRows
private theorem box27686_26_gram839_run0_eq : (box27686_26_gram838_left.bind (run row27686Orientation.signs 9 0xb3a897a3a341a94087a1a4714371a03181a3)) = box27686_26_gram839_run0 := by decide +kernel

private theorem box27686_26_gram839_run : box27686_26_gram838_left.bind (run row27686Orientation.signs 9 0xb3a897a3a341a94087a1a4714371a03181a3) = box27686_26_gram839_run0 :=
  box27686_26_gram839_run0_eq

private def box27686_26_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram839_run0 0 0 1 7 (-105465922390720) false).map Grid.toRows)
private def box27686_26_gram839_left : Option (Grid 12) := box27686_26_gram839_leftRows.map Grid.ofRows
private theorem box27686_26_gram839_left_eq : splitChild? row27686Orientation.signs box27686_26_gram839_run0 0 0 1 7 (-105465922390720) false = box27686_26_gram839_left := by decide +kernel

private def box27686_26_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram839_run0 0 0 1 7 (-105465922390720) true).map Grid.toRows)
private def box27686_26_gram839_right : Option (Grid 12) := box27686_26_gram839_rightRows.map Grid.ofRows
private theorem box27686_26_gram839_right_eq : splitChild? row27686Orientation.signs box27686_26_gram839_run0 0 0 1 7 (-105465922390720) true = box27686_26_gram839_right := by decide +kernel

private def box27686_26_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram839_left.bind (run row27686Orientation.signs 10 0x984080a3847187a381a3a34140318493a4714371))).map Grid.toRows)
private def box27686_26_gram840_run0 : Option (Grid 12) := box27686_26_gram840_run0Rows.map Grid.ofRows
private theorem box27686_26_gram840_run0_eq : (box27686_26_gram839_left.bind (run row27686Orientation.signs 10 0x984080a3847187a381a3a34140318493a4714371)) = box27686_26_gram840_run0 := by decide +kernel

private theorem box27686_26_gram840_run : box27686_26_gram839_left.bind (run row27686Orientation.signs 10 0x984080a3847187a381a3a34140318493a4714371) = box27686_26_gram840_run0 :=
  box27686_26_gram840_run0_eq

private def box27686_26_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram840_run0 0 0 3 7 (9711416732552) false).map Grid.toRows)
private def box27686_26_gram840_left : Option (Grid 12) := box27686_26_gram840_leftRows.map Grid.ofRows
private theorem box27686_26_gram840_left_eq : splitChild? row27686Orientation.signs box27686_26_gram840_run0 0 0 3 7 (9711416732552) false = box27686_26_gram840_left := by decide +kernel

private def box27686_26_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram840_run0 0 0 3 7 (9711416732552) true).map Grid.toRows)
private def box27686_26_gram840_right : Option (Grid 12) := box27686_26_gram840_rightRows.map Grid.ofRows
private theorem box27686_26_gram840_right_eq : splitChild? row27686Orientation.signs box27686_26_gram840_run0 0 0 3 7 (9711416732552) true = box27686_26_gram840_right := by decide +kernel

private def box27686_26_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram840_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b781b7a8b2a8b398b198987352739173217382a1ba819740b19875a390a3b193a2738273b3a8b39898733270a9409740914087a3a073914343717031))).map Grid.toRows)
private def box27686_26_gram841_run0 : Option (Grid 12) := box27686_26_gram841_run0Rows.map Grid.ofRows
private theorem box27686_26_gram841_run0_eq : (box27686_26_gram840_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b781b7a8b2a8b398b198987352739173217382a1ba819740b19875a390a3b193a2738273b3a8b39898733270a9409740914087a3a073914343717031)) = box27686_26_gram841_run0 := by decide +kernel

private def box27686_26_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram841_run0.bind (run row27686Orientation.signs 1 0xa152))).map Grid.toRows)
private def box27686_26_gram841_run32 : Option (Grid 12) := box27686_26_gram841_run32Rows.map Grid.ofRows
private theorem box27686_26_gram841_run32_eq : (box27686_26_gram841_run0.bind (run row27686Orientation.signs 1 0xa152)) = box27686_26_gram841_run32 := by decide +kernel

private theorem box27686_26_gram841_run : box27686_26_gram840_left.bind (run row27686Orientation.signs 33 0xa15252b6b573b781b7a8b2a8b398b198987352739173217382a1ba819740b19875a390a3b193a2738273b3a8b39898733270a9409740914087a3a073914343717031) = box27686_26_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa15252b6b573b781b7a8b2a8b398b198987352739173217382a1ba819740b19875a390a3b193a2738273b3a8b39898733270a9409740914087a3a073914343717031 box27686_26_gram841_run0_eq (box27686_26_gram841_run32_eq)

def box27686_26_gram841 : Tree 12 := .close 33 0xa15252b6b573b781b7a8b2a8b398b198987352739173217382a1ba819740b19875a390a3b193a2738273b3a8b39898733270a9409740914087a3a073914343717031
private theorem box27686_26_gram841_checked : box27686_26_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram841_run (by decide +kernel)

private def box27686_26_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram840_right.bind (run row27686Orientation.signs 31 0xa15252b6b573b7a8b2a8b398ba81b781b198b1939873a273827352739173217387a197409140b3a8b39887a375a381a39873a34140313270974043717031))).map Grid.toRows)
private def box27686_26_gram842_run0 : Option (Grid 12) := box27686_26_gram842_run0Rows.map Grid.ofRows
private theorem box27686_26_gram842_run0_eq : (box27686_26_gram840_right.bind (run row27686Orientation.signs 31 0xa15252b6b573b7a8b2a8b398ba81b781b198b1939873a273827352739173217387a197409140b3a8b39887a375a381a39873a34140313270974043717031)) = box27686_26_gram842_run0 := by decide +kernel

private theorem box27686_26_gram842_run : box27686_26_gram840_right.bind (run row27686Orientation.signs 31 0xa15252b6b573b7a8b2a8b398ba81b781b198b1939873a273827352739173217387a197409140b3a8b39887a375a381a39873a34140313270974043717031) = box27686_26_gram842_run0 :=
  box27686_26_gram842_run0_eq

def box27686_26_gram842 : Tree 12 := .close 31 0xa15252b6b573b7a8b2a8b398ba81b781b198b1939873a273827352739173217387a197409140b3a8b39887a375a381a39873a34140313270974043717031
private theorem box27686_26_gram842_checked : box27686_26_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram842_run (by decide +kernel)

def box27686_26_gram840 : Tree 12 := .split 10 0x984080a3847187a381a3a34140318493a4714371 3 7 (9711416732552) box27686_26_gram841 box27686_26_gram842
private theorem box27686_26_gram840_checked : box27686_26_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram839_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram840_run box27686_26_gram840_left_eq box27686_26_gram840_right_eq box27686_26_gram841_checked box27686_26_gram842_checked

private def box27686_26_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram839_right.bind (run row27686Orientation.signs 32 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273a073807387a18471a341a0317031403132a0a940ba81a4714371a341a031403143a787a381a371a3b193a273a0739143a341327043a784a173a1a47143717031))).map Grid.toRows)
private def box27686_26_gram843_run0 : Option (Grid 12) := box27686_26_gram843_run0Rows.map Grid.ofRows
private theorem box27686_26_gram843_run0_eq : (box27686_26_gram839_right.bind (run row27686Orientation.signs 32 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273a073807387a18471a341a0317031403132a0a940ba81a4714371a341a031403143a787a381a371a3b193a273a0739143a341327043a784a173a1a47143717031)) = box27686_26_gram843_run0 := by decide +kernel

private def box27686_26_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram843_run0.bind (run row27686Orientation.signs 32 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273))).map Grid.toRows)
private def box27686_26_gram843_run32 : Option (Grid 12) := box27686_26_gram843_run32Rows.map Grid.ofRows
private theorem box27686_26_gram843_run32_eq : (box27686_26_gram843_run0.bind (run row27686Orientation.signs 32 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273)) = box27686_26_gram843_run32 := by decide +kernel

private def box27686_26_gram843_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram843_run32.bind (run row27686Orientation.signs 2 0xa2738471))).map Grid.toRows)
private def box27686_26_gram843_run64 : Option (Grid 12) := box27686_26_gram843_run64Rows.map Grid.ofRows
private theorem box27686_26_gram843_run64_eq : (box27686_26_gram843_run32.bind (run row27686Orientation.signs 2 0xa2738471)) = box27686_26_gram843_run64 := by decide +kernel

private theorem box27686_26_gram843_run : box27686_26_gram839_right.bind (run row27686Orientation.signs 66 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273a073807387a18471a341a0317031403132a0a940ba81a4714371a341a031403143a787a381a371a3b193a273a0739143a341327043a784a173a1a47143717031) = box27686_26_gram843_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273a073807387a18471a341a0317031403132a0a940ba81a4714371a341a031403143a787a381a371a3b193a273a0739143a341327043a784a173a1a47143717031 box27686_26_gram843_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273 box27686_26_gram843_run32_eq (box27686_26_gram843_run64_eq))

private def box27686_26_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram843_run64 0 0 3 7 (10778093801610) false).map Grid.toRows)
private def box27686_26_gram843_left : Option (Grid 12) := box27686_26_gram843_leftRows.map Grid.ofRows
private theorem box27686_26_gram843_left_eq : splitChild? row27686Orientation.signs box27686_26_gram843_run64 0 0 3 7 (10778093801610) false = box27686_26_gram843_left := by decide +kernel

private def box27686_26_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram843_run64 0 0 3 7 (10778093801610) true).map Grid.toRows)
private def box27686_26_gram843_right : Option (Grid 12) := box27686_26_gram843_rightRows.map Grid.ofRows
private theorem box27686_26_gram843_right_eq : splitChild? row27686Orientation.signs box27686_26_gram843_run64 0 0 3 7 (10778093801610) true = box27686_26_gram843_right := by decide +kernel

private def box27686_26_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram843_left.bind (run row27686Orientation.signs 32 0xb162615221a0b2a8b19852b6b26581a3ba93a9739873b573a27382735273a1732173a073914375a173a182a1b78153714371a341a031703132a09740b7a8b2a882a787a375a371a370a3b193a273a1732173a073914353714371703132a0))).map Grid.toRows)
private def box27686_26_gram844_run0 : Option (Grid 12) := box27686_26_gram844_run0Rows.map Grid.ofRows
private theorem box27686_26_gram844_run0_eq : (box27686_26_gram843_left.bind (run row27686Orientation.signs 32 0xb162615221a0b2a8b19852b6b26581a3ba93a9739873b573a27382735273a1732173a073914375a173a182a1b78153714371a341a031703132a09740b7a8b2a882a787a375a371a370a3b193a273a1732173a073914353714371703132a0)) = box27686_26_gram844_run0 := by decide +kernel

private def box27686_26_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram844_run0.bind (run row27686Orientation.signs 15 0xb162615221a0b2a8b19852b6b26581a3ba93a9739873b573a27382735273))).map Grid.toRows)
private def box27686_26_gram844_run32 : Option (Grid 12) := box27686_26_gram844_run32Rows.map Grid.ofRows
private theorem box27686_26_gram844_run32_eq : (box27686_26_gram844_run0.bind (run row27686Orientation.signs 15 0xb162615221a0b2a8b19852b6b26581a3ba93a9739873b573a27382735273)) = box27686_26_gram844_run32 := by decide +kernel

private theorem box27686_26_gram844_run : box27686_26_gram843_left.bind (run row27686Orientation.signs 47 0xb162615221a0b2a8b19852b6b26581a3ba93a9739873b573a27382735273a1732173a073914375a173a182a1b78153714371a341a031703132a09740b7a8b2a882a787a375a371a370a3b193a273a1732173a073914353714371703132a0) = box27686_26_gram844_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb162615221a0b2a8b19852b6b26581a3ba93a9739873b573a27382735273a1732173a073914375a173a182a1b78153714371a341a031703132a09740b7a8b2a882a787a375a371a370a3b193a273a1732173a073914353714371703132a0 box27686_26_gram844_run0_eq (box27686_26_gram844_run32_eq)

def box27686_26_gram844 : Tree 12 := .close 47 0xb162615221a0b2a8b19852b6b26581a3ba93a9739873b573a27382735273a1732173a073914375a173a182a1b78153714371a341a031703132a09740b7a8b2a882a787a375a371a370a3b193a273a1732173a073914353714371703132a0
private theorem box27686_26_gram844_checked : box27686_26_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram844_run (by decide +kernel)

private def box27686_26_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram843_right.bind (run row27686Orientation.signs 32 0x52b6b5735273537132a0b7a8b2a8b39875a371a3ba93a2738273a07387a15371a341a03132a0a940984043a787a375a390a3a273a173a07380735371703132a0))).map Grid.toRows)
private def box27686_26_gram845_run0 : Option (Grid 12) := box27686_26_gram845_run0Rows.map Grid.ofRows
private theorem box27686_26_gram845_run0_eq : (box27686_26_gram843_right.bind (run row27686Orientation.signs 32 0x52b6b5735273537132a0b7a8b2a8b39875a371a3ba93a2738273a07387a15371a341a03132a0a940984043a787a375a390a3a273a173a07380735371703132a0)) = box27686_26_gram845_run0 := by decide +kernel

private theorem box27686_26_gram845_run : box27686_26_gram843_right.bind (run row27686Orientation.signs 32 0x52b6b5735273537132a0b7a8b2a8b39875a371a3ba93a2738273a07387a15371a341a03132a0a940984043a787a375a390a3a273a173a07380735371703132a0) = box27686_26_gram845_run0 :=
  box27686_26_gram845_run0_eq

def box27686_26_gram845 : Tree 12 := .close 32 0x52b6b5735273537132a0b7a8b2a8b39875a371a3ba93a2738273a07387a15371a341a03132a0a940984043a787a375a390a3a273a173a07380735371703132a0
private theorem box27686_26_gram845_checked : box27686_26_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram845_run (by decide +kernel)

def box27686_26_gram843 : Tree 12 := .split 66 0xa2738471403132a0a940b3a8b39884a743a781a390a380a3ba93a27387a1a4714371a341a031403132a0a9409840b3a884a743a787a375a391a381a371a390a380a3a273a073807387a18471a341a0317031403132a0a940ba81a4714371a341a031403143a787a381a371a3b193a273a0739143a341327043a784a173a1a47143717031 3 7 (10778093801610) box27686_26_gram844 box27686_26_gram845
private theorem box27686_26_gram843_checked : box27686_26_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram843_run box27686_26_gram843_left_eq box27686_26_gram843_right_eq box27686_26_gram844_checked box27686_26_gram845_checked

def box27686_26_gram839 : Tree 12 := .split 9 0xb3a897a3a341a94087a1a4714371a03181a3 1 7 (-105465922390720) box27686_26_gram840 box27686_26_gram843
private theorem box27686_26_gram839_checked : box27686_26_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram838_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram839_run box27686_26_gram839_left_eq box27686_26_gram839_right_eq box27686_26_gram840_checked box27686_26_gram843_checked

private def box27686_26_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram838_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram846_run0 : Option (Grid 12) := box27686_26_gram846_run0Rows.map Grid.ofRows
private theorem box27686_26_gram846_run0_eq : (box27686_26_gram838_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram846_run0 := by decide +kernel

private theorem box27686_26_gram846_run : box27686_26_gram838_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram846_run0 :=
  box27686_26_gram846_run0_eq

def box27686_26_gram846 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram846_checked : box27686_26_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram838_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram846_run (by decide +kernel)

def box27686_26_gram838 : Tree 12 := .split 0 0x0 1 10 (176534135380192) box27686_26_gram839 box27686_26_gram846
private theorem box27686_26_gram838_checked : box27686_26_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram838_run box27686_26_gram838_left_eq box27686_26_gram838_right_eq box27686_26_gram839_checked box27686_26_gram846_checked

def box27686_26_gram836 : Tree 12 := .split 8 0x73a1a173a93143a771a382a1a471a351 3 7 (-684248878212) box27686_26_gram837 box27686_26_gram838
theorem box27686_26_gram836_checked : box27686_26_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram836_run box27686_26_gram836_left_eq box27686_26_gram836_right_eq box27686_26_gram837_checked box27686_26_gram838_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
