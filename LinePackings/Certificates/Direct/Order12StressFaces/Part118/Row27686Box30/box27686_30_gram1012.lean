module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram674_right.bind (run row27686Orientation.signs 30 0xa17387a173a1a471a34181a371a3a173a341a03173a1a4714371a173a07375a173a1a381703184a743a787a381a371a3a17387a173a1a471a351a931))).map Grid.toRows)
private def box27686_30_gram1012_run0 : Option (Grid 12) := box27686_30_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1012_run0_eq : (box27686_30_gram674_right.bind (run row27686Orientation.signs 30 0xa17387a173a1a471a34181a371a3a173a341a03173a1a4714371a173a07375a173a1a381703184a743a787a381a371a3a17387a173a1a471a351a931)) = box27686_30_gram1012_run0 := by decide +kernel

private theorem box27686_30_gram1012_run : box27686_30_gram674_right.bind (run row27686Orientation.signs 30 0xa17387a173a1a471a34181a371a3a173a341a03173a1a4714371a173a07375a173a1a381703184a743a787a381a371a3a17387a173a1a471a351a931) = box27686_30_gram1012_run0 :=
  box27686_30_gram1012_run0_eq

private def box27686_30_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1012_run0 0 0 3 7 (7368446243065) false).map Grid.toRows)
private def box27686_30_gram1012_left : Option (Grid 12) := box27686_30_gram1012_leftRows.map Grid.ofRows
private theorem box27686_30_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1012_run0 0 0 3 7 (7368446243065) false = box27686_30_gram1012_left := by decide +kernel

private def box27686_30_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1012_run0 0 0 3 7 (7368446243065) true).map Grid.toRows)
private def box27686_30_gram1012_right : Option (Grid 12) := box27686_30_gram1012_rightRows.map Grid.ofRows
private theorem box27686_30_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1012_run0 0 0 3 7 (7368446243065) true = box27686_30_gram1012_right := by decide +kernel

private def box27686_30_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1012_left.bind (run row27686Orientation.signs 32 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193a983a9739873a1739173a073914373a1a471a3714371a0317031403198409740b3a897a387a371a380a370a3a273a17373a184714371a341a03170314031a940))).map Grid.toRows)
private def box27686_30_gram1013_run0 : Option (Grid 12) := box27686_30_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1013_run0_eq : (box27686_30_gram1012_left.bind (run row27686Orientation.signs 32 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193a983a9739873a1739173a073914373a1a471a3714371a0317031403198409740b3a897a387a371a380a370a3a273a17373a184714371a341a03170314031a940)) = box27686_30_gram1013_run0 := by decide +kernel

private def box27686_30_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1013_run0.bind (run row27686Orientation.signs 32 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193))).map Grid.toRows)
private def box27686_30_gram1013_run32 : Option (Grid 12) := box27686_30_gram1013_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1013_run32_eq : (box27686_30_gram1013_run0.bind (run row27686Orientation.signs 32 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193)) = box27686_30_gram1013_run32 := by decide +kernel

private def box27686_30_gram1013_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1013_run32.bind (run row27686Orientation.signs 3 0x52b6b5735273))).map Grid.toRows)
private def box27686_30_gram1013_run64 : Option (Grid 12) := box27686_30_gram1013_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1013_run64_eq : (box27686_30_gram1013_run32.bind (run row27686Orientation.signs 3 0x52b6b5735273)) = box27686_30_gram1013_run64 := by decide +kernel

private theorem box27686_30_gram1013_run : box27686_30_gram1012_left.bind (run row27686Orientation.signs 67 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193a983a9739873a1739173a073914373a1a471a3714371a0317031403198409740b3a897a387a371a380a370a3a273a17373a184714371a341a03170314031a940) = box27686_30_gram1013_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193a983a9739873a1739173a073914373a1a471a3714371a0317031403198409740b3a897a387a371a380a370a3a273a17373a184714371a341a03170314031a940 box27686_30_gram1013_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193 box27686_30_gram1013_run32_eq (box27686_30_gram1013_run64_eq))

def box27686_30_gram1013 : Tree 12 := .close 67 0x52b6b573527375a173a153a1b781b7a8b2a8b398b198ba93b193a9839873a2738273a173914387a173a1ba814371a34132a03270a9409740b3a8b39891a381a371a390a3b193a983a9739873a1739173a073914373a1a471a3714371a0317031403198409740b3a897a387a371a380a370a3a273a17373a184714371a341a03170314031a940
private theorem box27686_30_gram1013_checked : box27686_30_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1012_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1013_run (by decide +kernel)

private def box27686_30_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1012_right.bind (run row27686Orientation.signs 3 0x507391434371))).map Grid.toRows)
private def box27686_30_gram1014_run0 : Option (Grid 12) := box27686_30_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1014_run0_eq : (box27686_30_gram1012_right.bind (run row27686Orientation.signs 3 0x507391434371)) = box27686_30_gram1014_run0 := by decide +kernel

private theorem box27686_30_gram1014_run : box27686_30_gram1012_right.bind (run row27686Orientation.signs 3 0x507391434371) = box27686_30_gram1014_run0 :=
  box27686_30_gram1014_run0_eq

private def box27686_30_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1014_run0 0 0 1 10 (172694243864679) false).map Grid.toRows)
private def box27686_30_gram1014_left : Option (Grid 12) := box27686_30_gram1014_leftRows.map Grid.ofRows
private theorem box27686_30_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1014_run0 0 0 1 10 (172694243864679) false = box27686_30_gram1014_left := by decide +kernel

private def box27686_30_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1014_run0 0 0 1 10 (172694243864679) true).map Grid.toRows)
private def box27686_30_gram1014_right : Option (Grid 12) := box27686_30_gram1014_rightRows.map Grid.ofRows
private theorem box27686_30_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1014_run0 0 0 1 10 (172694243864679) true = box27686_30_gram1014_right := by decide +kernel

private def box27686_30_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1014_left.bind (run row27686Orientation.signs 32 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a0317031403132a0a94043a771a390a3a983a273ba81a471a341a031403132a0a94090a3b193a27332a03270a940b3a843a791a381a371a370a3a98380a1a471a051a341a031))).map Grid.toRows)
private def box27686_30_gram1015_run0 : Option (Grid 12) := box27686_30_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1015_run0_eq : (box27686_30_gram1014_left.bind (run row27686Orientation.signs 32 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a0317031403132a0a94043a771a390a3a983a273ba81a471a341a031403132a0a94090a3b193a27332a03270a940b3a843a791a381a371a370a3a98380a1a471a051a341a031)) = box27686_30_gram1015_run0 := by decide +kernel

private def box27686_30_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1015_run0.bind (run row27686Orientation.signs 32 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a03170314031))).map Grid.toRows)
private def box27686_30_gram1015_run32 : Option (Grid 12) := box27686_30_gram1015_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1015_run32_eq : (box27686_30_gram1015_run0.bind (run row27686Orientation.signs 32 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a03170314031)) = box27686_30_gram1015_run32 := by decide +kernel

private def box27686_30_gram1015_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1015_run32.bind (run row27686Orientation.signs 4 0xa9b8b3a887a381a3))).map Grid.toRows)
private def box27686_30_gram1015_run64 : Option (Grid 12) := box27686_30_gram1015_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1015_run64_eq : (box27686_30_gram1015_run32.bind (run row27686Orientation.signs 4 0xa9b8b3a887a381a3)) = box27686_30_gram1015_run64 := by decide +kernel

private theorem box27686_30_gram1015_run : box27686_30_gram1014_left.bind (run row27686Orientation.signs 68 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a0317031403132a0a94043a771a390a3a983a273ba81a471a341a031403132a0a94090a3b193a27332a03270a940b3a843a791a381a371a370a3a98380a1a471a051a341a031) = box27686_30_gram1015_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a0317031403132a0a94043a771a390a3a983a273ba81a471a341a031403132a0a94090a3b193a27332a03270a940b3a843a791a381a371a370a3a98380a1a471a051a341a031 box27686_30_gram1015_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a03170314031 box27686_30_gram1015_run32_eq (box27686_30_gram1015_run64_eq))

private def box27686_30_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1015_run64 0 0 1 7 (-111187086576868) false).map Grid.toRows)
private def box27686_30_gram1015_left : Option (Grid 12) := box27686_30_gram1015_leftRows.map Grid.ofRows
private theorem box27686_30_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1015_run64 0 0 1 7 (-111187086576868) false = box27686_30_gram1015_left := by decide +kernel

private def box27686_30_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1015_run64 0 0 1 7 (-111187086576868) true).map Grid.toRows)
private def box27686_30_gram1015_right : Option (Grid 12) := box27686_30_gram1015_rightRows.map Grid.ofRows
private theorem box27686_30_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1015_run64 0 0 1 7 (-111187086576868) true = box27686_30_gram1015_right := by decide +kernel

private def box27686_30_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1015_left.bind (run row27686Orientation.signs 32 0x21b661a5a675b175b18476b3b793b493b273a6536352537132a021806320b39752b6b37575a3b793b573a273527360a2b7815371a03132a09740b7a8b3a8b2a8b398b19887a375a391a381a3ba93b193a27382735371a341403132a0a9409840a9b8b39875a390a3ba938493a2739143a47184714371703132a0a9409840))).map Grid.toRows)
private def box27686_30_gram1016_run0 : Option (Grid 12) := box27686_30_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1016_run0_eq : (box27686_30_gram1015_left.bind (run row27686Orientation.signs 32 0x21b661a5a675b175b18476b3b793b493b273a6536352537132a021806320b39752b6b37575a3b793b573a273527360a2b7815371a03132a09740b7a8b3a8b2a8b398b19887a375a391a381a3ba93b193a27382735371a341403132a0a9409840a9b8b39875a390a3ba938493a2739143a47184714371703132a0a9409840)) = box27686_30_gram1016_run0 := by decide +kernel

private def box27686_30_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1016_run0.bind (run row27686Orientation.signs 31 0x21b661a5a675b175b18476b3b793b493b273a6536352537132a021806320b39752b6b37575a3b793b573a273527360a2b7815371a03132a09740b7a8b3a8))).map Grid.toRows)
private def box27686_30_gram1016_run32 : Option (Grid 12) := box27686_30_gram1016_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1016_run32_eq : (box27686_30_gram1016_run0.bind (run row27686Orientation.signs 31 0x21b661a5a675b175b18476b3b793b493b273a6536352537132a021806320b39752b6b37575a3b793b573a273527360a2b7815371a03132a09740b7a8b3a8)) = box27686_30_gram1016_run32 := by decide +kernel

private theorem box27686_30_gram1016_run : box27686_30_gram1015_left.bind (run row27686Orientation.signs 63 0x21b661a5a675b175b18476b3b793b493b273a6536352537132a021806320b39752b6b37575a3b793b573a273527360a2b7815371a03132a09740b7a8b3a8b2a8b398b19887a375a391a381a3ba93b193a27382735371a341403132a0a9409840a9b8b39875a390a3ba938493a2739143a47184714371703132a0a9409840) = box27686_30_gram1016_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x21b661a5a675b175b18476b3b793b493b273a6536352537132a021806320b39752b6b37575a3b793b573a273527360a2b7815371a03132a09740b7a8b3a8b2a8b398b19887a375a391a381a3ba93b193a27382735371a341403132a0a9409840a9b8b39875a390a3ba938493a2739143a47184714371703132a0a9409840 box27686_30_gram1016_run0_eq (box27686_30_gram1016_run32_eq)

def box27686_30_gram1016 : Tree 12 := .close 63 0x21b661a5a675b175b18476b3b793b493b273a6536352537132a021806320b39752b6b37575a3b793b573a273527360a2b7815371a03132a09740b7a8b3a8b2a8b398b19887a375a391a381a3ba93b193a27382735371a341403132a0a9409840a9b8b39875a390a3ba938493a2739143a47184714371703132a0a9409840
private theorem box27686_30_gram1016_checked : box27686_30_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1015_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1016_run (by decide +kernel)

private def box27686_30_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1015_right.bind (run row27686Orientation.signs 32 0x7052753232a052b675a370a3b573a2735273b781a341a0317031503132a0b7a8b2a8b398b19875a381a371a3ba93b193a2738273a073914353a14371a34170313270a9409840b39884a787a390a3987387a173a1a471847143717031))).map Grid.toRows)
private def box27686_30_gram1017_run0 : Option (Grid 12) := box27686_30_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1017_run0_eq : (box27686_30_gram1015_right.bind (run row27686Orientation.signs 32 0x7052753232a052b675a370a3b573a2735273b781a341a0317031503132a0b7a8b2a8b398b19875a381a371a3ba93b193a2738273a073914353a14371a34170313270a9409840b39884a787a390a3987387a173a1a471847143717031)) = box27686_30_gram1017_run0 := by decide +kernel

private def box27686_30_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1017_run0.bind (run row27686Orientation.signs 14 0x7052753232a052b675a370a3b573a2735273b781a341a03170315031))).map Grid.toRows)
private def box27686_30_gram1017_run32 : Option (Grid 12) := box27686_30_gram1017_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1017_run32_eq : (box27686_30_gram1017_run0.bind (run row27686Orientation.signs 14 0x7052753232a052b675a370a3b573a2735273b781a341a03170315031)) = box27686_30_gram1017_run32 := by decide +kernel

private theorem box27686_30_gram1017_run : box27686_30_gram1015_right.bind (run row27686Orientation.signs 46 0x7052753232a052b675a370a3b573a2735273b781a341a0317031503132a0b7a8b2a8b398b19875a381a371a3ba93b193a2738273a073914353a14371a34170313270a9409840b39884a787a390a3987387a173a1a471847143717031) = box27686_30_gram1017_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x7052753232a052b675a370a3b573a2735273b781a341a0317031503132a0b7a8b2a8b398b19875a381a371a3ba93b193a2738273a073914353a14371a34170313270a9409840b39884a787a390a3987387a173a1a471847143717031 box27686_30_gram1017_run0_eq (box27686_30_gram1017_run32_eq)

def box27686_30_gram1017 : Tree 12 := .close 46 0x7052753232a052b675a370a3b573a2735273b781a341a0317031503132a0b7a8b2a8b398b19875a381a371a3ba93b193a2738273a073914353a14371a34170313270a9409840b39884a787a390a3987387a173a1a471847143717031
private theorem box27686_30_gram1017_checked : box27686_30_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1015_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1017_run (by decide +kernel)

def box27686_30_gram1015 : Tree 12 := .split 68 0xa9b8b3a887a381a390a380a3ba9384939873a27387a153a18471a341a031403132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a4718471a341a0317031403132a0a94043a771a390a3a983a273ba81a471a341a031403132a0a94090a3b193a27332a03270a940b3a843a791a381a371a370a3a98380a1a471a051a341a031 1 7 (-111187086576868) box27686_30_gram1016 box27686_30_gram1017
private theorem box27686_30_gram1015_checked : box27686_30_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1014_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1015_run box27686_30_gram1015_left_eq box27686_30_gram1015_right_eq box27686_30_gram1016_checked box27686_30_gram1017_checked

private def box27686_30_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1014_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_30_gram1018_run0 : Option (Grid 12) := box27686_30_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1018_run0_eq : (box27686_30_gram1014_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_30_gram1018_run0 := by decide +kernel

private theorem box27686_30_gram1018_run : box27686_30_gram1014_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_30_gram1018_run0 :=
  box27686_30_gram1018_run0_eq

def box27686_30_gram1018 : Tree 12 := .close 1 0xa031
private theorem box27686_30_gram1018_checked : box27686_30_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1014_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1018_run (by decide +kernel)

def box27686_30_gram1014 : Tree 12 := .split 3 0x507391434371 1 10 (172694243864679) box27686_30_gram1015 box27686_30_gram1018
private theorem box27686_30_gram1014_checked : box27686_30_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1012_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1014_run box27686_30_gram1014_left_eq box27686_30_gram1014_right_eq box27686_30_gram1015_checked box27686_30_gram1018_checked

def box27686_30_gram1012 : Tree 12 := .split 30 0xa17387a173a1a471a34181a371a3a173a341a03173a1a4714371a173a07375a173a1a381703184a743a787a381a371a3a17387a173a1a471a351a931 3 7 (7368446243065) box27686_30_gram1013 box27686_30_gram1014
theorem box27686_30_gram1012_checked : box27686_30_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram674_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1012_run box27686_30_gram1012_left_eq box27686_30_gram1012_right_eq box27686_30_gram1013_checked box27686_30_gram1014_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
