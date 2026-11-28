module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram620_right.bind (run row27686Orientation.signs 14 0x71a373a1a173a34173a1a4714371a17343a771a373a182a1a471a351))).map Grid.toRows)
private def box27686_28_gram916_run0 : Option (Grid 12) := box27686_28_gram916_run0Rows.map Grid.ofRows
private theorem box27686_28_gram916_run0_eq : (box27686_28_gram620_right.bind (run row27686Orientation.signs 14 0x71a373a1a173a34173a1a4714371a17343a771a373a182a1a471a351)) = box27686_28_gram916_run0 := by decide +kernel

private theorem box27686_28_gram916_run : box27686_28_gram620_right.bind (run row27686Orientation.signs 14 0x71a373a1a173a34173a1a4714371a17343a771a373a182a1a471a351) = box27686_28_gram916_run0 :=
  box27686_28_gram916_run0_eq

private def box27686_28_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram916_run0 0 0 3 7 (2945480757485) false).map Grid.toRows)
private def box27686_28_gram916_left : Option (Grid 12) := box27686_28_gram916_leftRows.map Grid.ofRows
private theorem box27686_28_gram916_left_eq : splitChild? row27686Orientation.signs box27686_28_gram916_run0 0 0 3 7 (2945480757485) false = box27686_28_gram916_left := by decide +kernel

private def box27686_28_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram916_run0 0 0 3 7 (2945480757485) true).map Grid.toRows)
private def box27686_28_gram916_right : Option (Grid 12) := box27686_28_gram916_rightRows.map Grid.ofRows
private theorem box27686_28_gram916_right_eq : splitChild? row27686Orientation.signs box27686_28_gram916_run0 0 0 3 7 (2945480757485) true = box27686_28_gram916_right := by decide +kernel

private def box27686_28_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram916_left.bind (run row27686Orientation.signs 32 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031403132a0327097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073914373a1a471a3714371a931a03170314031327071a3a17391434371))).map Grid.toRows)
private def box27686_28_gram917_run0 : Option (Grid 12) := box27686_28_gram917_run0Rows.map Grid.ofRows
private theorem box27686_28_gram917_run0_eq : (box27686_28_gram916_left.bind (run row27686Orientation.signs 32 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031403132a0327097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073914373a1a471a3714371a931a03170314031327071a3a17391434371)) = box27686_28_gram917_run0 := by decide +kernel

private def box27686_28_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram917_run0.bind (run row27686Orientation.signs 32 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031))).map Grid.toRows)
private def box27686_28_gram917_run32 : Option (Grid 12) := box27686_28_gram917_run32Rows.map Grid.ofRows
private theorem box27686_28_gram917_run32_eq : (box27686_28_gram917_run0.bind (run row27686Orientation.signs 32 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031)) = box27686_28_gram917_run32 := by decide +kernel

private def box27686_28_gram917_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram917_run32.bind (run row27686Orientation.signs 32 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371))).map Grid.toRows)
private def box27686_28_gram917_run64 : Option (Grid 12) := box27686_28_gram917_run64Rows.map Grid.ofRows
private theorem box27686_28_gram917_run64_eq : (box27686_28_gram917_run32.bind (run row27686Orientation.signs 32 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371)) = box27686_28_gram917_run64 := by decide +kernel

private def box27686_28_gram917_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram917_run64.bind (run row27686Orientation.signs 9 0xb265b574b754b493b2735273b753b562b781))).map Grid.toRows)
private def box27686_28_gram917_run96 : Option (Grid 12) := box27686_28_gram917_run96Rows.map Grid.ofRows
private theorem box27686_28_gram917_run96_eq : (box27686_28_gram917_run64.bind (run row27686Orientation.signs 9 0xb265b574b754b493b2735273b753b562b781)) = box27686_28_gram917_run96 := by decide +kernel

private theorem box27686_28_gram917_run : box27686_28_gram916_left.bind (run row27686Orientation.signs 105 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031403132a0327097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073914373a1a471a3714371a931a03170314031327071a3a17391434371) = box27686_28_gram917_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031403132a0327097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073914373a1a471a3714371a931a03170314031327071a3a17391434371 box27686_28_gram917_run0_eq (run_from_eq row27686Orientation.signs 32 41 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031 box27686_28_gram917_run32_eq (run_from_eq row27686Orientation.signs 32 9 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371 box27686_28_gram917_run64_eq (box27686_28_gram917_run96_eq)))

def box27686_28_gram917 : Tree 12 := .close 105 0xb265b574b754b493b2735273b753b562b781b5715471537143713270b7a8b2a8b398b198b375b175b26587a375a381a3ba93b793b193b7839873b573a27382735273917387a175a173a182a1ba81b7815371a341703132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a3b19390839873a273a173a0738073914387a175a173a153a1ba81a4714371a341a0317031403132a0327097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073914373a1a471a3714371a931a03170314031327071a3a17391434371
private theorem box27686_28_gram917_checked : box27686_28_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram916_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram917_run (by decide +kernel)

private def box27686_28_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram916_right.bind (run row27686Orientation.signs 3 0x507375a37031))).map Grid.toRows)
private def box27686_28_gram918_run0 : Option (Grid 12) := box27686_28_gram918_run0Rows.map Grid.ofRows
private theorem box27686_28_gram918_run0_eq : (box27686_28_gram916_right.bind (run row27686Orientation.signs 3 0x507375a37031)) = box27686_28_gram918_run0 := by decide +kernel

private theorem box27686_28_gram918_run : box27686_28_gram916_right.bind (run row27686Orientation.signs 3 0x507375a37031) = box27686_28_gram918_run0 :=
  box27686_28_gram918_run0_eq

private def box27686_28_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram918_run0 0 0 1 10 (174904578131899) false).map Grid.toRows)
private def box27686_28_gram918_left : Option (Grid 12) := box27686_28_gram918_leftRows.map Grid.ofRows
private theorem box27686_28_gram918_left_eq : splitChild? row27686Orientation.signs box27686_28_gram918_run0 0 0 1 10 (174904578131899) false = box27686_28_gram918_left := by decide +kernel

private def box27686_28_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram918_run0 0 0 1 10 (174904578131899) true).map Grid.toRows)
private def box27686_28_gram918_right : Option (Grid 12) := box27686_28_gram918_rightRows.map Grid.ofRows
private theorem box27686_28_gram918_right_eq : splitChild? row27686Orientation.signs box27686_28_gram918_run0 0 0 1 10 (174904578131899) true = box27686_28_gram918_right := by decide +kernel

private def box27686_28_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram918_left.bind (run row27686Orientation.signs 22 0x70a3a341a031403143a781a371a387a1a471a34143a781a371a3a471a341327043a771a380a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram919_run0 : Option (Grid 12) := box27686_28_gram919_run0Rows.map Grid.ofRows
private theorem box27686_28_gram919_run0_eq : (box27686_28_gram918_left.bind (run row27686Orientation.signs 22 0x70a3a341a031403143a781a371a387a1a471a34143a781a371a3a471a341327043a771a380a1a471a051a341)) = box27686_28_gram919_run0 := by decide +kernel

private theorem box27686_28_gram919_run : box27686_28_gram918_left.bind (run row27686Orientation.signs 22 0x70a3a341a031403143a781a371a387a1a471a34143a781a371a3a471a341327043a771a380a1a471a051a341) = box27686_28_gram919_run0 :=
  box27686_28_gram919_run0_eq

private def box27686_28_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram919_run0 0 0 1 7 (-108082791682218) false).map Grid.toRows)
private def box27686_28_gram919_left : Option (Grid 12) := box27686_28_gram919_leftRows.map Grid.ofRows
private theorem box27686_28_gram919_left_eq : splitChild? row27686Orientation.signs box27686_28_gram919_run0 0 0 1 7 (-108082791682218) false = box27686_28_gram919_left := by decide +kernel

private def box27686_28_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram919_run0 0 0 1 7 (-108082791682218) true).map Grid.toRows)
private def box27686_28_gram919_right : Option (Grid 12) := box27686_28_gram919_rightRows.map Grid.ofRows
private theorem box27686_28_gram919_right_eq : splitChild? row27686Orientation.signs box27686_28_gram919_run0 0 0 1 7 (-108082791682218) true = box27686_28_gram919_right := by decide +kernel

private def box27686_28_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram919_left.bind (run row27686Orientation.signs 32 0xa9b8b39897a390a3ba93a27332a0a9409840a9b890a3ba93a273b398ba8132a0a940984075a390a380a3b193a27387a184715371a03132a0a9409140b3a887a381a3a983a273a341403132a08493a2739143a47143717031))).map Grid.toRows)
private def box27686_28_gram920_run0 : Option (Grid 12) := box27686_28_gram920_run0Rows.map Grid.ofRows
private theorem box27686_28_gram920_run0_eq : (box27686_28_gram919_left.bind (run row27686Orientation.signs 32 0xa9b8b39897a390a3ba93a27332a0a9409840a9b890a3ba93a273b398ba8132a0a940984075a390a380a3b193a27387a184715371a03132a0a9409140b3a887a381a3a983a273a341403132a08493a2739143a47143717031)) = box27686_28_gram920_run0 := by decide +kernel

private def box27686_28_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram920_run0.bind (run row27686Orientation.signs 12 0xa9b8b39897a390a3ba93a27332a0a9409840a9b890a3ba93))).map Grid.toRows)
private def box27686_28_gram920_run32 : Option (Grid 12) := box27686_28_gram920_run32Rows.map Grid.ofRows
private theorem box27686_28_gram920_run32_eq : (box27686_28_gram920_run0.bind (run row27686Orientation.signs 12 0xa9b8b39897a390a3ba93a27332a0a9409840a9b890a3ba93)) = box27686_28_gram920_run32 := by decide +kernel

private theorem box27686_28_gram920_run : box27686_28_gram919_left.bind (run row27686Orientation.signs 44 0xa9b8b39897a390a3ba93a27332a0a9409840a9b890a3ba93a273b398ba8132a0a940984075a390a380a3b193a27387a184715371a03132a0a9409140b3a887a381a3a983a273a341403132a08493a2739143a47143717031) = box27686_28_gram920_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa9b8b39897a390a3ba93a27332a0a9409840a9b890a3ba93a273b398ba8132a0a940984075a390a380a3b193a27387a184715371a03132a0a9409140b3a887a381a3a983a273a341403132a08493a2739143a47143717031 box27686_28_gram920_run0_eq (box27686_28_gram920_run32_eq)

private def box27686_28_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram920_run32 0 0 3 7 (11950570659548) false).map Grid.toRows)
private def box27686_28_gram920_left : Option (Grid 12) := box27686_28_gram920_leftRows.map Grid.ofRows
private theorem box27686_28_gram920_left_eq : splitChild? row27686Orientation.signs box27686_28_gram920_run32 0 0 3 7 (11950570659548) false = box27686_28_gram920_left := by decide +kernel

private def box27686_28_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram920_run32 0 0 3 7 (11950570659548) true).map Grid.toRows)
private def box27686_28_gram920_right : Option (Grid 12) := box27686_28_gram920_rightRows.map Grid.ofRows
private theorem box27686_28_gram920_right_eq : splitChild? row27686Orientation.signs box27686_28_gram920_run32 0 0 3 7 (11950570659548) true = box27686_28_gram920_right := by decide +kernel

private def box27686_28_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram920_left.bind (run row27686Orientation.signs 32 0xb793b753b562b2a8b397b375b265b793b573a2738273527382a1ba81b781a34132a032709740b7a8b398b19887a375a390a3ba93b1939873a2739173a07343717031a9409740))).map Grid.toRows)
private def box27686_28_gram921_run0 : Option (Grid 12) := box27686_28_gram921_run0Rows.map Grid.ofRows
private theorem box27686_28_gram921_run0_eq : (box27686_28_gram920_left.bind (run row27686Orientation.signs 32 0xb793b753b562b2a8b397b375b265b793b573a2738273527382a1ba81b781a34132a032709740b7a8b398b19887a375a390a3ba93b1939873a2739173a07343717031a9409740)) = box27686_28_gram921_run0 := by decide +kernel

private def box27686_28_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram921_run0.bind (run row27686Orientation.signs 3 0xb793b753b562))).map Grid.toRows)
private def box27686_28_gram921_run32 : Option (Grid 12) := box27686_28_gram921_run32Rows.map Grid.ofRows
private theorem box27686_28_gram921_run32_eq : (box27686_28_gram921_run0.bind (run row27686Orientation.signs 3 0xb793b753b562)) = box27686_28_gram921_run32 := by decide +kernel

private theorem box27686_28_gram921_run : box27686_28_gram920_left.bind (run row27686Orientation.signs 35 0xb793b753b562b2a8b397b375b265b793b573a2738273527382a1ba81b781a34132a032709740b7a8b398b19887a375a390a3ba93b1939873a2739173a07343717031a9409740) = box27686_28_gram921_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb793b753b562b2a8b397b375b265b793b573a2738273527382a1ba81b781a34132a032709740b7a8b398b19887a375a390a3ba93b1939873a2739173a07343717031a9409740 box27686_28_gram921_run0_eq (box27686_28_gram921_run32_eq)

def box27686_28_gram921 : Tree 12 := .close 35 0xb793b753b562b2a8b397b375b265b793b573a2738273527382a1ba81b781a34132a032709740b7a8b398b19887a375a390a3ba93b1939873a2739173a07343717031a9409740
private theorem box27686_28_gram921_checked : box27686_28_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram921_run (by decide +kernel)

private def box27686_28_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram920_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b732537132a0b2a8b39752b6b375b26575a3b573a27382735273ba81b7815371a34132709740b7a8b2a8b398b19887a375a390a3ba93b193987382739173914353714371703132a0a9409740))).map Grid.toRows)
private def box27686_28_gram922_run0 : Option (Grid 12) := box27686_28_gram922_run0Rows.map Grid.ofRows
private theorem box27686_28_gram922_run0_eq : (box27686_28_gram920_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b732537132a0b2a8b39752b6b375b26575a3b573a27382735273ba81b7815371a34132709740b7a8b2a8b398b19887a375a390a3ba93b193987382739173914353714371703132a0a9409740)) = box27686_28_gram922_run0 := by decide +kernel

private def box27686_28_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram922_run0.bind (run row27686Orientation.signs 12 0xb265b573b2735273b753b562b732537132a0b2a8b39752b6))).map Grid.toRows)
private def box27686_28_gram922_run32 : Option (Grid 12) := box27686_28_gram922_run32Rows.map Grid.ofRows
private theorem box27686_28_gram922_run32_eq : (box27686_28_gram922_run0.bind (run row27686Orientation.signs 12 0xb265b573b2735273b753b562b732537132a0b2a8b39752b6)) = box27686_28_gram922_run32 := by decide +kernel

private theorem box27686_28_gram922_run : box27686_28_gram920_right.bind (run row27686Orientation.signs 44 0xb265b573b2735273b753b562b732537132a0b2a8b39752b6b375b26575a3b573a27382735273ba81b7815371a34132709740b7a8b2a8b398b19887a375a390a3ba93b193987382739173914353714371703132a0a9409740) = box27686_28_gram922_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b573b2735273b753b562b732537132a0b2a8b39752b6b375b26575a3b573a27382735273ba81b7815371a34132709740b7a8b2a8b398b19887a375a390a3ba93b193987382739173914353714371703132a0a9409740 box27686_28_gram922_run0_eq (box27686_28_gram922_run32_eq)

def box27686_28_gram922 : Tree 12 := .close 44 0xb265b573b2735273b753b562b732537132a0b2a8b39752b6b375b26575a3b573a27382735273ba81b7815371a34132709740b7a8b2a8b398b19887a375a390a3ba93b193987382739173914353714371703132a0a9409740
private theorem box27686_28_gram922_checked : box27686_28_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram920_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram922_run (by decide +kernel)

def box27686_28_gram920 : Tree 12 := .split 44 0xa9b8b39897a390a3ba93a27332a0a9409840a9b890a3ba93a273b398ba8132a0a940984075a390a380a3b193a27387a184715371a03132a0a9409140b3a887a381a3a983a273a341403132a08493a2739143a47143717031 3 7 (11950570659548) box27686_28_gram921 box27686_28_gram922
private theorem box27686_28_gram920_checked : box27686_28_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram919_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram920_run box27686_28_gram920_left_eq box27686_28_gram920_right_eq box27686_28_gram921_checked box27686_28_gram922_checked

private def box27686_28_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram919_right.bind (run row27686Orientation.signs 32 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a843a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a787a3a07387a173a1a47143717031))).map Grid.toRows)
private def box27686_28_gram923_run0 : Option (Grid 12) := box27686_28_gram923_run0Rows.map Grid.ofRows
private theorem box27686_28_gram923_run0_eq : (box27686_28_gram919_right.bind (run row27686Orientation.signs 32 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a843a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a787a3a07387a173a1a47143717031)) = box27686_28_gram923_run0 := by decide +kernel

private def box27686_28_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram923_run0.bind (run row27686Orientation.signs 32 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471))).map Grid.toRows)
private def box27686_28_gram923_run32 : Option (Grid 12) := box27686_28_gram923_run32Rows.map Grid.ofRows
private theorem box27686_28_gram923_run32_eq : (box27686_28_gram923_run0.bind (run row27686Orientation.signs 32 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471)) = box27686_28_gram923_run32 := by decide +kernel

private def box27686_28_gram923_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram923_run32.bind (run row27686Orientation.signs 22 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a273))).map Grid.toRows)
private def box27686_28_gram923_run64 : Option (Grid 12) := box27686_28_gram923_run64Rows.map Grid.ofRows
private theorem box27686_28_gram923_run64_eq : (box27686_28_gram923_run32.bind (run row27686Orientation.signs 22 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a273)) = box27686_28_gram923_run64 := by decide +kernel

private theorem box27686_28_gram923_run : box27686_28_gram919_right.bind (run row27686Orientation.signs 86 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a843a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a787a3a07387a173a1a47143717031) = box27686_28_gram923_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a843a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a787a3a07387a173a1a47143717031 box27686_28_gram923_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471 box27686_28_gram923_run32_eq (box27686_28_gram923_run64_eq))

def box27686_28_gram923 : Tree 12 := .close 86 0x43b9b485b375b56285a1b781857184715471b2a8b19884a752b6b26587a375a381a371a3ba93b193b573a27382735273917387a153a1a34132a0a94098409740b7a8b3a8b2a8b39884a743a797a387a375a381a390a380a370a3ba93a2738273a073807387a153a1a4718471a341a0317031403132a0a9409840b3a843a787a381a371a390a380a3a273a07380738471a3417031403132a03270a94084a787a3a07387a173a1a47143717031
private theorem box27686_28_gram923_checked : box27686_28_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram919_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram923_run (by decide +kernel)

def box27686_28_gram919 : Tree 12 := .split 22 0x70a3a341a031403143a781a371a387a1a471a34143a781a371a3a471a341327043a771a380a1a471a051a341 1 7 (-108082791682218) box27686_28_gram920 box27686_28_gram923
private theorem box27686_28_gram919_checked : box27686_28_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram918_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram919_run box27686_28_gram919_left_eq box27686_28_gram919_right_eq box27686_28_gram920_checked box27686_28_gram923_checked

private def box27686_28_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram918_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram924_run0 : Option (Grid 12) := box27686_28_gram924_run0Rows.map Grid.ofRows
private theorem box27686_28_gram924_run0_eq : (box27686_28_gram918_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram924_run0 := by decide +kernel

private theorem box27686_28_gram924_run : box27686_28_gram918_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram924_run0 :=
  box27686_28_gram924_run0_eq

def box27686_28_gram924 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram924_checked : box27686_28_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram918_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram924_run (by decide +kernel)

def box27686_28_gram918 : Tree 12 := .split 3 0x507375a37031 1 10 (174904578131899) box27686_28_gram919 box27686_28_gram924
private theorem box27686_28_gram918_checked : box27686_28_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram916_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram918_run box27686_28_gram918_left_eq box27686_28_gram918_right_eq box27686_28_gram919_checked box27686_28_gram924_checked

def box27686_28_gram916 : Tree 12 := .split 14 0x71a373a1a173a34173a1a4714371a17343a771a373a182a1a471a351 3 7 (2945480757485) box27686_28_gram917 box27686_28_gram918
theorem box27686_28_gram916_checked : box27686_28_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram916_run box27686_28_gram916_left_eq box27686_28_gram916_right_eq box27686_28_gram917_checked box27686_28_gram918_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
