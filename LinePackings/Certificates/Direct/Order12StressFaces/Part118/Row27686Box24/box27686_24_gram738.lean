module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram498_right.bind (run row27686Orientation.signs 4 0x43a771a3a471a351))).map Grid.toRows)
private def box27686_24_gram738_run0 : Option (Grid 12) := box27686_24_gram738_run0Rows.map Grid.ofRows
private theorem box27686_24_gram738_run0_eq : (box27686_24_gram498_right.bind (run row27686Orientation.signs 4 0x43a771a3a471a351)) = box27686_24_gram738_run0 := by decide +kernel

private theorem box27686_24_gram738_run : box27686_24_gram498_right.bind (run row27686Orientation.signs 4 0x43a771a3a471a351) = box27686_24_gram738_run0 :=
  box27686_24_gram738_run0_eq

private def box27686_24_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram738_run0 0 0 3 7 (-4380063903354) false).map Grid.toRows)
private def box27686_24_gram738_left : Option (Grid 12) := box27686_24_gram738_leftRows.map Grid.ofRows
private theorem box27686_24_gram738_left_eq : splitChild? row27686Orientation.signs box27686_24_gram738_run0 0 0 3 7 (-4380063903354) false = box27686_24_gram738_left := by decide +kernel

private def box27686_24_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram738_run0 0 0 3 7 (-4380063903354) true).map Grid.toRows)
private def box27686_24_gram738_right : Option (Grid 12) := box27686_24_gram738_rightRows.map Grid.ofRows
private theorem box27686_24_gram738_right_eq : splitChild? row27686Orientation.signs box27686_24_gram738_run0 0 0 3 7 (-4380063903354) true = box27686_24_gram738_right := by decide +kernel

private def box27686_24_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram738_left.bind (run row27686Orientation.signs 32 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873a2738273a17375a173a1a471a341a03170314031327097409810b3a887a380a3a173a073914373a1a471a37143719741a931a0317031403171a3a17391434371))).map Grid.toRows)
private def box27686_24_gram739_run0 : Option (Grid 12) := box27686_24_gram739_run0Rows.map Grid.ofRows
private theorem box27686_24_gram739_run0_eq : (box27686_24_gram738_left.bind (run row27686Orientation.signs 32 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873a2738273a17375a173a1a471a341a03170314031327097409810b3a887a380a3a173a073914373a1a471a37143719741a931a0317031403171a3a17391434371)) = box27686_24_gram739_run0 := by decide +kernel

private def box27686_24_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram739_run0.bind (run row27686Orientation.signs 32 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873))).map Grid.toRows)
private def box27686_24_gram739_run32 : Option (Grid 12) := box27686_24_gram739_run32Rows.map Grid.ofRows
private theorem box27686_24_gram739_run32_eq : (box27686_24_gram739_run0.bind (run row27686Orientation.signs 32 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873)) = box27686_24_gram739_run32 := by decide +kernel

private def box27686_24_gram739_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram739_run32.bind (run row27686Orientation.signs 32 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b198))).map Grid.toRows)
private def box27686_24_gram739_run64 : Option (Grid 12) := box27686_24_gram739_run64Rows.map Grid.ofRows
private theorem box27686_24_gram739_run64_eq : (box27686_24_gram739_run32.bind (run row27686Orientation.signs 32 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b198)) = box27686_24_gram739_run64 := by decide +kernel

private def box27686_24_gram739_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram739_run64.bind (run row27686Orientation.signs 1 0x1053))).map Grid.toRows)
private def box27686_24_gram739_run96 : Option (Grid 12) := box27686_24_gram739_run96Rows.map Grid.ofRows
private theorem box27686_24_gram739_run96_eq : (box27686_24_gram739_run64.bind (run row27686Orientation.signs 1 0x1053)) = box27686_24_gram739_run96 := by decide +kernel

private theorem box27686_24_gram739_run : box27686_24_gram738_left.bind (run row27686Orientation.signs 97 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873a2738273a17375a173a1a471a341a03170314031327097409810b3a887a380a3a173a073914373a1a471a37143719741a931a0317031403171a3a17391434371) = box27686_24_gram739_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873a2738273a17375a173a1a471a341a03170314031327097409810b3a887a380a3a173a073914373a1a471a37143719741a931a0317031403171a3a17391434371 box27686_24_gram739_run0_eq (run_from_eq row27686Orientation.signs 32 33 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873 box27686_24_gram739_run32_eq (run_from_eq row27686Orientation.signs 32 1 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b198 box27686_24_gram739_run64_eq (box27686_24_gram739_run96_eq)))

def box27686_24_gram739 : Tree 12 := .close 97 0x10535372507252b6b573b781b7a8b2a8b398b198b37581a350a39873a2735273917387a175a173a182a1ba81b7815371a341a031703132a0827032709740b7a8b19887a375a381a380a3b1939873a273a1739173a073807387a175a173a1ba81a4715371a341a031703132a097409140b3a8b39887a381a390a3b193a983a9739873a2738273a17375a173a1a471a341a03170314031327097409810b3a887a380a3a173a073914373a1a471a37143719741a931a0317031403171a3a17391434371
private theorem box27686_24_gram739_checked : box27686_24_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram738_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram739_run (by decide +kernel)

private theorem box27686_24_gram740_run : box27686_24_gram738_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram738_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram738_right

private def box27686_24_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram738_right 0 0 1 10 (178007095445145) false).map Grid.toRows)
private def box27686_24_gram740_left : Option (Grid 12) := box27686_24_gram740_leftRows.map Grid.ofRows
private theorem box27686_24_gram740_left_eq : splitChild? row27686Orientation.signs box27686_24_gram738_right 0 0 1 10 (178007095445145) false = box27686_24_gram740_left := by decide +kernel

private def box27686_24_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram738_right 0 0 1 10 (178007095445145) true).map Grid.toRows)
private def box27686_24_gram740_right : Option (Grid 12) := box27686_24_gram740_rightRows.map Grid.ofRows
private theorem box27686_24_gram740_right_eq : splitChild? row27686Orientation.signs box27686_24_gram738_right 0 0 1 10 (178007095445145) true = box27686_24_gram740_right := by decide +kernel

private def box27686_24_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram740_left.bind (run row27686Orientation.signs 12 0xa983a341403198408471437184a787a380a387a1a471a031))).map Grid.toRows)
private def box27686_24_gram741_run0 : Option (Grid 12) := box27686_24_gram741_run0Rows.map Grid.ofRows
private theorem box27686_24_gram741_run0_eq : (box27686_24_gram740_left.bind (run row27686Orientation.signs 12 0xa983a341403198408471437184a787a380a387a1a471a031)) = box27686_24_gram741_run0 := by decide +kernel

private theorem box27686_24_gram741_run : box27686_24_gram740_left.bind (run row27686Orientation.signs 12 0xa983a341403198408471437184a787a380a387a1a471a031) = box27686_24_gram741_run0 :=
  box27686_24_gram741_run0_eq

private def box27686_24_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram741_run0 0 0 1 7 (-102815286909473) false).map Grid.toRows)
private def box27686_24_gram741_left : Option (Grid 12) := box27686_24_gram741_leftRows.map Grid.ofRows
private theorem box27686_24_gram741_left_eq : splitChild? row27686Orientation.signs box27686_24_gram741_run0 0 0 1 7 (-102815286909473) false = box27686_24_gram741_left := by decide +kernel

private def box27686_24_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram741_run0 0 0 1 7 (-102815286909473) true).map Grid.toRows)
private def box27686_24_gram741_right : Option (Grid 12) := box27686_24_gram741_rightRows.map Grid.ofRows
private theorem box27686_24_gram741_right_eq : splitChild? row27686Orientation.signs box27686_24_gram741_run0 0 0 1 7 (-102815286909473) true = box27686_24_gram741_right := by decide +kernel

private def box27686_24_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram741_left.bind (run row27686Orientation.signs 5 0x97a375a3a940a4718471))).map Grid.toRows)
private def box27686_24_gram742_run0 : Option (Grid 12) := box27686_24_gram742_run0Rows.map Grid.ofRows
private theorem box27686_24_gram742_run0_eq : (box27686_24_gram741_left.bind (run row27686Orientation.signs 5 0x97a375a3a940a4718471)) = box27686_24_gram742_run0 := by decide +kernel

private theorem box27686_24_gram742_run : box27686_24_gram741_left.bind (run row27686Orientation.signs 5 0x97a375a3a940a4718471) = box27686_24_gram742_run0 :=
  box27686_24_gram742_run0_eq

private def box27686_24_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram742_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram742_left : Option (Grid 12) := box27686_24_gram742_leftRows.map Grid.ofRows
private theorem box27686_24_gram742_left_eq : splitChild? row27686Orientation.signs box27686_24_gram742_run0 0 0 3 7 (7441374756564) false = box27686_24_gram742_left := by decide +kernel

private def box27686_24_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram742_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram742_right : Option (Grid 12) := box27686_24_gram742_rightRows.map Grid.ofRows
private theorem box27686_24_gram742_right_eq : splitChild? row27686Orientation.signs box27686_24_gram742_run0 0 0 3 7 (7441374756564) true = box27686_24_gram742_right := by decide +kernel

private def box27686_24_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram742_left.bind (run row27686Orientation.signs 5 0x40319840807343717031))).map Grid.toRows)
private def box27686_24_gram743_run0 : Option (Grid 12) := box27686_24_gram743_run0Rows.map Grid.ofRows
private theorem box27686_24_gram743_run0_eq : (box27686_24_gram742_left.bind (run row27686Orientation.signs 5 0x40319840807343717031)) = box27686_24_gram743_run0 := by decide +kernel

private theorem box27686_24_gram743_run : box27686_24_gram742_left.bind (run row27686Orientation.signs 5 0x40319840807343717031) = box27686_24_gram743_run0 :=
  box27686_24_gram743_run0_eq

private def box27686_24_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram743_run0 0 0 1 10 (170479254898819) false).map Grid.toRows)
private def box27686_24_gram743_left : Option (Grid 12) := box27686_24_gram743_leftRows.map Grid.ofRows
private theorem box27686_24_gram743_left_eq : splitChild? row27686Orientation.signs box27686_24_gram743_run0 0 0 1 10 (170479254898819) false = box27686_24_gram743_left := by decide +kernel

private def box27686_24_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram743_run0 0 0 1 10 (170479254898819) true).map Grid.toRows)
private def box27686_24_gram743_right : Option (Grid 12) := box27686_24_gram743_rightRows.map Grid.ofRows
private theorem box27686_24_gram743_right_eq : splitChild? row27686Orientation.signs box27686_24_gram743_run0 0 0 1 10 (170479254898819) true = box27686_24_gram743_right := by decide +kernel

private def box27686_24_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram743_left.bind (run row27686Orientation.signs 20 0xb7a8b3989873ba81a031b3a897a387a375a381a3b193a98391735371a341a9409740b3a8a471a341))).map Grid.toRows)
private def box27686_24_gram744_run0 : Option (Grid 12) := box27686_24_gram744_run0Rows.map Grid.ofRows
private theorem box27686_24_gram744_run0_eq : (box27686_24_gram743_left.bind (run row27686Orientation.signs 20 0xb7a8b3989873ba81a031b3a897a387a375a381a3b193a98391735371a341a9409740b3a8a471a341)) = box27686_24_gram744_run0 := by decide +kernel

private theorem box27686_24_gram744_run : box27686_24_gram743_left.bind (run row27686Orientation.signs 20 0xb7a8b3989873ba81a031b3a897a387a375a381a3b193a98391735371a341a9409740b3a8a471a341) = box27686_24_gram744_run0 :=
  box27686_24_gram744_run0_eq

private def box27686_24_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram744_run0 0 0 1 7 (-110156141819645) false).map Grid.toRows)
private def box27686_24_gram744_left : Option (Grid 12) := box27686_24_gram744_leftRows.map Grid.ofRows
private theorem box27686_24_gram744_left_eq : splitChild? row27686Orientation.signs box27686_24_gram744_run0 0 0 1 7 (-110156141819645) false = box27686_24_gram744_left := by decide +kernel

private def box27686_24_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram744_run0 0 0 1 7 (-110156141819645) true).map Grid.toRows)
private def box27686_24_gram744_right : Option (Grid 12) := box27686_24_gram744_rightRows.map Grid.ofRows
private theorem box27686_24_gram744_right_eq : splitChild? row27686Orientation.signs box27686_24_gram744_run0 0 0 1 7 (-110156141819645) true = box27686_24_gram744_right := by decide +kernel

private def box27686_24_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram744_left.bind (run row27686Orientation.signs 32 0xb253b562b53232a0b3a9a9b8b2a8b2659873b573a2738273527382a1ba81b78132a0a940b398b19887a375a381a390a3a9839873a34140313270a940974090a3b1939173a073914375a1a471537143717031))).map Grid.toRows)
private def box27686_24_gram745_run0 : Option (Grid 12) := box27686_24_gram745_run0Rows.map Grid.ofRows
private theorem box27686_24_gram745_run0_eq : (box27686_24_gram744_left.bind (run row27686Orientation.signs 32 0xb253b562b53232a0b3a9a9b8b2a8b2659873b573a2738273527382a1ba81b78132a0a940b398b19887a375a381a390a3a9839873a34140313270a940974090a3b1939173a073914375a1a471537143717031)) = box27686_24_gram745_run0 := by decide +kernel

private def box27686_24_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram745_run0.bind (run row27686Orientation.signs 9 0xb253b562b53232a0b3a9a9b8b2a8b2659873))).map Grid.toRows)
private def box27686_24_gram745_run32 : Option (Grid 12) := box27686_24_gram745_run32Rows.map Grid.ofRows
private theorem box27686_24_gram745_run32_eq : (box27686_24_gram745_run0.bind (run row27686Orientation.signs 9 0xb253b562b53232a0b3a9a9b8b2a8b2659873)) = box27686_24_gram745_run32 := by decide +kernel

private theorem box27686_24_gram745_run : box27686_24_gram744_left.bind (run row27686Orientation.signs 41 0xb253b562b53232a0b3a9a9b8b2a8b2659873b573a2738273527382a1ba81b78132a0a940b398b19887a375a381a390a3a9839873a34140313270a940974090a3b1939173a073914375a1a471537143717031) = box27686_24_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb253b562b53232a0b3a9a9b8b2a8b2659873b573a2738273527382a1ba81b78132a0a940b398b19887a375a381a390a3a9839873a34140313270a940974090a3b1939173a073914375a1a471537143717031 box27686_24_gram745_run0_eq (box27686_24_gram745_run32_eq)

def box27686_24_gram745 : Tree 12 := .close 41 0xb253b562b53232a0b3a9a9b8b2a8b2659873b573a2738273527382a1ba81b78132a0a940b398b19887a375a381a390a3a9839873a34140313270a940974090a3b1939173a073914375a1a471537143717031
private theorem box27686_24_gram745_checked : box27686_24_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram745_run (by decide +kernel)

private def box27686_24_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram744_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b781b571537132a0b7a8b2a8b1a8b398b198b26575a391a381a3ba93b1939873b573a27382735273ba815371a34132a03270a9409740b37587a375a390a3b193b783a073914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram746_run0 : Option (Grid 12) := box27686_24_gram746_run0Rows.map Grid.ofRows
private theorem box27686_24_gram746_run0_eq : (box27686_24_gram744_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b781b571537132a0b7a8b2a8b1a8b398b198b26575a391a381a3ba93b1939873b573a27382735273ba815371a34132a03270a9409740b37587a375a390a3b193b783a073914387a175a1a471a371537143717031)) = box27686_24_gram746_run0 := by decide +kernel

private def box27686_24_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram746_run0.bind (run row27686Orientation.signs 16 0xb265b573b2735273b753b562b781b571537132a0b7a8b2a8b1a8b398b198b265))).map Grid.toRows)
private def box27686_24_gram746_run32 : Option (Grid 12) := box27686_24_gram746_run32Rows.map Grid.ofRows
private theorem box27686_24_gram746_run32_eq : (box27686_24_gram746_run0.bind (run row27686Orientation.signs 16 0xb265b573b2735273b753b562b781b571537132a0b7a8b2a8b1a8b398b198b265)) = box27686_24_gram746_run32 := by decide +kernel

private theorem box27686_24_gram746_run : box27686_24_gram744_right.bind (run row27686Orientation.signs 48 0xb265b573b2735273b753b562b781b571537132a0b7a8b2a8b1a8b398b198b26575a391a381a3ba93b1939873b573a27382735273ba815371a34132a03270a9409740b37587a375a390a3b193b783a073914387a175a1a471a371537143717031) = box27686_24_gram746_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb265b573b2735273b753b562b781b571537132a0b7a8b2a8b1a8b398b198b26575a391a381a3ba93b1939873b573a27382735273ba815371a34132a03270a9409740b37587a375a390a3b193b783a073914387a175a1a471a371537143717031 box27686_24_gram746_run0_eq (box27686_24_gram746_run32_eq)

def box27686_24_gram746 : Tree 12 := .close 48 0xb265b573b2735273b753b562b781b571537132a0b7a8b2a8b1a8b398b198b26575a391a381a3ba93b1939873b573a27382735273ba815371a34132a03270a9409740b37587a375a390a3b193b783a073914387a175a1a471a371537143717031
private theorem box27686_24_gram746_checked : box27686_24_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram744_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram746_run (by decide +kernel)

def box27686_24_gram744 : Tree 12 := .split 20 0xb7a8b3989873ba81a031b3a897a387a375a381a3b193a98391735371a341a9409740b3a8a471a341 1 7 (-110156141819645) box27686_24_gram745 box27686_24_gram746
private theorem box27686_24_gram744_checked : box27686_24_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram744_run box27686_24_gram744_left_eq box27686_24_gram744_right_eq box27686_24_gram745_checked box27686_24_gram746_checked

private def box27686_24_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram743_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram747_run0 : Option (Grid 12) := box27686_24_gram747_run0Rows.map Grid.ofRows
private theorem box27686_24_gram747_run0_eq : (box27686_24_gram743_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram747_run0 := by decide +kernel

private theorem box27686_24_gram747_run : box27686_24_gram743_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram747_run0 :=
  box27686_24_gram747_run0_eq

def box27686_24_gram747 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram747_checked : box27686_24_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram747_run (by decide +kernel)

def box27686_24_gram743 : Tree 12 := .split 5 0x40319840807343717031 1 10 (170479254898819) box27686_24_gram744 box27686_24_gram747
private theorem box27686_24_gram743_checked : box27686_24_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram743_run box27686_24_gram743_left_eq box27686_24_gram743_right_eq box27686_24_gram744_checked box27686_24_gram747_checked

private def box27686_24_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram742_right.bind (run row27686Orientation.signs 5 0x98405073437170313270))).map Grid.toRows)
private def box27686_24_gram748_run0 : Option (Grid 12) := box27686_24_gram748_run0Rows.map Grid.ofRows
private theorem box27686_24_gram748_run0_eq : (box27686_24_gram742_right.bind (run row27686Orientation.signs 5 0x98405073437170313270)) = box27686_24_gram748_run0 := by decide +kernel

private theorem box27686_24_gram748_run : box27686_24_gram742_right.bind (run row27686Orientation.signs 5 0x98405073437170313270) = box27686_24_gram748_run0 :=
  box27686_24_gram748_run0_eq

private def box27686_24_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram748_run0 0 0 1 10 (170479254898819) false).map Grid.toRows)
private def box27686_24_gram748_left : Option (Grid 12) := box27686_24_gram748_leftRows.map Grid.ofRows
private theorem box27686_24_gram748_left_eq : splitChild? row27686Orientation.signs box27686_24_gram748_run0 0 0 1 10 (170479254898819) false = box27686_24_gram748_left := by decide +kernel

private def box27686_24_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram748_run0 0 0 1 10 (170479254898819) true).map Grid.toRows)
private def box27686_24_gram748_right : Option (Grid 12) := box27686_24_gram748_rightRows.map Grid.ofRows
private theorem box27686_24_gram748_right_eq : splitChild? row27686Orientation.signs box27686_24_gram748_run0 0 0 1 10 (170479254898819) true = box27686_24_gram748_right := by decide +kernel

private def box27686_24_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram748_left.bind (run row27686Orientation.signs 30 0xb7a8b39890a3ba81b1939873a27332a0a94097409140b3a875a381a390a3a273917387a1a341a0314031a940974087a381a390a382a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram749_run0 : Option (Grid 12) := box27686_24_gram749_run0Rows.map Grid.ofRows
private theorem box27686_24_gram749_run0_eq : (box27686_24_gram748_left.bind (run row27686Orientation.signs 30 0xb7a8b39890a3ba81b1939873a27332a0a94097409140b3a875a381a390a3a273917387a1a341a0314031a940974087a381a390a382a1a471a051a341)) = box27686_24_gram749_run0 := by decide +kernel

private theorem box27686_24_gram749_run : box27686_24_gram748_left.bind (run row27686Orientation.signs 30 0xb7a8b39890a3ba81b1939873a27332a0a94097409140b3a875a381a390a3a273917387a1a341a0314031a940974087a381a390a382a1a471a051a341) = box27686_24_gram749_run0 :=
  box27686_24_gram749_run0_eq

private def box27686_24_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram749_run0 0 0 1 7 (-110156141819645) false).map Grid.toRows)
private def box27686_24_gram749_left : Option (Grid 12) := box27686_24_gram749_leftRows.map Grid.ofRows
private theorem box27686_24_gram749_left_eq : splitChild? row27686Orientation.signs box27686_24_gram749_run0 0 0 1 7 (-110156141819645) false = box27686_24_gram749_left := by decide +kernel

private def box27686_24_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram749_run0 0 0 1 7 (-110156141819645) true).map Grid.toRows)
private def box27686_24_gram749_right : Option (Grid 12) := box27686_24_gram749_rightRows.map Grid.ofRows
private theorem box27686_24_gram749_right_eq : splitChild? row27686Orientation.signs box27686_24_gram749_run0 0 0 1 7 (-110156141819645) true = box27686_24_gram749_right := by decide +kernel

private def box27686_24_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram749_left.bind (run row27686Orientation.signs 29 0xb753b562b73232a0b3a9a9b8b2a8b398b2659873b573a27382735273ba81b781537132a0a9409740b198b193a273914375a1a4714371703132a0))).map Grid.toRows)
private def box27686_24_gram750_run0 : Option (Grid 12) := box27686_24_gram750_run0Rows.map Grid.ofRows
private theorem box27686_24_gram750_run0_eq : (box27686_24_gram749_left.bind (run row27686Orientation.signs 29 0xb753b562b73232a0b3a9a9b8b2a8b398b2659873b573a27382735273ba81b781537132a0a9409740b198b193a273914375a1a4714371703132a0)) = box27686_24_gram750_run0 := by decide +kernel

private theorem box27686_24_gram750_run : box27686_24_gram749_left.bind (run row27686Orientation.signs 29 0xb753b562b73232a0b3a9a9b8b2a8b398b2659873b573a27382735273ba81b781537132a0a9409740b198b193a273914375a1a4714371703132a0) = box27686_24_gram750_run0 :=
  box27686_24_gram750_run0_eq

def box27686_24_gram750 : Tree 12 := .close 29 0xb753b562b73232a0b3a9a9b8b2a8b398b2659873b573a27382735273ba81b781537132a0a9409740b198b193a273914375a1a4714371703132a0
private theorem box27686_24_gram750_checked : box27686_24_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram750_run (by decide +kernel)

private def box27686_24_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram749_right.bind (run row27686Orientation.signs 32 0xb265b574b493b2735273b753b562b732547132a0b7a8b2a8b398b375b26575a39873b573a27382735273ba81b7815371a34132709740b7a8b19875a3b193914387a175a1a471537143717031))).map Grid.toRows)
private def box27686_24_gram751_run0 : Option (Grid 12) := box27686_24_gram751_run0Rows.map Grid.ofRows
private theorem box27686_24_gram751_run0_eq : (box27686_24_gram749_right.bind (run row27686Orientation.signs 32 0xb265b574b493b2735273b753b562b732547132a0b7a8b2a8b398b375b26575a39873b573a27382735273ba81b7815371a34132709740b7a8b19875a3b193914387a175a1a471537143717031)) = box27686_24_gram751_run0 := by decide +kernel

private def box27686_24_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram751_run0.bind (run row27686Orientation.signs 6 0xb265b574b493b2735273b753))).map Grid.toRows)
private def box27686_24_gram751_run32 : Option (Grid 12) := box27686_24_gram751_run32Rows.map Grid.ofRows
private theorem box27686_24_gram751_run32_eq : (box27686_24_gram751_run0.bind (run row27686Orientation.signs 6 0xb265b574b493b2735273b753)) = box27686_24_gram751_run32 := by decide +kernel

private theorem box27686_24_gram751_run : box27686_24_gram749_right.bind (run row27686Orientation.signs 38 0xb265b574b493b2735273b753b562b732547132a0b7a8b2a8b398b375b26575a39873b573a27382735273ba81b7815371a34132709740b7a8b19875a3b193914387a175a1a471537143717031) = box27686_24_gram751_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb265b574b493b2735273b753b562b732547132a0b7a8b2a8b398b375b26575a39873b573a27382735273ba81b7815371a34132709740b7a8b19875a3b193914387a175a1a471537143717031 box27686_24_gram751_run0_eq (box27686_24_gram751_run32_eq)

def box27686_24_gram751 : Tree 12 := .close 38 0xb265b574b493b2735273b753b562b732547132a0b7a8b2a8b398b375b26575a39873b573a27382735273ba81b7815371a34132709740b7a8b19875a3b193914387a175a1a471537143717031
private theorem box27686_24_gram751_checked : box27686_24_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram749_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram751_run (by decide +kernel)

def box27686_24_gram749 : Tree 12 := .split 30 0xb7a8b39890a3ba81b1939873a27332a0a94097409140b3a875a381a390a3a273917387a1a341a0314031a940974087a381a390a382a1a471a051a341 1 7 (-110156141819645) box27686_24_gram750 box27686_24_gram751
private theorem box27686_24_gram749_checked : box27686_24_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram748_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram749_run box27686_24_gram749_left_eq box27686_24_gram749_right_eq box27686_24_gram750_checked box27686_24_gram751_checked

private def box27686_24_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram748_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram752_run0 : Option (Grid 12) := box27686_24_gram752_run0Rows.map Grid.ofRows
private theorem box27686_24_gram752_run0_eq : (box27686_24_gram748_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram752_run0 := by decide +kernel

private theorem box27686_24_gram752_run : box27686_24_gram748_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram752_run0 :=
  box27686_24_gram752_run0_eq

def box27686_24_gram752 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram752_checked : box27686_24_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram748_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram752_run (by decide +kernel)

def box27686_24_gram748 : Tree 12 := .split 5 0x98405073437170313270 1 10 (170479254898819) box27686_24_gram749 box27686_24_gram752
private theorem box27686_24_gram748_checked : box27686_24_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram748_run box27686_24_gram748_left_eq box27686_24_gram748_right_eq box27686_24_gram749_checked box27686_24_gram752_checked

def box27686_24_gram742 : Tree 12 := .split 5 0x97a375a3a940a4718471 3 7 (7441374756564) box27686_24_gram743 box27686_24_gram748
private theorem box27686_24_gram742_checked : box27686_24_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram741_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram742_run box27686_24_gram742_left_eq box27686_24_gram742_right_eq box27686_24_gram743_checked box27686_24_gram748_checked

private def box27686_24_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram741_right.bind (run row27686Orientation.signs 32 0xa341a0314031a9409840b3a843a781a371a3ba81a341b193a273a073914387a1a47143717031403132a0b3a843a775a381a371a3a273a073a341327043a773a1a4717031))).map Grid.toRows)
private def box27686_24_gram753_run0 : Option (Grid 12) := box27686_24_gram753_run0Rows.map Grid.ofRows
private theorem box27686_24_gram753_run0_eq : (box27686_24_gram741_right.bind (run row27686Orientation.signs 32 0xa341a0314031a9409840b3a843a781a371a3ba81a341b193a273a073914387a1a47143717031403132a0b3a843a775a381a371a3a273a073a341327043a773a1a4717031)) = box27686_24_gram753_run0 := by decide +kernel

private def box27686_24_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram753_run0.bind (run row27686Orientation.signs 2 0xa341a031))).map Grid.toRows)
private def box27686_24_gram753_run32 : Option (Grid 12) := box27686_24_gram753_run32Rows.map Grid.ofRows
private theorem box27686_24_gram753_run32_eq : (box27686_24_gram753_run0.bind (run row27686Orientation.signs 2 0xa341a031)) = box27686_24_gram753_run32 := by decide +kernel

private theorem box27686_24_gram753_run : box27686_24_gram741_right.bind (run row27686Orientation.signs 34 0xa341a0314031a9409840b3a843a781a371a3ba81a341b193a273a073914387a1a47143717031403132a0b3a843a775a381a371a3a273a073a341327043a773a1a4717031) = box27686_24_gram753_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa341a0314031a9409840b3a843a781a371a3ba81a341b193a273a073914387a1a47143717031403132a0b3a843a775a381a371a3a273a073a341327043a773a1a4717031 box27686_24_gram753_run0_eq (box27686_24_gram753_run32_eq)

private def box27686_24_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram753_run32 0 0 3 7 (8627592594128) false).map Grid.toRows)
private def box27686_24_gram753_left : Option (Grid 12) := box27686_24_gram753_leftRows.map Grid.ofRows
private theorem box27686_24_gram753_left_eq : splitChild? row27686Orientation.signs box27686_24_gram753_run32 0 0 3 7 (8627592594128) false = box27686_24_gram753_left := by decide +kernel

private def box27686_24_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram753_run32 0 0 3 7 (8627592594128) true).map Grid.toRows)
private def box27686_24_gram753_right : Option (Grid 12) := box27686_24_gram753_rightRows.map Grid.ofRows
private theorem box27686_24_gram753_right_eq : splitChild? row27686Orientation.signs box27686_24_gram753_run32 0 0 3 7 (8627592594128) true = box27686_24_gram753_right := by decide +kernel

private def box27686_24_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram753_left.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173914387a185a175a173a1a471a371537143717031403132a0a94098409740b7a843a797a387a375a391a371a390a370a3b783a273a173a07353714371703132a0))).map Grid.toRows)
private def box27686_24_gram754_run0 : Option (Grid 12) := box27686_24_gram754_run0Rows.map Grid.ofRows
private theorem box27686_24_gram754_run0_eq : (box27686_24_gram753_left.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173914387a185a175a173a1a471a371537143717031403132a0a94098409740b7a843a797a387a375a391a371a390a370a3b783a273a173a07353714371703132a0)) = box27686_24_gram754_run0 := by decide +kernel

private def box27686_24_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram754_run0.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173))).map Grid.toRows)
private def box27686_24_gram754_run32 : Option (Grid 12) := box27686_24_gram754_run32Rows.map Grid.ofRows
private theorem box27686_24_gram754_run32_eq : (box27686_24_gram754_run0.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173)) = box27686_24_gram754_run32 := by decide +kernel

private def box27686_24_gram754_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram754_run32.bind (run row27686Orientation.signs 4 0xb795b78587a375a3))).map Grid.toRows)
private def box27686_24_gram754_run64 : Option (Grid 12) := box27686_24_gram754_run64Rows.map Grid.ofRows
private theorem box27686_24_gram754_run64_eq : (box27686_24_gram754_run32.bind (run row27686Orientation.signs 4 0xb795b78587a375a3)) = box27686_24_gram754_run64 := by decide +kernel

private theorem box27686_24_gram754_run : box27686_24_gram753_left.bind (run row27686Orientation.signs 68 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173914387a185a175a173a1a471a371537143717031403132a0a94098409740b7a843a797a387a375a391a371a390a370a3b783a273a173a07353714371703132a0) = box27686_24_gram754_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173914387a185a175a173a1a471a371537143717031403132a0a94098409740b7a843a797a387a375a391a371a390a370a3b783a273a173a07353714371703132a0 box27686_24_gram754_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173 box27686_24_gram754_run32_eq (box27686_24_gram754_run64_eq))

def box27686_24_gram754 : Tree 12 := .close 68 0xb795b78587a375a3b793b57395738573b56287a185a175a173a1b7815371a341974095b8b2a8b398b375b26597a387a375a381a3ba93b193a9739873b5738573a27382735273a173914387a185a175a173a1a471a371537143717031403132a0a94098409740b7a843a797a387a375a391a371a390a370a3b783a273a173a07353714371703132a0
private theorem box27686_24_gram754_checked : box27686_24_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram753_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram754_run (by decide +kernel)

private def box27686_24_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram753_right.bind (run row27686Orientation.signs 32 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140b3a843a787a375a381a371a390a380a38493a273a47184715371a341a031403132a0a940984043a787a375a390a38493a273a173a073807353714371703132a0))).map Grid.toRows)
private def box27686_24_gram755_run0 : Option (Grid 12) := box27686_24_gram755_run0Rows.map Grid.ofRows
private theorem box27686_24_gram755_run0_eq : (box27686_24_gram753_right.bind (run row27686Orientation.signs 32 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140b3a843a787a375a381a371a390a380a38493a273a47184715371a341a031403132a0a940984043a787a375a390a38493a273a173a073807353714371703132a0)) = box27686_24_gram755_run0 := by decide +kernel

private def box27686_24_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram755_run0.bind (run row27686Orientation.signs 32 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140))).map Grid.toRows)
private def box27686_24_gram755_run32 : Option (Grid 12) := box27686_24_gram755_run32Rows.map Grid.ofRows
private theorem box27686_24_gram755_run32_eq : (box27686_24_gram755_run0.bind (run row27686Orientation.signs 32 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140)) = box27686_24_gram755_run32 := by decide +kernel

private def box27686_24_gram755_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram755_run32.bind (run row27686Orientation.signs 25 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a47184715471))).map Grid.toRows)
private def box27686_24_gram755_run64 : Option (Grid 12) := box27686_24_gram755_run64Rows.map Grid.ofRows
private theorem box27686_24_gram755_run64_eq : (box27686_24_gram755_run32.bind (run row27686Orientation.signs 25 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a47184715471)) = box27686_24_gram755_run64 := by decide +kernel

private theorem box27686_24_gram755_run : box27686_24_gram753_right.bind (run row27686Orientation.signs 89 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140b3a843a787a375a381a371a390a380a38493a273a47184715371a341a031403132a0a940984043a787a375a390a38493a273a173a073807353714371703132a0) = box27686_24_gram755_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140b3a843a787a375a381a371a390a380a38493a273a47184715371a341a031403132a0a940984043a787a375a390a38493a273a173a073807353714371703132a0 box27686_24_gram755_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140 box27686_24_gram755_run32_eq (box27686_24_gram755_run64_eq))

def box27686_24_gram755 : Tree 12 := .close 89 0x43b9b485b37575a38493b56285a1b781b2a843a752b6b265ba93b193b5738573a273827352739143b562b781a471847154715371a34132a0a940b7a8b3a8b2a8b39843a787a375a390a3ba93b193a27382735273a173a073914387a182a1a4715371a341a0317031403132a0a94098409140b3a843a787a375a381a371a390a380a38493a273a47184715371a341a031403132a0a940984043a787a375a390a38493a273a173a073807353714371703132a0
private theorem box27686_24_gram755_checked : box27686_24_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram753_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram755_run (by decide +kernel)

def box27686_24_gram753 : Tree 12 := .split 34 0xa341a0314031a9409840b3a843a781a371a3ba81a341b193a273a073914387a1a47143717031403132a0b3a843a775a381a371a3a273a073a341327043a773a1a4717031 3 7 (8627592594128) box27686_24_gram754 box27686_24_gram755
private theorem box27686_24_gram753_checked : box27686_24_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram741_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram753_run box27686_24_gram753_left_eq box27686_24_gram753_right_eq box27686_24_gram754_checked box27686_24_gram755_checked

def box27686_24_gram741 : Tree 12 := .split 12 0xa983a341403198408471437184a787a380a387a1a471a031 1 7 (-102815286909473) box27686_24_gram742 box27686_24_gram753
private theorem box27686_24_gram741_checked : box27686_24_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram740_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram741_run box27686_24_gram741_left_eq box27686_24_gram741_right_eq box27686_24_gram742_checked box27686_24_gram753_checked

private def box27686_24_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram740_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram756_run0 : Option (Grid 12) := box27686_24_gram756_run0Rows.map Grid.ofRows
private theorem box27686_24_gram756_run0_eq : (box27686_24_gram740_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram756_run0 := by decide +kernel

private theorem box27686_24_gram756_run : box27686_24_gram740_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram756_run0 :=
  box27686_24_gram756_run0_eq

def box27686_24_gram756 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram756_checked : box27686_24_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram756_run (by decide +kernel)

def box27686_24_gram740 : Tree 12 := .split 0 0x0 1 10 (178007095445145) box27686_24_gram741 box27686_24_gram756
private theorem box27686_24_gram740_checked : box27686_24_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram738_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram740_run box27686_24_gram740_left_eq box27686_24_gram740_right_eq box27686_24_gram741_checked box27686_24_gram756_checked

def box27686_24_gram738 : Tree 12 := .split 4 0x43a771a3a471a351 3 7 (-4380063903354) box27686_24_gram739 box27686_24_gram740
theorem box27686_24_gram738_checked : box27686_24_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram738_run box27686_24_gram738_left_eq box27686_24_gram738_right_eq box27686_24_gram739_checked box27686_24_gram740_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
