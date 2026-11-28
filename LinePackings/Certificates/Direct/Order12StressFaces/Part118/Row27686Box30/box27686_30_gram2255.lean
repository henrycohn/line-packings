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
private def box27686_30_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2254_left.bind (run row27686Orientation.signs 4 0x98a3a34143719240))).map Grid.toRows)
private def box27686_30_gram2255_run0 : Option (Grid 12) := box27686_30_gram2255_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2255_run0_eq : (box27686_30_gram2254_left.bind (run row27686Orientation.signs 4 0x98a3a34143719240)) = box27686_30_gram2255_run0 := by decide +kernel

private theorem box27686_30_gram2255_run : box27686_30_gram2254_left.bind (run row27686Orientation.signs 4 0x98a3a34143719240) = box27686_30_gram2255_run0 :=
  box27686_30_gram2255_run0_eq

private def box27686_30_gram2255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2255_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram2255_left : Option (Grid 12) := box27686_30_gram2255_leftRows.map Grid.ofRows
private theorem box27686_30_gram2255_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2255_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2255_left := by decide +kernel

private def box27686_30_gram2255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2255_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram2255_right : Option (Grid 12) := box27686_30_gram2255_rightRows.map Grid.ofRows
private theorem box27686_30_gram2255_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2255_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2255_right := by decide +kernel

private def box27686_30_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2255_left.bind (run row27686Orientation.signs 8 0x9840807384a787a38493a471a051a341))).map Grid.toRows)
private def box27686_30_gram2256_run0 : Option (Grid 12) := box27686_30_gram2256_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2256_run0_eq : (box27686_30_gram2255_left.bind (run row27686Orientation.signs 8 0x9840807384a787a38493a471a051a341)) = box27686_30_gram2256_run0 := by decide +kernel

private theorem box27686_30_gram2256_run : box27686_30_gram2255_left.bind (run row27686Orientation.signs 8 0x9840807384a787a38493a471a051a341) = box27686_30_gram2256_run0 :=
  box27686_30_gram2256_run0_eq

private def box27686_30_gram2256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2256_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2256_left : Option (Grid 12) := box27686_30_gram2256_leftRows.map Grid.ofRows
private theorem box27686_30_gram2256_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2256_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2256_left := by decide +kernel

private def box27686_30_gram2256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2256_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2256_right : Option (Grid 12) := box27686_30_gram2256_rightRows.map Grid.ofRows
private theorem box27686_30_gram2256_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2256_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2256_right := by decide +kernel

private def box27686_30_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2256_left.bind (run row27686Orientation.signs 19 0xa940974087a390a3a983a0735371a3414031a94098408493a073807375a1a471847143717031))).map Grid.toRows)
private def box27686_30_gram2257_run0 : Option (Grid 12) := box27686_30_gram2257_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2257_run0_eq : (box27686_30_gram2256_left.bind (run row27686Orientation.signs 19 0xa940974087a390a3a983a0735371a3414031a94098408493a073807375a1a471847143717031)) = box27686_30_gram2257_run0 := by decide +kernel

private theorem box27686_30_gram2257_run : box27686_30_gram2256_left.bind (run row27686Orientation.signs 19 0xa940974087a390a3a983a0735371a3414031a94098408493a073807375a1a471847143717031) = box27686_30_gram2257_run0 :=
  box27686_30_gram2257_run0_eq

private def box27686_30_gram2257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2257_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2257_left : Option (Grid 12) := box27686_30_gram2257_leftRows.map Grid.ofRows
private theorem box27686_30_gram2257_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2257_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2257_left := by decide +kernel

private def box27686_30_gram2257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2257_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2257_right : Option (Grid 12) := box27686_30_gram2257_rightRows.map Grid.ofRows
private theorem box27686_30_gram2257_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2257_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2257_right := by decide +kernel

private def box27686_30_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2257_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a852b6b265b2a38793b573ba81b781a9409740b3a9b7a8b1988793b1938193ba839873a27352739173907340313270a9409740b3a9b39897a387a39873907343717031))).map Grid.toRows)
private def box27686_30_gram2258_run0 : Option (Grid 12) := box27686_30_gram2258_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2258_run0_eq : (box27686_30_gram2257_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a852b6b265b2a38793b573ba81b781a9409740b3a9b7a8b1988793b1938193ba839873a27352739173907340313270a9409740b3a9b39897a387a39873907343717031)) = box27686_30_gram2258_run0 := by decide +kernel

private def box27686_30_gram2258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2258_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b732b3a9b7a852b6))).map Grid.toRows)
private def box27686_30_gram2258_run32 : Option (Grid 12) := box27686_30_gram2258_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2258_run32_eq : (box27686_30_gram2258_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b732b3a9b7a852b6)) = box27686_30_gram2258_run32 := by decide +kernel

private theorem box27686_30_gram2258_run : box27686_30_gram2257_left.bind (run row27686Orientation.signs 40 0x52b6b265b573b273b732b3a9b7a852b6b265b2a38793b573ba81b781a9409740b3a9b7a8b1988793b1938193ba839873a27352739173907340313270a9409740b3a9b39897a387a39873907343717031) = box27686_30_gram2258_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b573b273b732b3a9b7a852b6b265b2a38793b573ba81b781a9409740b3a9b7a8b1988793b1938193ba839873a27352739173907340313270a9409740b3a9b39897a387a39873907343717031 box27686_30_gram2258_run0_eq (box27686_30_gram2258_run32_eq)

def box27686_30_gram2258 : Tree 12 := .close 40 0x52b6b265b573b273b732b3a9b7a852b6b265b2a38793b573ba81b781a9409740b3a9b7a8b1988793b1938193ba839873a27352739173907340313270a9409740b3a9b39897a387a39873907343717031
private theorem box27686_30_gram2258_checked : box27686_30_gram2258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2257_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2258_run (by decide +kernel)

private def box27686_30_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2257_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3b573a27352732173ba81b781a34132a0a490b3a9b7a8b19875a38793b1938193ba83a9839873a2739173a3413270a9409740b3a9b3989873a07390735371437132717031))).map Grid.toRows)
private def box27686_30_gram2259_run0 : Option (Grid 12) := box27686_30_gram2259_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2259_run0_eq : (box27686_30_gram2257_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3b573a27352732173ba81b781a34132a0a490b3a9b7a8b19875a38793b1938193ba83a9839873a2739173a3413270a9409740b3a9b3989873a07390735371437132717031)) = box27686_30_gram2259_run0 := by decide +kernel

private def box27686_30_gram2259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2259_run0.bind (run row27686Orientation.signs 7 0xa152a25152b6b265b2a3b573a273))).map Grid.toRows)
private def box27686_30_gram2259_run32 : Option (Grid 12) := box27686_30_gram2259_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2259_run32_eq : (box27686_30_gram2259_run0.bind (run row27686Orientation.signs 7 0xa152a25152b6b265b2a3b573a273)) = box27686_30_gram2259_run32 := by decide +kernel

private theorem box27686_30_gram2259_run : box27686_30_gram2257_right.bind (run row27686Orientation.signs 39 0xa152a25152b6b265b2a3b573a27352732173ba81b781a34132a0a490b3a9b7a8b19875a38793b1938193ba83a9839873a2739173a3413270a9409740b3a9b3989873a07390735371437132717031) = box27686_30_gram2259_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa152a25152b6b265b2a3b573a27352732173ba81b781a34132a0a490b3a9b7a8b19875a38793b1938193ba83a9839873a2739173a3413270a9409740b3a9b3989873a07390735371437132717031 box27686_30_gram2259_run0_eq (box27686_30_gram2259_run32_eq)

def box27686_30_gram2259 : Tree 12 := .close 39 0xa152a25152b6b265b2a3b573a27352732173ba81b781a34132a0a490b3a9b7a8b19875a38793b1938193ba83a9839873a2739173a3413270a9409740b3a9b3989873a07390735371437132717031
private theorem box27686_30_gram2259_checked : box27686_30_gram2259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2257_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2259_run (by decide +kernel)

def box27686_30_gram2257 : Tree 12 := .split 19 0xa940974087a390a3a983a0735371a3414031a94098408493a073807375a1a471847143717031 3 7 (27674355206101) box27686_30_gram2258 box27686_30_gram2259
private theorem box27686_30_gram2257_checked : box27686_30_gram2257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2256_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2257_run box27686_30_gram2257_left_eq box27686_30_gram2257_right_eq box27686_30_gram2258_checked box27686_30_gram2259_checked

private def box27686_30_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2256_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371))).map Grid.toRows)
private def box27686_30_gram2260_run0 : Option (Grid 12) := box27686_30_gram2260_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2260_run0_eq : (box27686_30_gram2256_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371)) = box27686_30_gram2260_run0 := by decide +kernel

private theorem box27686_30_gram2260_run : box27686_30_gram2256_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371) = box27686_30_gram2260_run0 :=
  box27686_30_gram2260_run0_eq

private def box27686_30_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2260_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2260_left : Option (Grid 12) := box27686_30_gram2260_leftRows.map Grid.ofRows
private theorem box27686_30_gram2260_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2260_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2260_left := by decide +kernel

private def box27686_30_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2260_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2260_right : Option (Grid 12) := box27686_30_gram2260_rightRows.map Grid.ofRows
private theorem box27686_30_gram2260_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2260_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2260_right := by decide +kernel

private def box27686_30_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2260_left.bind (run row27686Orientation.signs 18 0xb783a940b3988793987397408793907397409073974087a32173a3414031327043717031))).map Grid.toRows)
private def box27686_30_gram2261_run0 : Option (Grid 12) := box27686_30_gram2261_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2261_run0_eq : (box27686_30_gram2260_left.bind (run row27686Orientation.signs 18 0xb783a940b3988793987397408793907397409073974087a32173a3414031327043717031)) = box27686_30_gram2261_run0 := by decide +kernel

private theorem box27686_30_gram2261_run : box27686_30_gram2260_left.bind (run row27686Orientation.signs 18 0xb783a940b3988793987397408793907397409073974087a32173a3414031327043717031) = box27686_30_gram2261_run0 :=
  box27686_30_gram2261_run0_eq

private def box27686_30_gram2261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2261_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2261_left : Option (Grid 12) := box27686_30_gram2261_leftRows.map Grid.ofRows
private theorem box27686_30_gram2261_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2261_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2261_left := by decide +kernel

private def box27686_30_gram2261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2261_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2261_right : Option (Grid 12) := box27686_30_gram2261_rightRows.map Grid.ofRows
private theorem box27686_30_gram2261_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2261_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2261_right := by decide +kernel

private def box27686_30_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2261_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b598b39852b6b26598a3b2a3ba839873b5739573857332a0b3a9b398b79497a387a3a9839873a273527385715371a34132a0a94087a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2262_run0 : Option (Grid 12) := box27686_30_gram2262_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2262_run0_eq : (box27686_30_gram2261_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b598b39852b6b26598a3b2a3ba839873b5739573857332a0b3a9b398b79497a387a3a9839873a273527385715371a34132a0a94087a390a3a983a07375a1a471a051a341)) = box27686_30_gram2262_run0 := by decide +kernel

private def box27686_30_gram2262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2262_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b562b732b7a8b598b398))).map Grid.toRows)
private def box27686_30_gram2262_run32 : Option (Grid 12) := box27686_30_gram2262_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2262_run32_eq : (box27686_30_gram2262_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b562b732b7a8b598b398)) = box27686_30_gram2262_run32 := by decide +kernel

private theorem box27686_30_gram2262_run : box27686_30_gram2261_left.bind (run row27686Orientation.signs 41 0xb265b573b273b753b562b732b7a8b598b39852b6b26598a3b2a3ba839873b5739573857332a0b3a9b398b79497a387a3a9839873a273527385715371a34132a0a94087a390a3a983a07375a1a471a051a341) = box27686_30_gram2262_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b562b732b7a8b598b39852b6b26598a3b2a3ba839873b5739573857332a0b3a9b398b79497a387a3a9839873a273527385715371a34132a0a94087a390a3a983a07375a1a471a051a341 box27686_30_gram2262_run0_eq (box27686_30_gram2262_run32_eq)

def box27686_30_gram2262 : Tree 12 := .close 41 0xb265b573b273b753b562b732b7a8b598b39852b6b26598a3b2a3ba839873b5739573857332a0b3a9b398b79497a387a3a9839873a273527385715371a34132a0a94087a390a3a983a07375a1a471a051a341
private theorem box27686_30_gram2262_checked : box27686_30_gram2262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2261_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2262_run (by decide +kernel)

private def box27686_30_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2261_right.bind (run row27686Orientation.signs 32 0xa963a6536372769163a996b861a59671a6218621762186b961a596a3819398738273917376a2635296716351a62161a576a2a621a9409740914061a5a62187a390a3a273527391732173a0736152a34132a0a940a6755273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2263_run0 : Option (Grid 12) := box27686_30_gram2263_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2263_run0_eq : (box27686_30_gram2261_right.bind (run row27686Orientation.signs 32 0xa963a6536372769163a996b861a59671a6218621762186b961a596a3819398738273917376a2635296716351a62161a576a2a621a9409740914061a5a62187a390a3a273527391732173a0736152a34132a0a940a6755273a07375a1a471a051a341)) = box27686_30_gram2263_run0 := by decide +kernel

private def box27686_30_gram2263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2263_run0.bind (run row27686Orientation.signs 17 0xa963a6536372769163a996b861a59671a6218621762186b961a596a3819398738273))).map Grid.toRows)
private def box27686_30_gram2263_run32 : Option (Grid 12) := box27686_30_gram2263_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2263_run32_eq : (box27686_30_gram2263_run0.bind (run row27686Orientation.signs 17 0xa963a6536372769163a996b861a59671a6218621762186b961a596a3819398738273)) = box27686_30_gram2263_run32 := by decide +kernel

private theorem box27686_30_gram2263_run : box27686_30_gram2261_right.bind (run row27686Orientation.signs 49 0xa963a6536372769163a996b861a59671a6218621762186b961a596a3819398738273917376a2635296716351a62161a576a2a621a9409740914061a5a62187a390a3a273527391732173a0736152a34132a0a940a6755273a07375a1a471a051a341) = box27686_30_gram2263_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa963a6536372769163a996b861a59671a6218621762186b961a596a3819398738273917376a2635296716351a62161a576a2a621a9409740914061a5a62187a390a3a273527391732173a0736152a34132a0a940a6755273a07375a1a471a051a341 box27686_30_gram2263_run0_eq (box27686_30_gram2263_run32_eq)

def box27686_30_gram2263 : Tree 12 := .close 49 0xa963a6536372769163a996b861a59671a6218621762186b961a596a3819398738273917376a2635296716351a62161a576a2a621a9409740914061a5a62187a390a3a273527391732173a0736152a34132a0a940a6755273a07375a1a471a051a341
private theorem box27686_30_gram2263_checked : box27686_30_gram2263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2261_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2263_run (by decide +kernel)

def box27686_30_gram2261 : Tree 12 := .split 18 0xb783a940b3988793987397408793907397409073974087a32173a3414031327043717031 1 10 (147763657034532) box27686_30_gram2262 box27686_30_gram2263
private theorem box27686_30_gram2261_checked : box27686_30_gram2261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2260_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2261_run box27686_30_gram2261_left_eq box27686_30_gram2261_right_eq box27686_30_gram2262_checked box27686_30_gram2263_checked

private def box27686_30_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2260_right.bind (run row27686Orientation.signs 13 0xb398987387932173974087a3a341403132708493537143717031))).map Grid.toRows)
private def box27686_30_gram2264_run0 : Option (Grid 12) := box27686_30_gram2264_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2264_run0_eq : (box27686_30_gram2260_right.bind (run row27686Orientation.signs 13 0xb398987387932173974087a3a341403132708493537143717031)) = box27686_30_gram2264_run0 := by decide +kernel

private theorem box27686_30_gram2264_run : box27686_30_gram2260_right.bind (run row27686Orientation.signs 13 0xb398987387932173974087a3a341403132708493537143717031) = box27686_30_gram2264_run0 :=
  box27686_30_gram2264_run0_eq

private def box27686_30_gram2264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2264_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2264_left : Option (Grid 12) := box27686_30_gram2264_leftRows.map Grid.ofRows
private theorem box27686_30_gram2264_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2264_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2264_left := by decide +kernel

private def box27686_30_gram2264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2264_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2264_right : Option (Grid 12) := box27686_30_gram2264_rightRows.map Grid.ofRows
private theorem box27686_30_gram2264_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2264_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2264_right := by decide +kernel

private def box27686_30_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2264_left.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b781b398b198b794917497a38793b1938193a98398739173a341a940974097a387a390a3a98375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2265_run0 : Option (Grid 12) := box27686_30_gram2265_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2265_run0_eq : (box27686_30_gram2264_left.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b781b398b198b794917497a38793b1938193a98398739173a341a940974097a387a390a3a98375a1a471a051a341)) = box27686_30_gram2265_run0 := by decide +kernel

private theorem box27686_30_gram2265_run : box27686_30_gram2264_left.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b781b398b198b794917497a38793b1938193a98398739173a341a940974097a387a390a3a98375a1a471a051a341) = box27686_30_gram2265_run0 :=
  box27686_30_gram2265_run0_eq

def box27686_30_gram2265 : Tree 12 := .close 30 0x52b6b265b2a3b573a2735273ba81b781b398b198b794917497a38793b1938193a98398739173a341a940974097a387a390a3a98375a1a471a051a341
private theorem box27686_30_gram2265_checked : box27686_30_gram2265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2264_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2265_run (by decide +kernel)

private def box27686_30_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2264_right.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b3a9b2a852b661a5b265b184b2a3b573a27382735273ba81b781a621a940b3a9b7a8b398b19884a761a590a38793b1938193ba83987391732173a62132a0a94097409140b3a8b39887a390a3a9839873a273a07361525371a34132a0a94087a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2266_run0 : Option (Grid 12) := box27686_30_gram2266_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2266_run0_eq : (box27686_30_gram2264_right.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b3a9b2a852b661a5b265b184b2a3b573a27382735273ba81b781a621a940b3a9b7a8b398b19884a761a590a38793b1938193ba83987391732173a62132a0a94097409140b3a8b39887a390a3a9839873a273a07361525371a34132a0a94087a3a2735273a07375a1a471a051a341)) = box27686_30_gram2266_run0 := by decide +kernel

private def box27686_30_gram2266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2266_run0.bind (run row27686Orientation.signs 28 0xb753b562b732b26132a0b3a9b2a852b661a5b265b184b2a3b573a27382735273ba81b781a621a940b3a9b7a8b398b19884a761a590a38793))).map Grid.toRows)
private def box27686_30_gram2266_run32 : Option (Grid 12) := box27686_30_gram2266_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2266_run32_eq : (box27686_30_gram2266_run0.bind (run row27686Orientation.signs 28 0xb753b562b732b26132a0b3a9b2a852b661a5b265b184b2a3b573a27382735273ba81b781a621a940b3a9b7a8b398b19884a761a590a38793)) = box27686_30_gram2266_run32 := by decide +kernel

private theorem box27686_30_gram2266_run : box27686_30_gram2264_right.bind (run row27686Orientation.signs 60 0xb753b562b732b26132a0b3a9b2a852b661a5b265b184b2a3b573a27382735273ba81b781a621a940b3a9b7a8b398b19884a761a590a38793b1938193ba83987391732173a62132a0a94097409140b3a8b39887a390a3a9839873a273a07361525371a34132a0a94087a3a2735273a07375a1a471a051a341) = box27686_30_gram2266_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb753b562b732b26132a0b3a9b2a852b661a5b265b184b2a3b573a27382735273ba81b781a621a940b3a9b7a8b398b19884a761a590a38793b1938193ba83987391732173a62132a0a94097409140b3a8b39887a390a3a9839873a273a07361525371a34132a0a94087a3a2735273a07375a1a471a051a341 box27686_30_gram2266_run0_eq (box27686_30_gram2266_run32_eq)

def box27686_30_gram2266 : Tree 12 := .close 60 0xb753b562b732b26132a0b3a9b2a852b661a5b265b184b2a3b573a27382735273ba81b781a621a940b3a9b7a8b398b19884a761a590a38793b1938193ba83987391732173a62132a0a94097409140b3a8b39887a390a3a9839873a273a07361525371a34132a0a94087a3a2735273a07375a1a471a051a341
private theorem box27686_30_gram2266_checked : box27686_30_gram2266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2264_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2266_run (by decide +kernel)

def box27686_30_gram2264 : Tree 12 := .split 13 0xb398987387932173974087a3a341403132708493537143717031 1 10 (147763657034532) box27686_30_gram2265 box27686_30_gram2266
private theorem box27686_30_gram2264_checked : box27686_30_gram2264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2260_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2264_run box27686_30_gram2264_left_eq box27686_30_gram2264_right_eq box27686_30_gram2265_checked box27686_30_gram2266_checked

def box27686_30_gram2260 : Tree 12 := .split 7 0x53719840849375a1a47184716371 3 7 (27674355206101) box27686_30_gram2261 box27686_30_gram2264
private theorem box27686_30_gram2260_checked : box27686_30_gram2260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2256_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2260_run box27686_30_gram2260_left_eq box27686_30_gram2260_right_eq box27686_30_gram2261_checked box27686_30_gram2264_checked

def box27686_30_gram2256 : Tree 12 := .split 8 0x9840807384a787a38493a471a051a341 1 7 (-106544671236398) box27686_30_gram2257 box27686_30_gram2260
private theorem box27686_30_gram2256_checked : box27686_30_gram2256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2255_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2256_run box27686_30_gram2256_left_eq box27686_30_gram2256_right_eq box27686_30_gram2257_checked box27686_30_gram2260_checked

private def box27686_30_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2255_right.bind (run row27686Orientation.signs 19 0x984084a761a5a67587a375a380a38493a0735371a341403198a375a182a180a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2267_run0 : Option (Grid 12) := box27686_30_gram2267_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2267_run0_eq : (box27686_30_gram2255_right.bind (run row27686Orientation.signs 19 0x984084a761a5a67587a375a380a38493a0735371a341403198a375a182a180a1a471a051a341)) = box27686_30_gram2267_run0 := by decide +kernel

private theorem box27686_30_gram2267_run : box27686_30_gram2255_right.bind (run row27686Orientation.signs 19 0x984084a761a5a67587a375a380a38493a0735371a341403198a375a182a180a1a471a051a341) = box27686_30_gram2267_run0 :=
  box27686_30_gram2267_run0_eq

private def box27686_30_gram2267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2267_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2267_left : Option (Grid 12) := box27686_30_gram2267_leftRows.map Grid.ofRows
private theorem box27686_30_gram2267_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2267_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2267_left := by decide +kernel

private def box27686_30_gram2267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2267_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2267_right : Option (Grid 12) := box27686_30_gram2267_rightRows.map Grid.ofRows
private theorem box27686_30_gram2267_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2267_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2267_right := by decide +kernel

private def box27686_30_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2267_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0b3989873a27332a09740a27332a0b3a875a390a3a273a073a341403132a0a940a273a073a471537143717031))).map Grid.toRows)
private def box27686_30_gram2268_run0 : Option (Grid 12) := box27686_30_gram2268_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2268_run0_eq : (box27686_30_gram2267_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0b3989873a27332a09740a27332a0b3a875a390a3a273a073a341403132a0a940a273a073a471537143717031)) = box27686_30_gram2268_run0 := by decide +kernel

private theorem box27686_30_gram2268_run : box27686_30_gram2267_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0b3989873a27332a09740a27332a0b3a875a390a3a273a073a341403132a0a940a273a073a471537143717031) = box27686_30_gram2268_run0 :=
  box27686_30_gram2268_run0_eq

private def box27686_30_gram2268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2268_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2268_left : Option (Grid 12) := box27686_30_gram2268_leftRows.map Grid.ofRows
private theorem box27686_30_gram2268_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2268_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2268_left := by decide +kernel

private def box27686_30_gram2268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2268_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2268_right : Option (Grid 12) := box27686_30_gram2268_rightRows.map Grid.ofRows
private theorem box27686_30_gram2268_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2268_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2268_right := by decide +kernel

private def box27686_30_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2268_left.bind (run row27686Orientation.signs 25 0x52b6b573b273b732b78132a0b397b265b573b7a8b39887939873a273ba81b7819740b19887a3b19381939873527391737031))).map Grid.toRows)
private def box27686_30_gram2269_run0 : Option (Grid 12) := box27686_30_gram2269_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2269_run0_eq : (box27686_30_gram2268_left.bind (run row27686Orientation.signs 25 0x52b6b573b273b732b78132a0b397b265b573b7a8b39887939873a273ba81b7819740b19887a3b19381939873527391737031)) = box27686_30_gram2269_run0 := by decide +kernel

private theorem box27686_30_gram2269_run : box27686_30_gram2268_left.bind (run row27686Orientation.signs 25 0x52b6b573b273b732b78132a0b397b265b573b7a8b39887939873a273ba81b7819740b19887a3b19381939873527391737031) = box27686_30_gram2269_run0 :=
  box27686_30_gram2269_run0_eq

def box27686_30_gram2269 : Tree 12 := .close 25 0x52b6b573b273b732b78132a0b397b265b573b7a8b39887939873a273ba81b7819740b19887a3b19381939873527391737031
private theorem box27686_30_gram2269_checked : box27686_30_gram2269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2268_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2269_run (by decide +kernel)

private def box27686_30_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2268_right.bind (run row27686Orientation.signs 32 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a38793819398739573a27391732173a0739073ba815371a341543150314031a62132a0a940974087a375a38493b1938193a27391732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_30_gram2270_run0 : Option (Grid 12) := box27686_30_gram2270_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2270_run0_eq : (box27686_30_gram2268_right.bind (run row27686Orientation.signs 32 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a38793819398739573a27391732173a0739073ba815371a341543150314031a62132a0a940974087a375a38493b1938193a27391732173a07390735371437132717531703132a0)) = box27686_30_gram2270_run0 := by decide +kernel

private def box27686_30_gram2270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2270_run0.bind (run row27686Orientation.signs 32 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a3879381939873))).map Grid.toRows)
private def box27686_30_gram2270_run32 : Option (Grid 12) := box27686_30_gram2270_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2270_run32_eq : (box27686_30_gram2270_run0.bind (run row27686Orientation.signs 32 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a3879381939873)) = box27686_30_gram2270_run32 := by decide +kernel

private def box27686_30_gram2270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2270_run32.bind (run row27686Orientation.signs 19 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a3))).map Grid.toRows)
private def box27686_30_gram2270_run64 : Option (Grid 12) := box27686_30_gram2270_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2270_run64_eq : (box27686_30_gram2270_run32.bind (run row27686Orientation.signs 19 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a3)) = box27686_30_gram2270_run64 := by decide +kernel

private theorem box27686_30_gram2270_run : box27686_30_gram2268_right.bind (run row27686Orientation.signs 83 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a38793819398739573a27391732173a0739073ba815371a341543150314031a62132a0a940974087a375a38493b1938193a27391732173a07390735371437132717531703132a0) = box27686_30_gram2270_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a38793819398739573a27391732173a0739073ba815371a341543150314031a62132a0a940974087a375a38493b1938193a27391732173a07390735371437132717531703132a0 box27686_30_gram2270_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a3879381939873 box27686_30_gram2270_run32_eq (box27686_30_gram2270_run64_eq))

def box27686_30_gram2270 : Tree 12 := .close 83 0xb793b753b3a2b562ba32b26132a09740b7a8b2a8b398b19891a561a5b175b265b184b7a375a381939873b5739573a27382735273917321739073ba81b78153718271a62132a0a940974095409140b7a8b3a8b398b19891a561a5a67587a375a38793819398739573a27391732173a0739073ba815371a341543150314031a62132a0a940974087a375a38493b1938193a27391732173a07390735371437132717531703132a0
private theorem box27686_30_gram2270_checked : box27686_30_gram2270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2268_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2270_run (by decide +kernel)

def box27686_30_gram2268 : Tree 12 := .split 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0b3989873a27332a09740a27332a0b3a875a390a3a273a073a341403132a0a940a273a073a471537143717031 3 7 (27674355206101) box27686_30_gram2269 box27686_30_gram2270
private theorem box27686_30_gram2268_checked : box27686_30_gram2268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2267_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2268_run box27686_30_gram2268_left_eq box27686_30_gram2268_right_eq box27686_30_gram2269_checked box27686_30_gram2270_checked

private def box27686_30_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2267_right.bind (run row27686Orientation.signs 25 0xb3a8b39898735371a341a9409740914043a787a375a390a3a3414031a94043a781a390a3a073a3414031a940a47143717031))).map Grid.toRows)
private def box27686_30_gram2271_run0 : Option (Grid 12) := box27686_30_gram2271_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2271_run0_eq : (box27686_30_gram2267_right.bind (run row27686Orientation.signs 25 0xb3a8b39898735371a341a9409740914043a787a375a390a3a3414031a94043a781a390a3a073a3414031a940a47143717031)) = box27686_30_gram2271_run0 := by decide +kernel

private theorem box27686_30_gram2271_run : box27686_30_gram2267_right.bind (run row27686Orientation.signs 25 0xb3a8b39898735371a341a9409740914043a787a375a390a3a3414031a94043a781a390a3a073a3414031a940a47143717031) = box27686_30_gram2271_run0 :=
  box27686_30_gram2271_run0_eq

private def box27686_30_gram2271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2271_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2271_left : Option (Grid 12) := box27686_30_gram2271_leftRows.map Grid.ofRows
private theorem box27686_30_gram2271_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2271_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2271_left := by decide +kernel

private def box27686_30_gram2271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2271_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2271_right : Option (Grid 12) := box27686_30_gram2271_rightRows.map Grid.ofRows
private theorem box27686_30_gram2271_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2271_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2271_right := by decide +kernel

private def box27686_30_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2271_left.bind (run row27686Orientation.signs 32 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740b7a8b398b19887a375a381a390a3b193987382735273917321736372ba81a341403132a03270a94097409140b39887a375a390a3b1939873a073914343717031))).map Grid.toRows)
private def box27686_30_gram2272_run0 : Option (Grid 12) := box27686_30_gram2272_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2272_run0_eq : (box27686_30_gram2271_left.bind (run row27686Orientation.signs 32 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740b7a8b398b19887a375a381a390a3b193987382735273917321736372ba81a341403132a03270a94097409140b39887a375a390a3b1939873a073914343717031)) = box27686_30_gram2272_run0 := by decide +kernel

private def box27686_30_gram2272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2272_run0.bind (run row27686Orientation.signs 32 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740))).map Grid.toRows)
private def box27686_30_gram2272_run32 : Option (Grid 12) := box27686_30_gram2272_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2272_run32_eq : (box27686_30_gram2272_run0.bind (run row27686Orientation.signs 32 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740)) = box27686_30_gram2272_run32 := by decide +kernel

private def box27686_30_gram2272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2272_run32.bind (run row27686Orientation.signs 32 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0))).map Grid.toRows)
private def box27686_30_gram2272_run64 : Option (Grid 12) := box27686_30_gram2272_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2272_run64_eq : (box27686_30_gram2272_run32.bind (run row27686Orientation.signs 32 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0)) = box27686_30_gram2272_run64 := by decide +kernel

private def box27686_30_gram2272_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2272_run64.bind (run row27686Orientation.signs 2 0x81b686b5))).map Grid.toRows)
private def box27686_30_gram2272_run96 : Option (Grid 12) := box27686_30_gram2272_run96Rows.map Grid.ofRows
private theorem box27686_30_gram2272_run96_eq : (box27686_30_gram2272_run64.bind (run row27686Orientation.signs 2 0x81b686b5)) = box27686_30_gram2272_run96 := by decide +kernel

private theorem box27686_30_gram2272_run : box27686_30_gram2271_left.bind (run row27686Orientation.signs 98 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740b7a8b398b19887a375a381a390a3b193987382735273917321736372ba81a341403132a03270a94097409140b39887a375a390a3b1939873a073914343717031) = box27686_30_gram2272_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740b7a8b398b19887a375a381a390a3b193987382735273917321736372ba81a341403132a03270a94097409140b39887a375a390a3b1939873a073914343717031 box27686_30_gram2272_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740 box27686_30_gram2272_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0 box27686_30_gram2272_run64_eq (box27686_30_gram2272_run96_eq)))

def box27686_30_gram2272 : Tree 12 := .close 98 0x81b686b561a5a675b175b193b5738573b562b352b7327532b261a6218621b7a8b2a8b198b39752b661a5a675b1759873b573a653b792b562b16263526152ba81857192a0a94097409140b7a8b2a8b19852b6b26592a390a3b57352739173b792ba81a9b8b7a8b2a8b398b198b26575a392a39873b573a273ba81b781537192a0a9409740b7a8b398b19887a375a381a390a3b193987382735273917321736372ba81a341403132a03270a94097409140b39887a375a390a3b1939873a073914343717031
private theorem box27686_30_gram2272_checked : box27686_30_gram2272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2271_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2272_run (by decide +kernel)

private def box27686_30_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2271_right.bind (run row27686Orientation.signs 32 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b1938193987391732173a073ba81857154715371a341403132a0a9409740914043a787a375a390a3b1935371a34140313270a940b39843a775a3b0839873a0738073914353717031))).map Grid.toRows)
private def box27686_30_gram2273_run0 : Option (Grid 12) := box27686_30_gram2273_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2273_run0_eq : (box27686_30_gram2271_right.bind (run row27686Orientation.signs 32 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b1938193987391732173a073ba81857154715371a341403132a0a9409740914043a787a375a390a3b1935371a34140313270a940b39843a775a3b0839873a0738073914353717031)) = box27686_30_gram2273_run0 := by decide +kernel

private def box27686_30_gram2273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2273_run0.bind (run row27686Orientation.signs 32 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b193819398739173))).map Grid.toRows)
private def box27686_30_gram2273_run32 : Option (Grid 12) := box27686_30_gram2273_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2273_run32_eq : (box27686_30_gram2273_run0.bind (run row27686Orientation.signs 32 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b193819398739173)) = box27686_30_gram2273_run32 := by decide +kernel

private def box27686_30_gram2273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2273_run32.bind (run row27686Orientation.signs 32 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0))).map Grid.toRows)
private def box27686_30_gram2273_run64 : Option (Grid 12) := box27686_30_gram2273_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2273_run64_eq : (box27686_30_gram2273_run32.bind (run row27686Orientation.signs 32 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0)) = box27686_30_gram2273_run64 := by decide +kernel

private def box27686_30_gram2273_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2273_run64.bind (run row27686Orientation.signs 4 0x528686b585b4b573))).map Grid.toRows)
private def box27686_30_gram2273_run96 : Option (Grid 12) := box27686_30_gram2273_run96Rows.map Grid.ofRows
private theorem box27686_30_gram2273_run96_eq : (box27686_30_gram2273_run64.bind (run row27686Orientation.signs 4 0x528686b585b4b573)) = box27686_30_gram2273_run96 := by decide +kernel

private theorem box27686_30_gram2273_run : box27686_30_gram2271_right.bind (run row27686Orientation.signs 100 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b1938193987391732173a073ba81857154715371a341403132a0a9409740914043a787a375a390a3b1935371a34140313270a940b39843a775a3b0839873a0738073914353717031) = box27686_30_gram2273_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b1938193987391732173a073ba81857154715371a341403132a0a9409740914043a787a375a390a3b1935371a34140313270a940b39843a775a3b0839873a0738073914353717031 box27686_30_gram2273_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b193819398739173 box27686_30_gram2273_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0 box27686_30_gram2273_run64_eq (box27686_30_gram2273_run96_eq)))

def box27686_30_gram2273 : Tree 12 := .close 100 0x528686b585b4b573857352735372b562b352b732753284718621b490b39752b6b26590a3b493b573b073b792b562b06261526052b7a8b2a8b39752b6b265b573b792ba81503192a0a9409740b7a8b2a8b398b198b26592a390a3849381939873b573a273827352739173ba81b781a94097409140b7a8b398b19887a375a390a3b1938193987391732173a073ba81857154715371a341403132a0a9409740914043a787a375a390a3b1935371a34140313270a940b39843a775a3b0839873a0738073914353717031
private theorem box27686_30_gram2273_checked : box27686_30_gram2273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2271_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2273_run (by decide +kernel)

def box27686_30_gram2271 : Tree 12 := .split 25 0xb3a8b39898735371a341a9409740914043a787a375a390a3a3414031a94043a781a390a3a073a3414031a940a47143717031 3 7 (27674355206101) box27686_30_gram2272 box27686_30_gram2273
private theorem box27686_30_gram2271_checked : box27686_30_gram2271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2267_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2271_run box27686_30_gram2271_left_eq box27686_30_gram2271_right_eq box27686_30_gram2272_checked box27686_30_gram2273_checked

def box27686_30_gram2267 : Tree 12 := .split 19 0x984084a761a5a67587a375a380a38493a0735371a341403198a375a182a180a1a471a051a341 1 7 (-106544671236398) box27686_30_gram2268 box27686_30_gram2271
private theorem box27686_30_gram2267_checked : box27686_30_gram2267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2255_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2267_run box27686_30_gram2267_left_eq box27686_30_gram2267_right_eq box27686_30_gram2268_checked box27686_30_gram2271_checked

def box27686_30_gram2255 : Tree 12 := .split 4 0x98a3a34143719240 1 10 (153377337276481) box27686_30_gram2256 box27686_30_gram2267
theorem box27686_30_gram2255_checked : box27686_30_gram2255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2254_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2255_run box27686_30_gram2255_left_eq box27686_30_gram2255_right_eq box27686_30_gram2256_checked box27686_30_gram2267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
