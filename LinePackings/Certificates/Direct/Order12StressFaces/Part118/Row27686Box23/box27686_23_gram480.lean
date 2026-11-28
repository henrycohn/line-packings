module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram480_run : box27686_23_gram479_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram479_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram479_left

private def box27686_23_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram479_left 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram480_left : Option (Grid 12) := box27686_23_gram480_leftRows.map Grid.ofRows
private theorem box27686_23_gram480_left_eq : splitChild? row27686Orientation.signs box27686_23_gram479_left 0 0 3 7 (-16666236474296) false = box27686_23_gram480_left := by decide +kernel

private def box27686_23_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram479_left 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram480_right : Option (Grid 12) := box27686_23_gram480_rightRows.map Grid.ofRows
private theorem box27686_23_gram480_right_eq : splitChild? row27686Orientation.signs box27686_23_gram479_left 0 0 3 7 (-16666236474296) true = box27686_23_gram480_right := by decide +kernel

private def box27686_23_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram480_left.bind (run row27686Orientation.signs 3 0x974140314371))).map Grid.toRows)
private def box27686_23_gram481_run0 : Option (Grid 12) := box27686_23_gram481_run0Rows.map Grid.ofRows
private theorem box27686_23_gram481_run0_eq : (box27686_23_gram480_left.bind (run row27686Orientation.signs 3 0x974140314371)) = box27686_23_gram481_run0 := by decide +kernel

private theorem box27686_23_gram481_run : box27686_23_gram480_left.bind (run row27686Orientation.signs 3 0x974140314371) = box27686_23_gram481_run0 :=
  box27686_23_gram481_run0_eq

private def box27686_23_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram481_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram481_left : Option (Grid 12) := box27686_23_gram481_leftRows.map Grid.ofRows
private theorem box27686_23_gram481_left_eq : splitChild? row27686Orientation.signs box27686_23_gram481_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram481_left := by decide +kernel

private def box27686_23_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram481_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram481_right : Option (Grid 12) := box27686_23_gram481_rightRows.map Grid.ofRows
private theorem box27686_23_gram481_right_eq : splitChild? row27686Orientation.signs box27686_23_gram481_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram481_right := by decide +kernel

private def box27686_23_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram481_left.bind (run row27686Orientation.signs 28 0xb783b3988793987397415041503198409740879384939173807390439871847154715371843140313270974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram482_run0 : Option (Grid 12) := box27686_23_gram482_run0Rows.map Grid.ofRows
private theorem box27686_23_gram482_run0_eq : (box27686_23_gram481_left.bind (run row27686Orientation.signs 28 0xb783b3988793987397415041503198409740879384939173807390439871847154715371843140313270974087a375a1a471a37143717031)) = box27686_23_gram482_run0 := by decide +kernel

private theorem box27686_23_gram482_run : box27686_23_gram481_left.bind (run row27686Orientation.signs 28 0xb783b3988793987397415041503198409740879384939173807390439871847154715371843140313270974087a375a1a471a37143717031) = box27686_23_gram482_run0 :=
  box27686_23_gram482_run0_eq

private def box27686_23_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram482_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram482_left : Option (Grid 12) := box27686_23_gram482_leftRows.map Grid.ofRows
private theorem box27686_23_gram482_left_eq : splitChild? row27686Orientation.signs box27686_23_gram482_run0 0 0 1 10 (128517674419536) false = box27686_23_gram482_left := by decide +kernel

private def box27686_23_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram482_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram482_right : Option (Grid 12) := box27686_23_gram482_rightRows.map Grid.ofRows
private theorem box27686_23_gram482_right_eq : splitChild? row27686Orientation.signs box27686_23_gram482_run0 0 0 1 10 (128517674419536) true = box27686_23_gram482_right := by decide +kernel

private def box27686_23_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram482_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_23_gram483_run0 : Option (Grid 12) := box27686_23_gram483_run0Rows.map Grid.ofRows
private theorem box27686_23_gram483_run0_eq : (box27686_23_gram482_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_23_gram483_run0 := by decide +kernel

private theorem box27686_23_gram483_run : box27686_23_gram482_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_23_gram483_run0 :=
  box27686_23_gram483_run0_eq

def box27686_23_gram483 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_23_gram483_checked : box27686_23_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram483_run (by decide +kernel)

private def box27686_23_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram482_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b573ba32b732a940b3a9b26590a3b783b573a940b3a9b398b79497a3a9839873a27352735371a341a041a94087a375a1a471a371a051a341a041))).map Grid.toRows)
private def box27686_23_gram484_run0 : Option (Grid 12) := box27686_23_gram484_run0Rows.map Grid.ofRows
private theorem box27686_23_gram484_run0_eq : (box27686_23_gram482_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b573ba32b732a940b3a9b26590a3b783b573a940b3a9b398b79497a3a9839873a27352735371a341a041a94087a375a1a471a371a051a341a041)) = box27686_23_gram484_run0 := by decide +kernel

private def box27686_23_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram484_run0.bind (run row27686Orientation.signs 3 0xb793b753b3a9))).map Grid.toRows)
private def box27686_23_gram484_run32 : Option (Grid 12) := box27686_23_gram484_run32Rows.map Grid.ofRows
private theorem box27686_23_gram484_run32_eq : (box27686_23_gram484_run0.bind (run row27686Orientation.signs 3 0xb793b753b3a9)) = box27686_23_gram484_run32 := by decide +kernel

private theorem box27686_23_gram484_run : box27686_23_gram482_right.bind (run row27686Orientation.signs 35 0xb793b753b3a9a9b8b7a8b375b573ba32b732a940b3a9b26590a3b783b573a940b3a9b398b79497a3a9839873a27352735371a341a041a94087a375a1a471a371a051a341a041) = box27686_23_gram484_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb793b753b3a9a9b8b7a8b375b573ba32b732a940b3a9b26590a3b783b573a940b3a9b398b79497a3a9839873a27352735371a341a041a94087a375a1a471a371a051a341a041 box27686_23_gram484_run0_eq (box27686_23_gram484_run32_eq)

def box27686_23_gram484 : Tree 12 := .close 35 0xb793b753b3a9a9b8b7a8b375b573ba32b732a940b3a9b26590a3b783b573a940b3a9b398b79497a3a9839873a27352735371a341a041a94087a375a1a471a371a051a341a041
private theorem box27686_23_gram484_checked : box27686_23_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram482_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram484_run (by decide +kernel)

def box27686_23_gram482 : Tree 12 := .split 28 0xb783b3988793987397415041503198409740879384939173807390439871847154715371843140313270974087a375a1a471a37143717031 1 10 (128517674419536) box27686_23_gram483 box27686_23_gram484
private theorem box27686_23_gram482_checked : box27686_23_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram481_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram482_run box27686_23_gram482_left_eq box27686_23_gram482_right_eq box27686_23_gram483_checked box27686_23_gram484_checked

private def box27686_23_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram481_right.bind (run row27686Orientation.signs 14 0x9740927390438091987140313270974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram485_run0 : Option (Grid 12) := box27686_23_gram485_run0Rows.map Grid.ofRows
private theorem box27686_23_gram485_run0_eq : (box27686_23_gram481_right.bind (run row27686Orientation.signs 14 0x9740927390438091987140313270974087a39143a471a37143717031)) = box27686_23_gram485_run0 := by decide +kernel

private theorem box27686_23_gram485_run : box27686_23_gram481_right.bind (run row27686Orientation.signs 14 0x9740927390438091987140313270974087a39143a471a37143717031) = box27686_23_gram485_run0 :=
  box27686_23_gram485_run0_eq

private def box27686_23_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram485_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram485_left : Option (Grid 12) := box27686_23_gram485_leftRows.map Grid.ofRows
private theorem box27686_23_gram485_left_eq : splitChild? row27686Orientation.signs box27686_23_gram485_run0 0 0 1 10 (128517674419536) false = box27686_23_gram485_left := by decide +kernel

private def box27686_23_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram485_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram485_right : Option (Grid 12) := box27686_23_gram485_rightRows.map Grid.ofRows
private theorem box27686_23_gram485_right_eq : splitChild? row27686Orientation.signs box27686_23_gram485_run0 0 0 1 10 (128517674419536) true = box27686_23_gram485_right := by decide +kernel

private def box27686_23_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram485_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78175818751874185b995b8b1a5b2659873b5739573857384a1ba81b781857187419740b398b198b794b19397839873817384a17051874150415031b39887a3849398735273817354715371a34187a3879375a1a471a371))).map Grid.toRows)
private def box27686_23_gram486_run0 : Option (Grid 12) := box27686_23_gram486_run0Rows.map Grid.ofRows
private theorem box27686_23_gram486_run0_eq : (box27686_23_gram485_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78175818751874185b995b8b1a5b2659873b5739573857384a1ba81b781857187419740b398b198b794b19397839873817384a17051874150415031b39887a3849398735273817354715371a34187a3879375a1a471a371)) = box27686_23_gram486_run0 := by decide +kernel

private def box27686_23_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram486_run0.bind (run row27686Orientation.signs 18 0xb265b573b2735273b753b732b78175818751874185b995b8b1a5b2659873b57395738573))).map Grid.toRows)
private def box27686_23_gram486_run32 : Option (Grid 12) := box27686_23_gram486_run32Rows.map Grid.ofRows
private theorem box27686_23_gram486_run32_eq : (box27686_23_gram486_run0.bind (run row27686Orientation.signs 18 0xb265b573b2735273b753b732b78175818751874185b995b8b1a5b2659873b57395738573)) = box27686_23_gram486_run32 := by decide +kernel

private theorem box27686_23_gram486_run : box27686_23_gram485_left.bind (run row27686Orientation.signs 50 0xb265b573b2735273b753b732b78175818751874185b995b8b1a5b2659873b5739573857384a1ba81b781857187419740b398b198b794b19397839873817384a17051874150415031b39887a3849398735273817354715371a34187a3879375a1a471a371) = box27686_23_gram486_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb265b573b2735273b753b732b78175818751874185b995b8b1a5b2659873b5739573857384a1ba81b781857187419740b398b198b794b19397839873817384a17051874150415031b39887a3849398735273817354715371a34187a3879375a1a471a371 box27686_23_gram486_run0_eq (box27686_23_gram486_run32_eq)

def box27686_23_gram486 : Tree 12 := .close 50 0xb265b573b2735273b753b732b78175818751874185b995b8b1a5b2659873b5739573857384a1ba81b781857187419740b398b198b794b19397839873817384a17051874150415031b39887a3849398735273817354715371a34187a3879375a1a471a371
private theorem box27686_23_gram486_checked : box27686_23_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram485_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram486_run (by decide +kernel)

private def box27686_23_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram485_right.bind (run row27686Orientation.signs 22 0x6320605297315031914087a390a38793a98352735371a341a041a940984080a3849375a1a471a371a051a041))).map Grid.toRows)
private def box27686_23_gram487_run0 : Option (Grid 12) := box27686_23_gram487_run0Rows.map Grid.ofRows
private theorem box27686_23_gram487_run0_eq : (box27686_23_gram485_right.bind (run row27686Orientation.signs 22 0x6320605297315031914087a390a38793a98352735371a341a041a940984080a3849375a1a471a371a051a041)) = box27686_23_gram487_run0 := by decide +kernel

private theorem box27686_23_gram487_run : box27686_23_gram485_right.bind (run row27686Orientation.signs 22 0x6320605297315031914087a390a38793a98352735371a341a041a940984080a3849375a1a471a371a051a041) = box27686_23_gram487_run0 :=
  box27686_23_gram487_run0_eq

private def box27686_23_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram487_run0 0 0 3 7 (-22584324645244) false).map Grid.toRows)
private def box27686_23_gram487_left : Option (Grid 12) := box27686_23_gram487_leftRows.map Grid.ofRows
private theorem box27686_23_gram487_left_eq : splitChild? row27686Orientation.signs box27686_23_gram487_run0 0 0 3 7 (-22584324645244) false = box27686_23_gram487_left := by decide +kernel

private def box27686_23_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram487_run0 0 0 3 7 (-22584324645244) true).map Grid.toRows)
private def box27686_23_gram487_right : Option (Grid 12) := box27686_23_gram487_rightRows.map Grid.ofRows
private theorem box27686_23_gram487_right_eq : splitChild? row27686Orientation.signs box27686_23_gram487_run0 0 0 3 7 (-22584324645244) true = box27686_23_gram487_right := by decide +kernel

private def box27686_23_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram487_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b7a8b2a8b265b5738273b352ba32b781b198b2658793b193b573b398b794b7839873a27352739731327097409140b39887a390a38793a98398739143a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram488_run0 : Option (Grid 12) := box27686_23_gram488_run0Rows.map Grid.ofRows
private theorem box27686_23_gram488_run0_eq : (box27686_23_gram487_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b7a8b2a8b265b5738273b352ba32b781b198b2658793b193b573b398b794b7839873a27352739731327097409140b39887a390a38793a98398739143a3715371437197317031)) = box27686_23_gram488_run0 := by decide +kernel

private def box27686_23_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram488_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b732b7a8b2a8b265))).map Grid.toRows)
private def box27686_23_gram488_run32 : Option (Grid 12) := box27686_23_gram488_run32Rows.map Grid.ofRows
private theorem box27686_23_gram488_run32_eq : (box27686_23_gram488_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b732b7a8b2a8b265)) = box27686_23_gram488_run32 := by decide +kernel

private theorem box27686_23_gram488_run : box27686_23_gram487_left.bind (run row27686Orientation.signs 39 0x52b6b265b573b732b7a8b2a8b265b5738273b352ba32b781b198b2658793b193b573b398b794b7839873a27352739731327097409140b39887a390a38793a98398739143a3715371437197317031) = box27686_23_gram488_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b573b732b7a8b2a8b265b5738273b352ba32b781b198b2658793b193b573b398b794b7839873a27352739731327097409140b39887a390a38793a98398739143a3715371437197317031 box27686_23_gram488_run0_eq (box27686_23_gram488_run32_eq)

def box27686_23_gram488 : Tree 12 := .close 39 0x52b6b265b573b732b7a8b2a8b265b5738273b352ba32b781b198b2658793b193b573b398b794b7839873a27352739731327097409140b39887a390a38793a98398739143a3715371437197317031
private theorem box27686_23_gram488_checked : box27686_23_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram488_run (by decide +kernel)

private def box27686_23_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram487_right.bind (run row27686Orientation.signs 32 0x76535362763263b9b3759673b573b732763263b9b7a8b375b265b573b792b352ba329670b265b5737692635260529610b39861a592a3b7839873a2735273a6536352605292a03270a9409740b398b79497a387a390a38793a9839873a2735273a37170313270))).map Grid.toRows)
private def box27686_23_gram489_run0 : Option (Grid 12) := box27686_23_gram489_run0Rows.map Grid.ofRows
private theorem box27686_23_gram489_run0_eq : (box27686_23_gram487_right.bind (run row27686Orientation.signs 32 0x76535362763263b9b3759673b573b732763263b9b7a8b375b265b573b792b352ba329670b265b5737692635260529610b39861a592a3b7839873a2735273a6536352605292a03270a9409740b398b79497a387a390a38793a9839873a2735273a37170313270)) = box27686_23_gram489_run0 := by decide +kernel

private def box27686_23_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram489_run0.bind (run row27686Orientation.signs 19 0x76535362763263b9b3759673b573b732763263b9b7a8b375b265b573b792b352ba329670b265))).map Grid.toRows)
private def box27686_23_gram489_run32 : Option (Grid 12) := box27686_23_gram489_run32Rows.map Grid.ofRows
private theorem box27686_23_gram489_run32_eq : (box27686_23_gram489_run0.bind (run row27686Orientation.signs 19 0x76535362763263b9b3759673b573b732763263b9b7a8b375b265b573b792b352ba329670b265)) = box27686_23_gram489_run32 := by decide +kernel

private theorem box27686_23_gram489_run : box27686_23_gram487_right.bind (run row27686Orientation.signs 51 0x76535362763263b9b3759673b573b732763263b9b7a8b375b265b573b792b352ba329670b265b5737692635260529610b39861a592a3b7839873a2735273a6536352605292a03270a9409740b398b79497a387a390a38793a9839873a2735273a37170313270) = box27686_23_gram489_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x76535362763263b9b3759673b573b732763263b9b7a8b375b265b573b792b352ba329670b265b5737692635260529610b39861a592a3b7839873a2735273a6536352605292a03270a9409740b398b79497a387a390a38793a9839873a2735273a37170313270 box27686_23_gram489_run0_eq (box27686_23_gram489_run32_eq)

def box27686_23_gram489 : Tree 12 := .close 51 0x76535362763263b9b3759673b573b732763263b9b7a8b375b265b573b792b352ba329670b265b5737692635260529610b39861a592a3b7839873a2735273a6536352605292a03270a9409740b398b79497a387a390a38793a9839873a2735273a37170313270
private theorem box27686_23_gram489_checked : box27686_23_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram487_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram489_run (by decide +kernel)

def box27686_23_gram487 : Tree 12 := .split 22 0x6320605297315031914087a390a38793a98352735371a341a041a940984080a3849375a1a471a371a051a041 3 7 (-22584324645244) box27686_23_gram488 box27686_23_gram489
private theorem box27686_23_gram487_checked : box27686_23_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram485_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram487_run box27686_23_gram487_left_eq box27686_23_gram487_right_eq box27686_23_gram488_checked box27686_23_gram489_checked

def box27686_23_gram485 : Tree 12 := .split 14 0x9740927390438091987140313270974087a39143a471a37143717031 1 10 (128517674419536) box27686_23_gram486 box27686_23_gram487
private theorem box27686_23_gram485_checked : box27686_23_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram481_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram485_run box27686_23_gram485_left_eq box27686_23_gram485_right_eq box27686_23_gram486_checked box27686_23_gram487_checked

def box27686_23_gram481 : Tree 12 := .split 3 0x974140314371 1 7 (-105745263104633) box27686_23_gram482 box27686_23_gram485
private theorem box27686_23_gram481_checked : box27686_23_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram480_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram481_run box27686_23_gram481_left_eq box27686_23_gram481_right_eq box27686_23_gram482_checked box27686_23_gram485_checked

private theorem box27686_23_gram490_run : box27686_23_gram480_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram480_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram480_right

private def box27686_23_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram480_right 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram490_left : Option (Grid 12) := box27686_23_gram490_leftRows.map Grid.ofRows
private theorem box27686_23_gram490_left_eq : splitChild? row27686Orientation.signs box27686_23_gram480_right 0 0 1 7 (-105745263104633) false = box27686_23_gram490_left := by decide +kernel

private def box27686_23_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram480_right 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram490_right : Option (Grid 12) := box27686_23_gram490_rightRows.map Grid.ofRows
private theorem box27686_23_gram490_right_eq : splitChild? row27686Orientation.signs box27686_23_gram480_right 0 0 1 7 (-105745263104633) true = box27686_23_gram490_right := by decide +kernel

private def box27686_23_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram490_left.bind (run row27686Orientation.signs 21 0x87938493a940984084938471984084a787938493807398714031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_23_gram491_run0 : Option (Grid 12) := box27686_23_gram491_run0Rows.map Grid.ofRows
private theorem box27686_23_gram491_run0_eq : (box27686_23_gram490_left.bind (run row27686Orientation.signs 21 0x87938493a940984084938471984084a787938493807398714031974087a3a073a471a371437197417031)) = box27686_23_gram491_run0 := by decide +kernel

private theorem box27686_23_gram491_run : box27686_23_gram490_left.bind (run row27686Orientation.signs 21 0x87938493a940984084938471984084a787938493807398714031974087a3a073a471a371437197417031) = box27686_23_gram491_run0 :=
  box27686_23_gram491_run0_eq

private def box27686_23_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram491_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram491_left : Option (Grid 12) := box27686_23_gram491_leftRows.map Grid.ofRows
private theorem box27686_23_gram491_left_eq : splitChild? row27686Orientation.signs box27686_23_gram491_run0 0 0 1 10 (128517674419536) false = box27686_23_gram491_left := by decide +kernel

private def box27686_23_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram491_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram491_right : Option (Grid 12) := box27686_23_gram491_rightRows.map Grid.ofRows
private theorem box27686_23_gram491_right_eq : splitChild? row27686Orientation.signs box27686_23_gram491_run0 0 0 1 10 (128517674419536) true = box27686_23_gram491_right := by decide +kernel

private def box27686_23_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram491_left.bind (run row27686Orientation.signs 12 0xa470a41040a880a7a09490a380a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_23_gram492_run0 : Option (Grid 12) := box27686_23_gram492_run0Rows.map Grid.ofRows
private theorem box27686_23_gram492_run0_eq : (box27686_23_gram491_left.bind (run row27686Orientation.signs 12 0xa470a41040a880a7a09490a380a3a983a471a371a341a041)) = box27686_23_gram492_run0 := by decide +kernel

private theorem box27686_23_gram492_run : box27686_23_gram491_left.bind (run row27686Orientation.signs 12 0xa470a41040a880a7a09490a380a3a983a471a371a341a041) = box27686_23_gram492_run0 :=
  box27686_23_gram492_run0_eq

def box27686_23_gram492 : Tree 12 := .close 12 0xa470a41040a880a7a09490a380a3a983a471a371a341a041
private theorem box27686_23_gram492_checked : box27686_23_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram492_run (by decide +kernel)

private def box27686_23_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram491_right.bind (run row27686Orientation.signs 12 0xa940b39890a387939873a041974087a3a98375a1a471a371))).map Grid.toRows)
private def box27686_23_gram493_run0 : Option (Grid 12) := box27686_23_gram493_run0Rows.map Grid.ofRows
private theorem box27686_23_gram493_run0_eq : (box27686_23_gram491_right.bind (run row27686Orientation.signs 12 0xa940b39890a387939873a041974087a3a98375a1a471a371)) = box27686_23_gram493_run0 := by decide +kernel

private theorem box27686_23_gram493_run : box27686_23_gram491_right.bind (run row27686Orientation.signs 12 0xa940b39890a387939873a041974087a3a98375a1a471a371) = box27686_23_gram493_run0 :=
  box27686_23_gram493_run0_eq

private def box27686_23_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram493_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram493_left : Option (Grid 12) := box27686_23_gram493_leftRows.map Grid.ofRows
private theorem box27686_23_gram493_left_eq : splitChild? row27686Orientation.signs box27686_23_gram493_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram493_left := by decide +kernel

private def box27686_23_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram493_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram493_right : Option (Grid 12) := box27686_23_gram493_rightRows.map Grid.ofRows
private theorem box27686_23_gram493_right_eq : splitChild? row27686Orientation.signs box27686_23_gram493_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram493_right := by decide +kernel

private def box27686_23_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram493_left.bind (run row27686Orientation.signs 22 0x875185b995b887939873b5739573857385719740b3a9b398b79497a387a38793a983b7839873a37153717031))).map Grid.toRows)
private def box27686_23_gram494_run0 : Option (Grid 12) := box27686_23_gram494_run0Rows.map Grid.ofRows
private theorem box27686_23_gram494_run0_eq : (box27686_23_gram493_left.bind (run row27686Orientation.signs 22 0x875185b995b887939873b5739573857385719740b3a9b398b79497a387a38793a983b7839873a37153717031)) = box27686_23_gram494_run0 := by decide +kernel

private theorem box27686_23_gram494_run : box27686_23_gram493_left.bind (run row27686Orientation.signs 22 0x875185b995b887939873b5739573857385719740b3a9b398b79497a387a38793a983b7839873a37153717031) = box27686_23_gram494_run0 :=
  box27686_23_gram494_run0_eq

def box27686_23_gram494 : Tree 12 := .close 22 0x875185b995b887939873b5739573857385719740b3a9b398b79497a387a38793a983b7839873a37153717031
private theorem box27686_23_gram494_checked : box27686_23_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram493_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram494_run (by decide +kernel)

private def box27686_23_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram493_right.bind (run row27686Orientation.signs 32 0x97549783758154819571875185b995b89174879397839873b5738573817354a1957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031))).map Grid.toRows)
private def box27686_23_gram495_run0 : Option (Grid 12) := box27686_23_gram495_run0Rows.map Grid.ofRows
private theorem box27686_23_gram495_run0_eq : (box27686_23_gram493_right.bind (run row27686Orientation.signs 32 0x97549783758154819571875185b995b89174879397839873b5738573817354a1957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031)) = box27686_23_gram495_run0 := by decide +kernel

private theorem box27686_23_gram495_run : box27686_23_gram493_right.bind (run row27686Orientation.signs 32 0x97549783758154819571875185b995b89174879397839873b5738573817354a1957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031) = box27686_23_gram495_run0 :=
  box27686_23_gram495_run0_eq

def box27686_23_gram495 : Tree 12 := .close 32 0x97549783758154819571875185b995b89174879397839873b5738573817354a1957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031
private theorem box27686_23_gram495_checked : box27686_23_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram493_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram495_run (by decide +kernel)

def box27686_23_gram493 : Tree 12 := .split 12 0xa940b39890a387939873a041974087a3a98375a1a471a371 3 7 (-10748148303349) box27686_23_gram494 box27686_23_gram495
private theorem box27686_23_gram493_checked : box27686_23_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram491_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram493_run box27686_23_gram493_left_eq box27686_23_gram493_right_eq box27686_23_gram494_checked box27686_23_gram495_checked

def box27686_23_gram491 : Tree 12 := .split 21 0x87938493a940984084938471984084a787938493807398714031974087a3a073a471a371437197417031 1 10 (128517674419536) box27686_23_gram492 box27686_23_gram493
private theorem box27686_23_gram491_checked : box27686_23_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram490_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram491_run box27686_23_gram491_left_eq box27686_23_gram491_right_eq box27686_23_gram492_checked box27686_23_gram493_checked

private def box27686_23_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram490_right.bind (run row27686Orientation.signs 17 0x8471849392738073987140313270a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_23_gram496_run0 : Option (Grid 12) := box27686_23_gram496_run0Rows.map Grid.ofRows
private theorem box27686_23_gram496_run0_eq : (box27686_23_gram490_right.bind (run row27686Orientation.signs 17 0x8471849392738073987140313270a940974087a3a0739143a471a371437197417031)) = box27686_23_gram496_run0 := by decide +kernel

private theorem box27686_23_gram496_run : box27686_23_gram490_right.bind (run row27686Orientation.signs 17 0x8471849392738073987140313270a940974087a3a0739143a471a371437197417031) = box27686_23_gram496_run0 :=
  box27686_23_gram496_run0_eq

private def box27686_23_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram496_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram496_left : Option (Grid 12) := box27686_23_gram496_leftRows.map Grid.ofRows
private theorem box27686_23_gram496_left_eq : splitChild? row27686Orientation.signs box27686_23_gram496_run0 0 0 1 10 (128517674419536) false = box27686_23_gram496_left := by decide +kernel

private def box27686_23_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram496_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram496_right : Option (Grid 12) := box27686_23_gram496_rightRows.map Grid.ofRows
private theorem box27686_23_gram496_right_eq : splitChild? row27686Orientation.signs box27686_23_gram496_run0 0 0 1 10 (128517674419536) true = box27686_23_gram496_right := by decide +kernel

private def box27686_23_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram496_left.bind (run row27686Orientation.signs 32 0x53b2b382b56282b1b281b198b1a5b265917497839873b573827352738173217387a1ba81b781874132709740b398b198917498a3b19397838173705187415031a940b398b79487a390a38493a983978398738173507384715371a341a04187a3879375a1a471a3719840))).map Grid.toRows)
private def box27686_23_gram497_run0 : Option (Grid 12) := box27686_23_gram497_run0Rows.map Grid.ofRows
private theorem box27686_23_gram497_run0_eq : (box27686_23_gram496_left.bind (run row27686Orientation.signs 32 0x53b2b382b56282b1b281b198b1a5b265917497839873b573827352738173217387a1ba81b781874132709740b398b198917498a3b19397838173705187415031a940b398b79487a390a38493a983978398738173507384715371a341a04187a3879375a1a471a3719840)) = box27686_23_gram497_run0 := by decide +kernel

private def box27686_23_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram497_run0.bind (run row27686Orientation.signs 21 0x53b2b382b56282b1b281b198b1a5b265917497839873b573827352738173217387a1ba81b78187413270))).map Grid.toRows)
private def box27686_23_gram497_run32 : Option (Grid 12) := box27686_23_gram497_run32Rows.map Grid.ofRows
private theorem box27686_23_gram497_run32_eq : (box27686_23_gram497_run0.bind (run row27686Orientation.signs 21 0x53b2b382b56282b1b281b198b1a5b265917497839873b573827352738173217387a1ba81b78187413270)) = box27686_23_gram497_run32 := by decide +kernel

private theorem box27686_23_gram497_run : box27686_23_gram496_left.bind (run row27686Orientation.signs 53 0x53b2b382b56282b1b281b198b1a5b265917497839873b573827352738173217387a1ba81b781874132709740b398b198917498a3b19397838173705187415031a940b398b79487a390a38493a983978398738173507384715371a341a04187a3879375a1a471a3719840) = box27686_23_gram497_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x53b2b382b56282b1b281b198b1a5b265917497839873b573827352738173217387a1ba81b781874132709740b398b198917498a3b19397838173705187415031a940b398b79487a390a38493a983978398738173507384715371a341a04187a3879375a1a471a3719840 box27686_23_gram497_run0_eq (box27686_23_gram497_run32_eq)

def box27686_23_gram497 : Tree 12 := .close 53 0x53b2b382b56282b1b281b198b1a5b265917497839873b573827352738173217387a1ba81b781874132709740b398b198917498a3b19397838173705187415031a940b398b79487a390a38493a983978398738173507384715371a341a04187a3879375a1a471a3719840
private theorem box27686_23_gram497_checked : box27686_23_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram496_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram497_run (by decide +kernel)

private def box27686_23_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram496_right.bind (run row27686Orientation.signs 18 0x6052503197a387a352735371a3419840974090a387938493a98375a1a471a371a0419840))).map Grid.toRows)
private def box27686_23_gram498_run0 : Option (Grid 12) := box27686_23_gram498_run0Rows.map Grid.ofRows
private theorem box27686_23_gram498_run0_eq : (box27686_23_gram496_right.bind (run row27686Orientation.signs 18 0x6052503197a387a352735371a3419840974090a387938493a98375a1a471a371a0419840)) = box27686_23_gram498_run0 := by decide +kernel

private theorem box27686_23_gram498_run : box27686_23_gram496_right.bind (run row27686Orientation.signs 18 0x6052503197a387a352735371a3419840974090a387938493a98375a1a471a371a0419840) = box27686_23_gram498_run0 :=
  box27686_23_gram498_run0_eq

private def box27686_23_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram498_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram498_left : Option (Grid 12) := box27686_23_gram498_leftRows.map Grid.ofRows
private theorem box27686_23_gram498_left_eq : splitChild? row27686Orientation.signs box27686_23_gram498_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram498_left := by decide +kernel

private def box27686_23_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram498_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram498_right : Option (Grid 12) := box27686_23_gram498_rightRows.map Grid.ofRows
private theorem box27686_23_gram498_right_eq : splitChild? row27686Orientation.signs box27686_23_gram498_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram498_right := by decide +kernel

private def box27686_23_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram498_left.bind (run row27686Orientation.signs 32 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a9409740b39892a390a38793b7839873a2735273765363526052a04150314031327097406320b398b79497a387a38793a98398735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram499_run0 : Option (Grid 12) := box27686_23_gram499_run0Rows.map Grid.ofRows
private theorem box27686_23_gram499_run0_eq : (box27686_23_gram498_left.bind (run row27686Orientation.signs 32 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a9409740b39892a390a38793b7839873a2735273765363526052a04150314031327097406320b398b79497a387a38793a98398735273a073a3715371437170313270)) = box27686_23_gram499_run0 := by decide +kernel

private def box27686_23_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram499_run0.bind (run row27686Orientation.signs 32 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a940))).map Grid.toRows)
private def box27686_23_gram499_run32 : Option (Grid 12) := box27686_23_gram499_run32Rows.map Grid.ofRows
private theorem box27686_23_gram499_run32_eq : (box27686_23_gram499_run0.bind (run row27686Orientation.signs 32 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a940)) = box27686_23_gram499_run32 := by decide +kernel

private def box27686_23_gram499_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram499_run32.bind (run row27686Orientation.signs 2 0x76537632))).map Grid.toRows)
private def box27686_23_gram499_run64 : Option (Grid 12) := box27686_23_gram499_run64Rows.map Grid.ofRows
private theorem box27686_23_gram499_run64_eq : (box27686_23_gram499_run32.bind (run row27686Orientation.signs 2 0x76537632)) = box27686_23_gram499_run64 := by decide +kernel

private theorem box27686_23_gram499_run : box27686_23_gram498_left.bind (run row27686Orientation.signs 66 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a9409740b39892a390a38793b7839873a2735273765363526052a04150314031327097406320b398b79497a387a38793a98398735273a073a3715371437170313270) = box27686_23_gram499_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a9409740b39892a390a38793b7839873a2735273765363526052a04150314031327097406320b398b79497a387a38793a98398735273a073a3715371437170313270 box27686_23_gram499_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a940 box27686_23_gram499_run32_eq (box27686_23_gram499_run64_eq))

def box27686_23_gram499 : Tree 12 := .close 66 0x7653763263b9b3a8b375ba939673b732763263b9b375b265b793b573b7a8b375b792ba329670b265b573b79260727632b398b2659873b57376926352605292a09670a9409740b39892a390a38793b7839873a2735273765363526052a04150314031327097406320b398b79497a387a38793a98398735273a073a3715371437170313270
private theorem box27686_23_gram499_checked : box27686_23_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram499_run (by decide +kernel)

private def box27686_23_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram498_right.bind (run row27686Orientation.signs 32 0x529696a5a6939562967063b996b8862161a582738173a65376926352605292a0b39892a390a3879398739573a27352732173a0513270a9409740632097a387a3a9835073a37153717031))).map Grid.toRows)
private def box27686_23_gram500_run0 : Option (Grid 12) := box27686_23_gram500_run0Rows.map Grid.ofRows
private theorem box27686_23_gram500_run0_eq : (box27686_23_gram498_right.bind (run row27686Orientation.signs 32 0x529696a5a6939562967063b996b8862161a582738173a65376926352605292a0b39892a390a3879398739573a27352732173a0513270a9409740632097a387a3a9835073a37153717031)) = box27686_23_gram500_run0 := by decide +kernel

private def box27686_23_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram500_run0.bind (run row27686Orientation.signs 5 0x529696a5a69395629670))).map Grid.toRows)
private def box27686_23_gram500_run32 : Option (Grid 12) := box27686_23_gram500_run32Rows.map Grid.ofRows
private theorem box27686_23_gram500_run32_eq : (box27686_23_gram500_run0.bind (run row27686Orientation.signs 5 0x529696a5a69395629670)) = box27686_23_gram500_run32 := by decide +kernel

private theorem box27686_23_gram500_run : box27686_23_gram498_right.bind (run row27686Orientation.signs 37 0x529696a5a6939562967063b996b8862161a582738173a65376926352605292a0b39892a390a3879398739573a27352732173a0513270a9409740632097a387a3a9835073a37153717031) = box27686_23_gram500_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x529696a5a6939562967063b996b8862161a582738173a65376926352605292a0b39892a390a3879398739573a27352732173a0513270a9409740632097a387a3a9835073a37153717031 box27686_23_gram500_run0_eq (box27686_23_gram500_run32_eq)

def box27686_23_gram500 : Tree 12 := .close 37 0x529696a5a6939562967063b996b8862161a582738173a65376926352605292a0b39892a390a3879398739573a27352732173a0513270a9409740632097a387a3a9835073a37153717031
private theorem box27686_23_gram500_checked : box27686_23_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram498_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram500_run (by decide +kernel)

def box27686_23_gram498 : Tree 12 := .split 18 0x6052503197a387a352735371a3419840974090a387938493a98375a1a471a371a0419840 3 7 (-10748148303349) box27686_23_gram499 box27686_23_gram500
private theorem box27686_23_gram498_checked : box27686_23_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram496_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram498_run box27686_23_gram498_left_eq box27686_23_gram498_right_eq box27686_23_gram499_checked box27686_23_gram500_checked

def box27686_23_gram496 : Tree 12 := .split 17 0x8471849392738073987140313270a940974087a3a0739143a471a371437197417031 1 10 (128517674419536) box27686_23_gram497 box27686_23_gram498
private theorem box27686_23_gram496_checked : box27686_23_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram496_run box27686_23_gram496_left_eq box27686_23_gram496_right_eq box27686_23_gram497_checked box27686_23_gram498_checked

def box27686_23_gram490 : Tree 12 := .split 0 0x0 1 7 (-105745263104633) box27686_23_gram491 box27686_23_gram496
private theorem box27686_23_gram490_checked : box27686_23_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram480_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram490_run box27686_23_gram490_left_eq box27686_23_gram490_right_eq box27686_23_gram491_checked box27686_23_gram496_checked

def box27686_23_gram480 : Tree 12 := .split 0 0x0 3 7 (-16666236474296) box27686_23_gram481 box27686_23_gram490
theorem box27686_23_gram480_checked : box27686_23_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram479_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram480_run box27686_23_gram480_left_eq box27686_23_gram480_right_eq box27686_23_gram481_checked box27686_23_gram490_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
