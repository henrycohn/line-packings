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
private def box27686_19_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram450_right.bind (run row27686Orientation.signs 4 0x87a3a34191434371))).map Grid.toRows)
private def box27686_19_gram466_run0 : Option (Grid 12) := box27686_19_gram466_run0Rows.map Grid.ofRows
private theorem box27686_19_gram466_run0_eq : (box27686_19_gram450_right.bind (run row27686Orientation.signs 4 0x87a3a34191434371)) = box27686_19_gram466_run0 := by decide +kernel

private theorem box27686_19_gram466_run : box27686_19_gram450_right.bind (run row27686Orientation.signs 4 0x87a3a34191434371) = box27686_19_gram466_run0 :=
  box27686_19_gram466_run0_eq

private def box27686_19_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram466_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram466_left : Option (Grid 12) := box27686_19_gram466_leftRows.map Grid.ofRows
private theorem box27686_19_gram466_left_eq : splitChild? row27686Orientation.signs box27686_19_gram466_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram466_left := by decide +kernel

private def box27686_19_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram466_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram466_right : Option (Grid 12) := box27686_19_gram466_rightRows.map Grid.ofRows
private theorem box27686_19_gram466_right_eq : splitChild? row27686Orientation.signs box27686_19_gram466_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram466_right := by decide +kernel

private def box27686_19_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram466_left.bind (run row27686Orientation.signs 24 0xb7839740b39887939873907398409740847184a78793849340313270974098102173807350739143a471437197417031))).map Grid.toRows)
private def box27686_19_gram467_run0 : Option (Grid 12) := box27686_19_gram467_run0Rows.map Grid.ofRows
private theorem box27686_19_gram467_run0_eq : (box27686_19_gram466_left.bind (run row27686Orientation.signs 24 0xb7839740b39887939873907398409740847184a78793849340313270974098102173807350739143a471437197417031)) = box27686_19_gram467_run0 := by decide +kernel

private theorem box27686_19_gram467_run : box27686_19_gram466_left.bind (run row27686Orientation.signs 24 0xb7839740b39887939873907398409740847184a78793849340313270974098102173807350739143a471437197417031) = box27686_19_gram467_run0 :=
  box27686_19_gram467_run0_eq

private def box27686_19_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram467_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram467_left : Option (Grid 12) := box27686_19_gram467_leftRows.map Grid.ofRows
private theorem box27686_19_gram467_left_eq : splitChild? row27686Orientation.signs box27686_19_gram467_run0 0 0 1 10 (150100704149380) false = box27686_19_gram467_left := by decide +kernel

private def box27686_19_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram467_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram467_right : Option (Grid 12) := box27686_19_gram467_rightRows.map Grid.ofRows
private theorem box27686_19_gram467_right_eq : splitChild? row27686Orientation.signs box27686_19_gram467_run0 0 0 1 10 (150100704149380) true = box27686_19_gram467_right := by decide +kernel

private def box27686_19_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram467_left.bind (run row27686Orientation.signs 21 0xa15252b6b2a3ba83b573b3a9b398b79497a3a9839873a2735273a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram468_run0 : Option (Grid 12) := box27686_19_gram468_run0Rows.map Grid.ofRows
private theorem box27686_19_gram468_run0_eq : (box27686_19_gram467_left.bind (run row27686Orientation.signs 21 0xa15252b6b2a3ba83b573b3a9b398b79497a3a9839873a2735273a341a94087a3a07375a1a471a051a341)) = box27686_19_gram468_run0 := by decide +kernel

private theorem box27686_19_gram468_run : box27686_19_gram467_left.bind (run row27686Orientation.signs 21 0xa15252b6b2a3ba83b573b3a9b398b79497a3a9839873a2735273a341a94087a3a07375a1a471a051a341) = box27686_19_gram468_run0 :=
  box27686_19_gram468_run0_eq

def box27686_19_gram468 : Tree 12 := .close 21 0xa15252b6b2a3ba83b573b3a9b398b79497a3a9839873a2735273a341a94087a3a07375a1a471a051a341
private theorem box27686_19_gram468_checked : box27686_19_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram468_run (by decide +kernel)

private def box27686_19_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram467_right.bind (run row27686Orientation.signs 5 0x87a35371a34175a1a471))).map Grid.toRows)
private def box27686_19_gram469_run0 : Option (Grid 12) := box27686_19_gram469_run0Rows.map Grid.ofRows
private theorem box27686_19_gram469_run0_eq : (box27686_19_gram467_right.bind (run row27686Orientation.signs 5 0x87a35371a34175a1a471)) = box27686_19_gram469_run0 := by decide +kernel

private theorem box27686_19_gram469_run : box27686_19_gram467_right.bind (run row27686Orientation.signs 5 0x87a35371a34175a1a471) = box27686_19_gram469_run0 :=
  box27686_19_gram469_run0_eq

private def box27686_19_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram469_run0 0 0 3 7 (11223716079569) false).map Grid.toRows)
private def box27686_19_gram469_left : Option (Grid 12) := box27686_19_gram469_leftRows.map Grid.ofRows
private theorem box27686_19_gram469_left_eq : splitChild? row27686Orientation.signs box27686_19_gram469_run0 0 0 3 7 (11223716079569) false = box27686_19_gram469_left := by decide +kernel

private def box27686_19_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram469_run0 0 0 3 7 (11223716079569) true).map Grid.toRows)
private def box27686_19_gram469_right : Option (Grid 12) := box27686_19_gram469_rightRows.map Grid.ofRows
private theorem box27686_19_gram469_right_eq : splitChild? row27686Orientation.signs box27686_19_gram469_run0 0 0 3 7 (11223716079569) true = box27686_19_gram469_right := by decide +kernel

private def box27686_19_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram469_left.bind (run row27686Orientation.signs 28 0x7352753252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba839873a27391738173a34132709740b39887a387939873907343717031))).map Grid.toRows)
private def box27686_19_gram470_run0 : Option (Grid 12) := box27686_19_gram470_run0Rows.map Grid.ofRows
private theorem box27686_19_gram470_run0_eq : (box27686_19_gram469_left.bind (run row27686Orientation.signs 28 0x7352753252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba839873a27391738173a34132709740b39887a387939873907343717031)) = box27686_19_gram470_run0 := by decide +kernel

private theorem box27686_19_gram470_run : box27686_19_gram469_left.bind (run row27686Orientation.signs 28 0x7352753252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba839873a27391738173a34132709740b39887a387939873907343717031) = box27686_19_gram470_run0 :=
  box27686_19_gram470_run0_eq

def box27686_19_gram470 : Tree 12 := .close 28 0x7352753252b6b2a3b5735273ba81b781b7a8b398b1988793b193ba839873a27391738173a34132709740b39887a387939873907343717031
private theorem box27686_19_gram470_checked : box27686_19_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram470_run (by decide +kernel)

private def box27686_19_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram469_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b57391739740b7a887a38793ba83b783a2739073a341403132709740b398987352735371437170313270))).map Grid.toRows)
private def box27686_19_gram471_run0 : Option (Grid 12) := box27686_19_gram471_run0Rows.map Grid.ofRows
private theorem box27686_19_gram471_run0_eq : (box27686_19_gram469_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b57391739740b7a887a38793ba83b783a2739073a341403132709740b398987352735371437170313270)) = box27686_19_gram471_run0 := by decide +kernel

private def box27686_19_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram471_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba32))).map Grid.toRows)
private def box27686_19_gram471_run32 : Option (Grid 12) := box27686_19_gram471_run32Rows.map Grid.ofRows
private theorem box27686_19_gram471_run32_eq : (box27686_19_gram471_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba32)) = box27686_19_gram471_run32 := by decide +kernel

private theorem box27686_19_gram471_run : box27686_19_gram469_right.bind (run row27686Orientation.signs 36 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b57391739740b7a887a38793ba83b783a2739073a341403132709740b398987352735371437170313270) = box27686_19_gram471_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b57391739740b7a887a38793ba83b783a2739073a341403132709740b398987352735371437170313270 box27686_19_gram471_run0_eq (box27686_19_gram471_run32_eq)

def box27686_19_gram471 : Tree 12 := .close 36 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b57391739740b7a887a38793ba83b783a2739073a341403132709740b398987352735371437170313270
private theorem box27686_19_gram471_checked : box27686_19_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram469_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram471_run (by decide +kernel)

def box27686_19_gram469 : Tree 12 := .split 5 0x87a35371a34175a1a471 3 7 (11223716079569) box27686_19_gram470 box27686_19_gram471
private theorem box27686_19_gram469_checked : box27686_19_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram467_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram469_run box27686_19_gram469_left_eq box27686_19_gram469_right_eq box27686_19_gram470_checked box27686_19_gram471_checked

def box27686_19_gram467 : Tree 12 := .split 24 0xb7839740b39887939873907398409740847184a78793849340313270974098102173807350739143a471437197417031 1 10 (150100704149380) box27686_19_gram468 box27686_19_gram469
private theorem box27686_19_gram467_checked : box27686_19_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram466_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram467_run box27686_19_gram467_left_eq box27686_19_gram467_right_eq box27686_19_gram468_checked box27686_19_gram469_checked

private def box27686_19_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram466_right.bind (run row27686Orientation.signs 16 0x984084938073847184a7879398719740914087a34031a471a371437197317031))).map Grid.toRows)
private def box27686_19_gram472_run0 : Option (Grid 12) := box27686_19_gram472_run0Rows.map Grid.ofRows
private theorem box27686_19_gram472_run0_eq : (box27686_19_gram466_right.bind (run row27686Orientation.signs 16 0x984084938073847184a7879398719740914087a34031a471a371437197317031)) = box27686_19_gram472_run0 := by decide +kernel

private theorem box27686_19_gram472_run : box27686_19_gram466_right.bind (run row27686Orientation.signs 16 0x984084938073847184a7879398719740914087a34031a471a371437197317031) = box27686_19_gram472_run0 :=
  box27686_19_gram472_run0_eq

private def box27686_19_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram472_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram472_left : Option (Grid 12) := box27686_19_gram472_leftRows.map Grid.ofRows
private theorem box27686_19_gram472_left_eq : splitChild? row27686Orientation.signs box27686_19_gram472_run0 0 0 1 10 (150100704149380) false = box27686_19_gram472_left := by decide +kernel

private def box27686_19_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram472_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram472_right : Option (Grid 12) := box27686_19_gram472_rightRows.map Grid.ofRows
private theorem box27686_19_gram472_right_eq : splitChild? row27686Orientation.signs box27686_19_gram472_run0 0 0 1 10 (150100704149380) true = box27686_19_gram472_right := by decide +kernel

private def box27686_19_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram472_left.bind (run row27686Orientation.signs 5 0x87a375a1a471a371a341))).map Grid.toRows)
private def box27686_19_gram473_run0 : Option (Grid 12) := box27686_19_gram473_run0Rows.map Grid.ofRows
private theorem box27686_19_gram473_run0_eq : (box27686_19_gram472_left.bind (run row27686Orientation.signs 5 0x87a375a1a471a371a341)) = box27686_19_gram473_run0 := by decide +kernel

private theorem box27686_19_gram473_run : box27686_19_gram472_left.bind (run row27686Orientation.signs 5 0x87a375a1a471a371a341) = box27686_19_gram473_run0 :=
  box27686_19_gram473_run0_eq

private def box27686_19_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram473_run0 0 0 3 7 (11223716079569) false).map Grid.toRows)
private def box27686_19_gram473_left : Option (Grid 12) := box27686_19_gram473_leftRows.map Grid.ofRows
private theorem box27686_19_gram473_left_eq : splitChild? row27686Orientation.signs box27686_19_gram473_run0 0 0 3 7 (11223716079569) false = box27686_19_gram473_left := by decide +kernel

private def box27686_19_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram473_run0 0 0 3 7 (11223716079569) true).map Grid.toRows)
private def box27686_19_gram473_right : Option (Grid 12) := box27686_19_gram473_rightRows.map Grid.ofRows
private theorem box27686_19_gram473_right_eq : splitChild? row27686Orientation.signs box27686_19_gram473_run0 0 0 3 7 (11223716079569) true = box27686_19_gram473_right := by decide +kernel

private def box27686_19_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram473_left.bind (run row27686Orientation.signs 32 0x52b652969673b5737632632163b996b8b7a8b2a861a5b375ba92b792ba329671a6218621b39861a5b2659873b5739573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a34140313270a9409740b39887a387939873a073a371537143717031))).map Grid.toRows)
private def box27686_19_gram474_run0 : Option (Grid 12) := box27686_19_gram474_run0Rows.map Grid.ofRows
private theorem box27686_19_gram474_run0_eq : (box27686_19_gram473_left.bind (run row27686Orientation.signs 32 0x52b652969673b5737632632163b996b8b7a8b2a861a5b375ba92b792ba329671a6218621b39861a5b2659873b5739573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a34140313270a9409740b39887a387939873a073a371537143717031)) = box27686_19_gram474_run0 := by decide +kernel

private def box27686_19_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram474_run0.bind (run row27686Orientation.signs 31 0x52b652969673b5737632632163b996b8b7a8b2a861a5b375ba92b792ba329671a6218621b39861a5b2659873b5739573827391738173a653769296726352))).map Grid.toRows)
private def box27686_19_gram474_run32 : Option (Grid 12) := box27686_19_gram474_run32Rows.map Grid.ofRows
private theorem box27686_19_gram474_run32_eq : (box27686_19_gram474_run0.bind (run row27686Orientation.signs 31 0x52b652969673b5737632632163b996b8b7a8b2a861a5b375ba92b792ba329671a6218621b39861a5b2659873b5739573827391738173a653769296726352)) = box27686_19_gram474_run32 := by decide +kernel

private theorem box27686_19_gram474_run : box27686_19_gram473_left.bind (run row27686Orientation.signs 63 0x52b652969673b5737632632163b996b8b7a8b2a861a5b375ba92b792ba329671a6218621b39861a5b2659873b5739573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a34140313270a9409740b39887a387939873a073a371537143717031) = box27686_19_gram474_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x52b652969673b5737632632163b996b8b7a8b2a861a5b375ba92b792ba329671a6218621b39861a5b2659873b5739573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a34140313270a9409740b39887a387939873a073a371537143717031 box27686_19_gram474_run0_eq (box27686_19_gram474_run32_eq)

def box27686_19_gram474 : Tree 12 := .close 63 0x52b652969673b5737632632163b996b8b7a8b2a861a5b375ba92b792ba329671a6218621b39861a5b2659873b5739573827391738173a65376929672635292a0a9409740b398b79497a387a392a390a38793a983b7839873a27352732173a0736372a34140313270a9409740b39887a387939873a073a371537143717031
private theorem box27686_19_gram474_checked : box27686_19_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram473_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram474_run (by decide +kernel)

private def box27686_19_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram473_right.bind (run row27686Orientation.signs 32 0x98b69671862186b961a596738273817376929671a62161a5879398739173a65376929672635292a0a9409740914097a387a392a390a3a983a273527321736372a34140313270a940a073a3716371537143717031))).map Grid.toRows)
private def box27686_19_gram475_run0 : Option (Grid 12) := box27686_19_gram475_run0Rows.map Grid.ofRows
private theorem box27686_19_gram475_run0_eq : (box27686_19_gram473_right.bind (run row27686Orientation.signs 32 0x98b69671862186b961a596738273817376929671a62161a5879398739173a65376929672635292a0a9409740914097a387a392a390a3a983a273527321736372a34140313270a940a073a3716371537143717031)) = box27686_19_gram475_run0 := by decide +kernel

private def box27686_19_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram475_run0.bind (run row27686Orientation.signs 10 0x98b69671862186b961a596738273817376929671))).map Grid.toRows)
private def box27686_19_gram475_run32 : Option (Grid 12) := box27686_19_gram475_run32Rows.map Grid.ofRows
private theorem box27686_19_gram475_run32_eq : (box27686_19_gram475_run0.bind (run row27686Orientation.signs 10 0x98b69671862186b961a596738273817376929671)) = box27686_19_gram475_run32 := by decide +kernel

private theorem box27686_19_gram475_run : box27686_19_gram473_right.bind (run row27686Orientation.signs 42 0x98b69671862186b961a596738273817376929671a62161a5879398739173a65376929672635292a0a9409740914097a387a392a390a3a983a273527321736372a34140313270a940a073a3716371537143717031) = box27686_19_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69671862186b961a596738273817376929671a62161a5879398739173a65376929672635292a0a9409740914097a387a392a390a3a983a273527321736372a34140313270a940a073a3716371537143717031 box27686_19_gram475_run0_eq (box27686_19_gram475_run32_eq)

def box27686_19_gram475 : Tree 12 := .close 42 0x98b69671862186b961a596738273817376929671a62161a5879398739173a65376929672635292a0a9409740914097a387a392a390a3a983a273527321736372a34140313270a940a073a3716371537143717031
private theorem box27686_19_gram475_checked : box27686_19_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram473_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram475_run (by decide +kernel)

def box27686_19_gram473 : Tree 12 := .split 5 0x87a375a1a471a371a341 3 7 (11223716079569) box27686_19_gram474 box27686_19_gram475
private theorem box27686_19_gram473_checked : box27686_19_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram472_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram473_run box27686_19_gram473_left_eq box27686_19_gram473_right_eq box27686_19_gram474_checked box27686_19_gram475_checked

private def box27686_19_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram472_right.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_19_gram476_run0 : Option (Grid 12) := box27686_19_gram476_run0Rows.map Grid.ofRows
private theorem box27686_19_gram476_run0_eq : (box27686_19_gram472_right.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_19_gram476_run0 := by decide +kernel

private theorem box27686_19_gram476_run : box27686_19_gram472_right.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_19_gram476_run0 :=
  box27686_19_gram476_run0_eq

private def box27686_19_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram476_run0 0 0 3 7 (11223716079569) false).map Grid.toRows)
private def box27686_19_gram476_left : Option (Grid 12) := box27686_19_gram476_leftRows.map Grid.ofRows
private theorem box27686_19_gram476_left_eq : splitChild? row27686Orientation.signs box27686_19_gram476_run0 0 0 3 7 (11223716079569) false = box27686_19_gram476_left := by decide +kernel

private def box27686_19_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram476_run0 0 0 3 7 (11223716079569) true).map Grid.toRows)
private def box27686_19_gram476_right : Option (Grid 12) := box27686_19_gram476_rightRows.map Grid.ofRows
private theorem box27686_19_gram476_right_eq : splitChild? row27686Orientation.signs box27686_19_gram476_run0 0 0 3 7 (11223716079569) true = box27686_19_gram476_right := by decide +kernel

private def box27686_19_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram476_left.bind (run row27686Orientation.signs 32 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b573827391738173a65376536352a9409740b398b79487a390a38793b78397839873a27352732173a07363725371a34140313270a940974087a375a38793a073537143717031))).map Grid.toRows)
private def box27686_19_gram477_run0 : Option (Grid 12) := box27686_19_gram477_run0Rows.map Grid.ofRows
private theorem box27686_19_gram477_run0_eq : (box27686_19_gram476_left.bind (run row27686Orientation.signs 32 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b573827391738173a65376536352a9409740b398b79487a390a38793b78397839873a27352732173a07363725371a34140313270a940974087a375a38793a073537143717031)) = box27686_19_gram477_run0 := by decide +kernel

private def box27686_19_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram477_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b57382739173))).map Grid.toRows)
private def box27686_19_gram477_run32 : Option (Grid 12) := box27686_19_gram477_run32Rows.map Grid.ofRows
private theorem box27686_19_gram477_run32_eq : (box27686_19_gram477_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b57382739173)) = box27686_19_gram477_run32 := by decide +kernel

private def box27686_19_gram477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram477_run32.bind (run row27686Orientation.signs 9 0x76a3a6937693a67396739753769263729762))).map Grid.toRows)
private def box27686_19_gram477_run64 : Option (Grid 12) := box27686_19_gram477_run64Rows.map Grid.ofRows
private theorem box27686_19_gram477_run64_eq : (box27686_19_gram477_run32.bind (run row27686Orientation.signs 9 0x76a3a6937693a67396739753769263729762)) = box27686_19_gram477_run64 := by decide +kernel

private theorem box27686_19_gram477_run : box27686_19_gram476_left.bind (run row27686Orientation.signs 73 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b573827391738173a65376536352a9409740b398b79487a390a38793b78397839873a27352732173a07363725371a34140313270a940974087a375a38793a073537143717031) = box27686_19_gram477_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b573827391738173a65376536352a9409740b398b79487a390a38793b78397839873a27352732173a07363725371a34140313270a940974087a375a38793a073537143717031 box27686_19_gram477_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b57382739173 box27686_19_gram477_run32_eq (box27686_19_gram477_run64_eq))

def box27686_19_gram477 : Tree 12 := .close 73 0x76a3a6937693a673967397537692637297629562769196715371762192a0a94063b996b8b39861a5a675b37575a3917376a2b7929671a621862192a09740914061a5a675b26592a390a39873b573827391738173a65376536352a9409740b398b79487a390a38793b78397839873a27352732173a07363725371a34140313270a940974087a375a38793a073537143717031
private theorem box27686_19_gram477_checked : box27686_19_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram477_run (by decide +kernel)

private def box27686_19_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram476_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762163219740914096b861a590a398739173817376a2a6218621a940974061a590a38793a6536352a27382735273817321736372a34140313270a9409740a67587a375a38793a073537143717031))).map Grid.toRows)
private def box27686_19_gram478_run0 : Option (Grid 12) := box27686_19_gram478_run0Rows.map Grid.ofRows
private theorem box27686_19_gram478_run0_eq : (box27686_19_gram476_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762163219740914096b861a590a398739173817376a2a6218621a940974061a590a38793a6536352a27382735273817321736372a34140313270a9409740a67587a375a38793a073537143717031)) = box27686_19_gram478_run0 := by decide +kernel

private def box27686_19_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram478_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696718621762163219740914096b861a590a3))).map Grid.toRows)
private def box27686_19_gram478_run32 : Option (Grid 12) := box27686_19_gram478_run32Rows.map Grid.ofRows
private theorem box27686_19_gram478_run32_eq : (box27686_19_gram478_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696718621762163219740914096b861a590a3)) = box27686_19_gram478_run32 := by decide +kernel

private theorem box27686_19_gram478_run : box27686_19_gram476_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b696718621762163219740914096b861a590a398739173817376a2a6218621a940974061a590a38793a6536352a27382735273817321736372a34140313270a9409740a67587a375a38793a073537143717031) = box27686_19_gram478_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b696718621762163219740914096b861a590a398739173817376a2a6218621a940974061a590a38793a6536352a27382735273817321736372a34140313270a9409740a67587a375a38793a073537143717031 box27686_19_gram478_run0_eq (box27686_19_gram478_run32_eq)

def box27686_19_gram478 : Tree 12 := .close 45 0x63b996b8b39898b696718621762163219740914096b861a590a398739173817376a2a6218621a940974061a590a38793a6536352a27382735273817321736372a34140313270a9409740a67587a375a38793a073537143717031
private theorem box27686_19_gram478_checked : box27686_19_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram478_run (by decide +kernel)

def box27686_19_gram476 : Tree 12 := .split 3 0xa34175a1a471 3 7 (11223716079569) box27686_19_gram477 box27686_19_gram478
private theorem box27686_19_gram476_checked : box27686_19_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram476_run box27686_19_gram476_left_eq box27686_19_gram476_right_eq box27686_19_gram477_checked box27686_19_gram478_checked

def box27686_19_gram472 : Tree 12 := .split 16 0x984084938073847184a7879398719740914087a34031a471a371437197317031 1 10 (150100704149380) box27686_19_gram473 box27686_19_gram476
private theorem box27686_19_gram472_checked : box27686_19_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram466_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram472_run box27686_19_gram472_left_eq box27686_19_gram472_right_eq box27686_19_gram473_checked box27686_19_gram476_checked

def box27686_19_gram466 : Tree 12 := .split 4 0x87a3a34191434371 1 7 (-104195473702613) box27686_19_gram467 box27686_19_gram472
theorem box27686_19_gram466_checked : box27686_19_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram466_run box27686_19_gram466_left_eq box27686_19_gram466_right_eq box27686_19_gram467_checked box27686_19_gram472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
