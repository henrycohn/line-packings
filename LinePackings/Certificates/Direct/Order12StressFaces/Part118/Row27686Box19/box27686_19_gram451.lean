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
private def box27686_19_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram450_left.bind (run row27686Orientation.signs 4 0x87a3a34191434371))).map Grid.toRows)
private def box27686_19_gram451_run0 : Option (Grid 12) := box27686_19_gram451_run0Rows.map Grid.ofRows
private theorem box27686_19_gram451_run0_eq : (box27686_19_gram450_left.bind (run row27686Orientation.signs 4 0x87a3a34191434371)) = box27686_19_gram451_run0 := by decide +kernel

private theorem box27686_19_gram451_run : box27686_19_gram450_left.bind (run row27686Orientation.signs 4 0x87a3a34191434371) = box27686_19_gram451_run0 :=
  box27686_19_gram451_run0_eq

private def box27686_19_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram451_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram451_left : Option (Grid 12) := box27686_19_gram451_leftRows.map Grid.ofRows
private theorem box27686_19_gram451_left_eq : splitChild? row27686Orientation.signs box27686_19_gram451_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram451_left := by decide +kernel

private def box27686_19_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram451_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram451_right : Option (Grid 12) := box27686_19_gram451_rightRows.map Grid.ofRows
private theorem box27686_19_gram451_right_eq : splitChild? row27686Orientation.signs box27686_19_gram451_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram451_right := by decide +kernel

private def box27686_19_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram451_left.bind (run row27686Orientation.signs 13 0x98408493847184a7879380739871403197409143437197417031))).map Grid.toRows)
private def box27686_19_gram452_run0 : Option (Grid 12) := box27686_19_gram452_run0Rows.map Grid.ofRows
private theorem box27686_19_gram452_run0_eq : (box27686_19_gram451_left.bind (run row27686Orientation.signs 13 0x98408493847184a7879380739871403197409143437197417031)) = box27686_19_gram452_run0 := by decide +kernel

private theorem box27686_19_gram452_run : box27686_19_gram451_left.bind (run row27686Orientation.signs 13 0x98408493847184a7879380739871403197409143437197417031) = box27686_19_gram452_run0 :=
  box27686_19_gram452_run0_eq

private def box27686_19_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram452_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram452_left : Option (Grid 12) := box27686_19_gram452_leftRows.map Grid.ofRows
private theorem box27686_19_gram452_left_eq : splitChild? row27686Orientation.signs box27686_19_gram452_run0 0 0 1 10 (150100704149380) false = box27686_19_gram452_left := by decide +kernel

private def box27686_19_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram452_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram452_right : Option (Grid 12) := box27686_19_gram452_rightRows.map Grid.ofRows
private theorem box27686_19_gram452_right_eq : splitChild? row27686Orientation.signs box27686_19_gram452_run0 0 0 1 10 (150100704149380) true = box27686_19_gram452_right := by decide +kernel

private def box27686_19_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram452_left.bind (run row27686Orientation.signs 11 0xb39887939873a940974087a3a341a07375a1a471a371))).map Grid.toRows)
private def box27686_19_gram453_run0 : Option (Grid 12) := box27686_19_gram453_run0Rows.map Grid.ofRows
private theorem box27686_19_gram453_run0_eq : (box27686_19_gram452_left.bind (run row27686Orientation.signs 11 0xb39887939873a940974087a3a341a07375a1a471a371)) = box27686_19_gram453_run0 := by decide +kernel

private theorem box27686_19_gram453_run : box27686_19_gram452_left.bind (run row27686Orientation.signs 11 0xb39887939873a940974087a3a341a07375a1a471a371) = box27686_19_gram453_run0 :=
  box27686_19_gram453_run0_eq

private def box27686_19_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram453_run0 0 0 3 7 (-670740049417) false).map Grid.toRows)
private def box27686_19_gram453_left : Option (Grid 12) := box27686_19_gram453_leftRows.map Grid.ofRows
private theorem box27686_19_gram453_left_eq : splitChild? row27686Orientation.signs box27686_19_gram453_run0 0 0 3 7 (-670740049417) false = box27686_19_gram453_left := by decide +kernel

private def box27686_19_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram453_run0 0 0 3 7 (-670740049417) true).map Grid.toRows)
private def box27686_19_gram453_right : Option (Grid 12) := box27686_19_gram453_rightRows.map Grid.ofRows
private theorem box27686_19_gram453_right_eq : splitChild? row27686Orientation.signs box27686_19_gram453_run0 0 0 3 7 (-670740049417) true = box27686_19_gram453_right := by decide +kernel

private def box27686_19_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram453_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a3a9839873b573a2735273a3413270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031))).map Grid.toRows)
private def box27686_19_gram454_run0 : Option (Grid 12) := box27686_19_gram454_run0Rows.map Grid.ofRows
private theorem box27686_19_gram454_run0_eq : (box27686_19_gram453_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a3a9839873b573a2735273a3413270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031)) = box27686_19_gram454_run0 := by decide +kernel

private theorem box27686_19_gram454_run : box27686_19_gram453_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a3a9839873b573a2735273a3413270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031) = box27686_19_gram454_run0 :=
  box27686_19_gram454_run0_eq

def box27686_19_gram454 : Tree 12 := .close 32 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a3a9839873b573a2735273a3413270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031
private theorem box27686_19_gram454_checked : box27686_19_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram453_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram454_run (by decide +kernel)

private def box27686_19_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram453_right.bind (run row27686Orientation.signs 28 0x52b6b2a3b573b792ba3292a0b3a9b398b2659873b573a9409740b398b79497a392a390a3a983b7839873a2735273a073a371537170313270))).map Grid.toRows)
private def box27686_19_gram455_run0 : Option (Grid 12) := box27686_19_gram455_run0Rows.map Grid.ofRows
private theorem box27686_19_gram455_run0_eq : (box27686_19_gram453_right.bind (run row27686Orientation.signs 28 0x52b6b2a3b573b792ba3292a0b3a9b398b2659873b573a9409740b398b79497a392a390a3a983b7839873a2735273a073a371537170313270)) = box27686_19_gram455_run0 := by decide +kernel

private theorem box27686_19_gram455_run : box27686_19_gram453_right.bind (run row27686Orientation.signs 28 0x52b6b2a3b573b792ba3292a0b3a9b398b2659873b573a9409740b398b79497a392a390a3a983b7839873a2735273a073a371537170313270) = box27686_19_gram455_run0 :=
  box27686_19_gram455_run0_eq

def box27686_19_gram455 : Tree 12 := .close 28 0x52b6b2a3b573b792ba3292a0b3a9b398b2659873b573a9409740b398b79497a392a390a3a983b7839873a2735273a073a371537170313270
private theorem box27686_19_gram455_checked : box27686_19_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram453_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram455_run (by decide +kernel)

def box27686_19_gram453 : Tree 12 := .split 11 0xb39887939873a940974087a3a341a07375a1a471a371 3 7 (-670740049417) box27686_19_gram454 box27686_19_gram455
private theorem box27686_19_gram453_checked : box27686_19_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram452_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram453_run box27686_19_gram453_left_eq box27686_19_gram453_right_eq box27686_19_gram454_checked box27686_19_gram455_checked

private def box27686_19_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram452_right.bind (run row27686Orientation.signs 8 0x9740b3988793987387a3a34175a1a471))).map Grid.toRows)
private def box27686_19_gram456_run0 : Option (Grid 12) := box27686_19_gram456_run0Rows.map Grid.ofRows
private theorem box27686_19_gram456_run0_eq : (box27686_19_gram452_right.bind (run row27686Orientation.signs 8 0x9740b3988793987387a3a34175a1a471)) = box27686_19_gram456_run0 := by decide +kernel

private theorem box27686_19_gram456_run : box27686_19_gram452_right.bind (run row27686Orientation.signs 8 0x9740b3988793987387a3a34175a1a471) = box27686_19_gram456_run0 :=
  box27686_19_gram456_run0_eq

private def box27686_19_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram456_run0 0 0 3 7 (-670740049417) false).map Grid.toRows)
private def box27686_19_gram456_left : Option (Grid 12) := box27686_19_gram456_leftRows.map Grid.ofRows
private theorem box27686_19_gram456_left_eq : splitChild? row27686Orientation.signs box27686_19_gram456_run0 0 0 3 7 (-670740049417) false = box27686_19_gram456_left := by decide +kernel

private def box27686_19_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram456_run0 0 0 3 7 (-670740049417) true).map Grid.toRows)
private def box27686_19_gram456_right : Option (Grid 12) := box27686_19_gram456_rightRows.map Grid.ofRows
private theorem box27686_19_gram456_right_eq : splitChild? row27686Orientation.signs box27686_19_gram456_run0 0 0 3 7 (-670740049417) true = box27686_19_gram456_right := by decide +kernel

private def box27686_19_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram456_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b398b375b2658793b7839873b573ba329740b398b265b79487a38793b78397839873b573a273527390735371a341403132709740b398b79487a375a3b78397839873a371537143717031))).map Grid.toRows)
private def box27686_19_gram457_run0 : Option (Grid 12) := box27686_19_gram457_run0Rows.map Grid.ofRows
private theorem box27686_19_gram457_run0_eq : (box27686_19_gram456_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b398b375b2658793b7839873b573ba329740b398b265b79487a38793b78397839873b573a273527390735371a341403132709740b398b79487a375a3b78397839873a371537143717031)) = box27686_19_gram457_run0 := by decide +kernel

private def box27686_19_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram457_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573ba32b732b7a8b398b375b2658793b783))).map Grid.toRows)
private def box27686_19_gram457_run32 : Option (Grid 12) := box27686_19_gram457_run32Rows.map Grid.ofRows
private theorem box27686_19_gram457_run32_eq : (box27686_19_gram457_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573ba32b732b7a8b398b375b2658793b783)) = box27686_19_gram457_run32 := by decide +kernel

private theorem box27686_19_gram457_run : box27686_19_gram456_left.bind (run row27686Orientation.signs 43 0x52b6b2a3b573ba32b732b7a8b398b375b2658793b7839873b573ba329740b398b265b79487a38793b78397839873b573a273527390735371a341403132709740b398b79487a375a3b78397839873a371537143717031) = box27686_19_gram457_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b2a3b573ba32b732b7a8b398b375b2658793b7839873b573ba329740b398b265b79487a38793b78397839873b573a273527390735371a341403132709740b398b79487a375a3b78397839873a371537143717031 box27686_19_gram457_run0_eq (box27686_19_gram457_run32_eq)

def box27686_19_gram457 : Tree 12 := .close 43 0x52b6b2a3b573ba32b732b7a8b398b375b2658793b7839873b573ba329740b398b265b79487a38793b78397839873b573a273527390735371a341403132709740b398b79487a375a3b78397839873a371537143717031
private theorem box27686_19_gram457_checked : box27686_19_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram456_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram457_run (by decide +kernel)

private def box27686_19_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram456_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b781b7a8b398b1988793b193987391738173ba329740b398b2659873b573a2735273403132709740b398b79487a375a3b78397839873537143717031))).map Grid.toRows)
private def box27686_19_gram458_run0 : Option (Grid 12) := box27686_19_gram458_run0Rows.map Grid.ofRows
private theorem box27686_19_gram458_run0_eq : (box27686_19_gram456_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b781b7a8b398b1988793b193987391738173ba329740b398b2659873b573a2735273403132709740b398b79487a375a3b78397839873537143717031)) = box27686_19_gram458_run0 := by decide +kernel

private def box27686_19_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram458_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3))).map Grid.toRows)
private def box27686_19_gram458_run32 : Option (Grid 12) := box27686_19_gram458_run32Rows.map Grid.ofRows
private theorem box27686_19_gram458_run32_eq : (box27686_19_gram458_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3)) = box27686_19_gram458_run32 := by decide +kernel

private theorem box27686_19_gram458_run : box27686_19_gram456_right.bind (run row27686Orientation.signs 34 0x52b6b2a3b573ba81b781b7a8b398b1988793b193987391738173ba329740b398b2659873b573a2735273403132709740b398b79487a375a3b78397839873537143717031) = box27686_19_gram458_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b2a3b573ba81b781b7a8b398b1988793b193987391738173ba329740b398b2659873b573a2735273403132709740b398b79487a375a3b78397839873537143717031 box27686_19_gram458_run0_eq (box27686_19_gram458_run32_eq)

def box27686_19_gram458 : Tree 12 := .close 34 0x52b6b2a3b573ba81b781b7a8b398b1988793b193987391738173ba329740b398b2659873b573a2735273403132709740b398b79487a375a3b78397839873537143717031
private theorem box27686_19_gram458_checked : box27686_19_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram456_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram458_run (by decide +kernel)

def box27686_19_gram456 : Tree 12 := .split 8 0x9740b3988793987387a3a34175a1a471 3 7 (-670740049417) box27686_19_gram457 box27686_19_gram458
private theorem box27686_19_gram456_checked : box27686_19_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram452_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram456_run box27686_19_gram456_left_eq box27686_19_gram456_right_eq box27686_19_gram457_checked box27686_19_gram458_checked

def box27686_19_gram452 : Tree 12 := .split 13 0x98408493847184a7879380739871403197409143437197417031 1 10 (150100704149380) box27686_19_gram453 box27686_19_gram456
private theorem box27686_19_gram452_checked : box27686_19_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram451_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram452_run box27686_19_gram452_left_eq box27686_19_gram452_right_eq box27686_19_gram453_checked box27686_19_gram456_checked

private def box27686_19_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram451_right.bind (run row27686Orientation.signs 21 0x5031984084932173807384715371973140313270981087a375a384738073914387a175a1a37143717031))).map Grid.toRows)
private def box27686_19_gram459_run0 : Option (Grid 12) := box27686_19_gram459_run0Rows.map Grid.ofRows
private theorem box27686_19_gram459_run0_eq : (box27686_19_gram451_right.bind (run row27686Orientation.signs 21 0x5031984084932173807384715371973140313270981087a375a384738073914387a175a1a37143717031)) = box27686_19_gram459_run0 := by decide +kernel

private theorem box27686_19_gram459_run : box27686_19_gram451_right.bind (run row27686Orientation.signs 21 0x5031984084932173807384715371973140313270981087a375a384738073914387a175a1a37143717031) = box27686_19_gram459_run0 :=
  box27686_19_gram459_run0_eq

private def box27686_19_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram459_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram459_left : Option (Grid 12) := box27686_19_gram459_leftRows.map Grid.ofRows
private theorem box27686_19_gram459_left_eq : splitChild? row27686Orientation.signs box27686_19_gram459_run0 0 0 1 10 (150100704149380) false = box27686_19_gram459_left := by decide +kernel

private def box27686_19_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram459_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram459_right : Option (Grid 12) := box27686_19_gram459_rightRows.map Grid.ofRows
private theorem box27686_19_gram459_right_eq : splitChild? row27686Orientation.signs box27686_19_gram459_run0 0 0 1 10 (150100704149380) true = box27686_19_gram459_right := by decide +kernel

private def box27686_19_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram459_left.bind (run row27686Orientation.signs 8 0xa9406052a05150315273537175a1a471))).map Grid.toRows)
private def box27686_19_gram460_run0 : Option (Grid 12) := box27686_19_gram460_run0Rows.map Grid.ofRows
private theorem box27686_19_gram460_run0_eq : (box27686_19_gram459_left.bind (run row27686Orientation.signs 8 0xa9406052a05150315273537175a1a471)) = box27686_19_gram460_run0 := by decide +kernel

private theorem box27686_19_gram460_run : box27686_19_gram459_left.bind (run row27686Orientation.signs 8 0xa9406052a05150315273537175a1a471) = box27686_19_gram460_run0 :=
  box27686_19_gram460_run0_eq

private def box27686_19_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram460_run0 0 0 3 7 (-670740049417) false).map Grid.toRows)
private def box27686_19_gram460_left : Option (Grid 12) := box27686_19_gram460_leftRows.map Grid.ofRows
private theorem box27686_19_gram460_left_eq : splitChild? row27686Orientation.signs box27686_19_gram460_run0 0 0 3 7 (-670740049417) false = box27686_19_gram460_left := by decide +kernel

private def box27686_19_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram460_run0 0 0 3 7 (-670740049417) true).map Grid.toRows)
private def box27686_19_gram460_right : Option (Grid 12) := box27686_19_gram460_rightRows.map Grid.ofRows
private theorem box27686_19_gram460_right_eq : splitChild? row27686Orientation.signs box27686_19_gram460_run0 0 0 3 7 (-670740049417) true = box27686_19_gram460_right := by decide +kernel

private def box27686_19_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram460_left.bind (run row27686Orientation.signs 32 0x529696a5a693956296819671a621632186b996b861a595739671a621862192a0a94061a59873827391738173a051a621974061a587a392a38793a983a27321735073a65376536352a34140313270974063205273a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram461_run0 : Option (Grid 12) := box27686_19_gram461_run0Rows.map Grid.ofRows
private theorem box27686_19_gram461_run0_eq : (box27686_19_gram460_left.bind (run row27686Orientation.signs 32 0x529696a5a693956296819671a621632186b996b861a595739671a621862192a0a94061a59873827391738173a051a621974061a587a392a38793a983a27321735073a65376536352a34140313270974063205273a3715371437170313270)) = box27686_19_gram461_run0 := by decide +kernel

private def box27686_19_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram461_run0.bind (run row27686Orientation.signs 15 0x529696a5a693956296819671a621632186b996b861a595739671a6218621))).map Grid.toRows)
private def box27686_19_gram461_run32 : Option (Grid 12) := box27686_19_gram461_run32Rows.map Grid.ofRows
private theorem box27686_19_gram461_run32_eq : (box27686_19_gram461_run0.bind (run row27686Orientation.signs 15 0x529696a5a693956296819671a621632186b996b861a595739671a6218621)) = box27686_19_gram461_run32 := by decide +kernel

private theorem box27686_19_gram461_run : box27686_19_gram460_left.bind (run row27686Orientation.signs 47 0x529696a5a693956296819671a621632186b996b861a595739671a621862192a0a94061a59873827391738173a051a621974061a587a392a38793a983a27321735073a65376536352a34140313270974063205273a3715371437170313270) = box27686_19_gram461_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x529696a5a693956296819671a621632186b996b861a595739671a621862192a0a94061a59873827391738173a051a621974061a587a392a38793a983a27321735073a65376536352a34140313270974063205273a3715371437170313270 box27686_19_gram461_run0_eq (box27686_19_gram461_run32_eq)

def box27686_19_gram461 : Tree 12 := .close 47 0x529696a5a693956296819671a621632186b996b861a595739671a621862192a0a94061a59873827391738173a051a621974061a587a392a38793a983a27321735073a65376536352a34140313270974063205273a3715371437170313270
private theorem box27686_19_gram461_checked : box27686_19_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram460_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram461_run (by decide +kernel)

private def box27686_19_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram460_right.bind (run row27686Orientation.signs 32 0x96737692637297627691926196b861a5967376929671a6218621632161a5987382739173817376929671a62192a0a9409740914061a597a387a392a390a38793a9839873a2732173a073a6537653635253718741a34140313270a9409740632097a387a38493a9835273a073a3716371437170313270))).map Grid.toRows)
private def box27686_19_gram462_run0 : Option (Grid 12) := box27686_19_gram462_run0Rows.map Grid.ofRows
private theorem box27686_19_gram462_run0_eq : (box27686_19_gram460_right.bind (run row27686Orientation.signs 32 0x96737692637297627691926196b861a5967376929671a6218621632161a5987382739173817376929671a62192a0a9409740914061a597a387a392a390a38793a9839873a2732173a073a6537653635253718741a34140313270a9409740632097a387a38493a9835273a073a3716371437170313270)) = box27686_19_gram462_run0 := by decide +kernel

private def box27686_19_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram462_run0.bind (run row27686Orientation.signs 27 0x96737692637297627691926196b861a5967376929671a6218621632161a5987382739173817376929671a62192a0a9409740914061a5))).map Grid.toRows)
private def box27686_19_gram462_run32 : Option (Grid 12) := box27686_19_gram462_run32Rows.map Grid.ofRows
private theorem box27686_19_gram462_run32_eq : (box27686_19_gram462_run0.bind (run row27686Orientation.signs 27 0x96737692637297627691926196b861a5967376929671a6218621632161a5987382739173817376929671a62192a0a9409740914061a5)) = box27686_19_gram462_run32 := by decide +kernel

private theorem box27686_19_gram462_run : box27686_19_gram460_right.bind (run row27686Orientation.signs 59 0x96737692637297627691926196b861a5967376929671a6218621632161a5987382739173817376929671a62192a0a9409740914061a597a387a392a390a38793a9839873a2732173a073a6537653635253718741a34140313270a9409740632097a387a38493a9835273a073a3716371437170313270) = box27686_19_gram462_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x96737692637297627691926196b861a5967376929671a6218621632161a5987382739173817376929671a62192a0a9409740914061a597a387a392a390a38793a9839873a2732173a073a6537653635253718741a34140313270a9409740632097a387a38493a9835273a073a3716371437170313270 box27686_19_gram462_run0_eq (box27686_19_gram462_run32_eq)

def box27686_19_gram462 : Tree 12 := .close 59 0x96737692637297627691926196b861a5967376929671a6218621632161a5987382739173817376929671a62192a0a9409740914061a597a387a392a390a38793a9839873a2732173a073a6537653635253718741a34140313270a9409740632097a387a38493a9835273a073a3716371437170313270
private theorem box27686_19_gram462_checked : box27686_19_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram460_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram462_run (by decide +kernel)

def box27686_19_gram460 : Tree 12 := .split 8 0xa9406052a05150315273537175a1a471 3 7 (-670740049417) box27686_19_gram461 box27686_19_gram462
private theorem box27686_19_gram460_checked : box27686_19_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram459_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram460_run box27686_19_gram460_left_eq box27686_19_gram460_right_eq box27686_19_gram461_checked box27686_19_gram462_checked

private def box27686_19_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram459_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a621a94061a5a62161a5a65363526320a675a2735273a07360525371a34175a3527387a175a1a471))).map Grid.toRows)
private def box27686_19_gram463_run0 : Option (Grid 12) := box27686_19_gram463_run0Rows.map Grid.ofRows
private theorem box27686_19_gram463_run0_eq : (box27686_19_gram459_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a621a94061a5a62161a5a65363526320a675a2735273a07360525371a34175a3527387a175a1a471)) = box27686_19_gram463_run0 := by decide +kernel

private theorem box27686_19_gram463_run : box27686_19_gram459_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a621a94061a5a62161a5a65363526320a675a2735273a07360525371a34175a3527387a175a1a471) = box27686_19_gram463_run0 :=
  box27686_19_gram463_run0_eq

private def box27686_19_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram463_run0 0 0 3 7 (-670740049417) false).map Grid.toRows)
private def box27686_19_gram463_left : Option (Grid 12) := box27686_19_gram463_leftRows.map Grid.ofRows
private theorem box27686_19_gram463_left_eq : splitChild? row27686Orientation.signs box27686_19_gram463_run0 0 0 3 7 (-670740049417) false = box27686_19_gram463_left := by decide +kernel

private def box27686_19_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram463_run0 0 0 3 7 (-670740049417) true).map Grid.toRows)
private def box27686_19_gram463_right : Option (Grid 12) := box27686_19_gram463_rightRows.map Grid.ofRows
private theorem box27686_19_gram463_right_eq : splitChild? row27686Orientation.signs box27686_19_gram463_run0 0 0 3 7 (-670740049417) true = box27686_19_gram463_right := by decide +kernel

private def box27686_19_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram463_left.bind (run row27686Orientation.signs 32 0x5493956296529261962192a0a9409140961096b895b661a592a390a39873b5739573917360529671a0515031a6218621a9409740b39861a5b79487a390a3b78397839873a27382735273917381732173507376a254715371a3414031a6213270a940974061a5a67587a375a3a2732173a073a37143717031a6213270))).map Grid.toRows)
private def box27686_19_gram464_run0 : Option (Grid 12) := box27686_19_gram464_run0Rows.map Grid.ofRows
private theorem box27686_19_gram464_run0_eq : (box27686_19_gram463_left.bind (run row27686Orientation.signs 32 0x5493956296529261962192a0a9409140961096b895b661a592a390a39873b5739573917360529671a0515031a6218621a9409740b39861a5b79487a390a3b78397839873a27382735273917381732173507376a254715371a3414031a6213270a940974061a5a67587a375a3a2732173a073a37143717031a6213270)) = box27686_19_gram464_run0 := by decide +kernel

private def box27686_19_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram464_run0.bind (run row27686Orientation.signs 30 0x5493956296529261962192a0a9409140961096b895b661a592a390a39873b5739573917360529671a0515031a6218621a9409740b39861a5b79487a3))).map Grid.toRows)
private def box27686_19_gram464_run32 : Option (Grid 12) := box27686_19_gram464_run32Rows.map Grid.ofRows
private theorem box27686_19_gram464_run32_eq : (box27686_19_gram464_run0.bind (run row27686Orientation.signs 30 0x5493956296529261962192a0a9409140961096b895b661a592a390a39873b5739573917360529671a0515031a6218621a9409740b39861a5b79487a3)) = box27686_19_gram464_run32 := by decide +kernel

private theorem box27686_19_gram464_run : box27686_19_gram463_left.bind (run row27686Orientation.signs 62 0x5493956296529261962192a0a9409140961096b895b661a592a390a39873b5739573917360529671a0515031a6218621a9409740b39861a5b79487a390a3b78397839873a27382735273917381732173507376a254715371a3414031a6213270a940974061a5a67587a375a3a2732173a073a37143717031a6213270) = box27686_19_gram464_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x5493956296529261962192a0a9409140961096b895b661a592a390a39873b5739573917360529671a0515031a6218621a9409740b39861a5b79487a390a3b78397839873a27382735273917381732173507376a254715371a3414031a6213270a940974061a5a67587a375a3a2732173a073a37143717031a6213270 box27686_19_gram464_run0_eq (box27686_19_gram464_run32_eq)

def box27686_19_gram464 : Tree 12 := .close 62 0x5493956296529261962192a0a9409140961096b895b661a592a390a39873b5739573917360529671a0515031a6218621a9409740b39861a5b79487a390a3b78397839873a27382735273917381732173507376a254715371a3414031a6213270a940974061a5a67587a375a3a2732173a073a37143717031a6213270
private theorem box27686_19_gram464_checked : box27686_19_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram464_run (by decide +kernel)

private def box27686_19_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram463_right.bind (run row27686Orientation.signs 32 0x869196719861976196218621762192a086b996b861a592a3978398739173817376a29671a62186219740914061a587a390a3879397839873a27382738173217376a282a1a3414031a6213270a940974061a5a67587a375a390a3a2732173a073914343717031a6213270))).map Grid.toRows)
private def box27686_19_gram465_run0 : Option (Grid 12) := box27686_19_gram465_run0Rows.map Grid.ofRows
private theorem box27686_19_gram465_run0_eq : (box27686_19_gram463_right.bind (run row27686Orientation.signs 32 0x869196719861976196218621762192a086b996b861a592a3978398739173817376a29671a62186219740914061a587a390a3879397839873a27382738173217376a282a1a3414031a6213270a940974061a5a67587a375a390a3a2732173a073914343717031a6213270)) = box27686_19_gram465_run0 := by decide +kernel

private def box27686_19_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram465_run0.bind (run row27686Orientation.signs 21 0x869196719861976196218621762192a086b996b861a592a3978398739173817376a29671a62186219740))).map Grid.toRows)
private def box27686_19_gram465_run32 : Option (Grid 12) := box27686_19_gram465_run32Rows.map Grid.ofRows
private theorem box27686_19_gram465_run32_eq : (box27686_19_gram465_run0.bind (run row27686Orientation.signs 21 0x869196719861976196218621762192a086b996b861a592a3978398739173817376a29671a62186219740)) = box27686_19_gram465_run32 := by decide +kernel

private theorem box27686_19_gram465_run : box27686_19_gram463_right.bind (run row27686Orientation.signs 53 0x869196719861976196218621762192a086b996b861a592a3978398739173817376a29671a62186219740914061a587a390a3879397839873a27382738173217376a282a1a3414031a6213270a940974061a5a67587a375a390a3a2732173a073914343717031a6213270) = box27686_19_gram465_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x869196719861976196218621762192a086b996b861a592a3978398739173817376a29671a62186219740914061a587a390a3879397839873a27382738173217376a282a1a3414031a6213270a940974061a5a67587a375a390a3a2732173a073914343717031a6213270 box27686_19_gram465_run0_eq (box27686_19_gram465_run32_eq)

def box27686_19_gram465 : Tree 12 := .close 53 0x869196719861976196218621762192a086b996b861a592a3978398739173817376a29671a62186219740914061a587a390a3879397839873a27382738173217376a282a1a3414031a6213270a940974061a5a67587a375a390a3a2732173a073914343717031a6213270
private theorem box27686_19_gram465_checked : box27686_19_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram463_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram465_run (by decide +kernel)

def box27686_19_gram463 : Tree 12 := .split 27 0x61a5a62161a5a62161a5a62161a5a621a94061a5a62161a5a65363526320a675a2735273a07360525371a34175a3527387a175a1a471 3 7 (-670740049417) box27686_19_gram464 box27686_19_gram465
private theorem box27686_19_gram463_checked : box27686_19_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram459_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram463_run box27686_19_gram463_left_eq box27686_19_gram463_right_eq box27686_19_gram464_checked box27686_19_gram465_checked

def box27686_19_gram459 : Tree 12 := .split 21 0x5031984084932173807384715371973140313270981087a375a384738073914387a175a1a37143717031 1 10 (150100704149380) box27686_19_gram460 box27686_19_gram463
private theorem box27686_19_gram459_checked : box27686_19_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram451_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram459_run box27686_19_gram459_left_eq box27686_19_gram459_right_eq box27686_19_gram460_checked box27686_19_gram463_checked

def box27686_19_gram451 : Tree 12 := .split 4 0x87a3a34191434371 1 7 (-104195473702613) box27686_19_gram452 box27686_19_gram459
theorem box27686_19_gram451_checked : box27686_19_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram450_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram451_run box27686_19_gram451_left_eq box27686_19_gram451_right_eq box27686_19_gram452_checked box27686_19_gram459_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
