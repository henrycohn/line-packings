module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram474_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_20_gram475_run0 : Option (Grid 12) := box27686_20_gram475_run0Rows.map Grid.ofRows
private theorem box27686_20_gram475_run0_eq : (box27686_20_gram474_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_20_gram475_run0 := by decide +kernel

private theorem box27686_20_gram475_run : box27686_20_gram474_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_20_gram475_run0 :=
  box27686_20_gram475_run0_eq

private def box27686_20_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram475_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram475_left : Option (Grid 12) := box27686_20_gram475_leftRows.map Grid.ofRows
private theorem box27686_20_gram475_left_eq : splitChild? row27686Orientation.signs box27686_20_gram475_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram475_left := by decide +kernel

private def box27686_20_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram475_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram475_right : Option (Grid 12) := box27686_20_gram475_rightRows.map Grid.ofRows
private theorem box27686_20_gram475_right_eq : splitChild? row27686Orientation.signs box27686_20_gram475_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram475_right := by decide +kernel

private def box27686_20_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram475_left.bind (run row27686Orientation.signs 17 0x8793984097408471879384939073807398714031974087a39143a371437197417031))).map Grid.toRows)
private def box27686_20_gram476_run0 : Option (Grid 12) := box27686_20_gram476_run0Rows.map Grid.ofRows
private theorem box27686_20_gram476_run0_eq : (box27686_20_gram475_left.bind (run row27686Orientation.signs 17 0x8793984097408471879384939073807398714031974087a39143a371437197417031)) = box27686_20_gram476_run0 := by decide +kernel

private theorem box27686_20_gram476_run : box27686_20_gram475_left.bind (run row27686Orientation.signs 17 0x8793984097408471879384939073807398714031974087a39143a371437197417031) = box27686_20_gram476_run0 :=
  box27686_20_gram476_run0_eq

private def box27686_20_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram476_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram476_left : Option (Grid 12) := box27686_20_gram476_leftRows.map Grid.ofRows
private theorem box27686_20_gram476_left_eq : splitChild? row27686Orientation.signs box27686_20_gram476_run0 0 0 1 10 (150397822255976) false = box27686_20_gram476_left := by decide +kernel

private def box27686_20_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram476_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram476_right : Option (Grid 12) := box27686_20_gram476_rightRows.map Grid.ofRows
private theorem box27686_20_gram476_right_eq : splitChild? row27686Orientation.signs box27686_20_gram476_run0 0 0 1 10 (150397822255976) true = box27686_20_gram476_right := by decide +kernel

private def box27686_20_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram476_left.bind (run row27686Orientation.signs 12 0xa940b3989873a051503187a350735371a34175a1a471a371))).map Grid.toRows)
private def box27686_20_gram477_run0 : Option (Grid 12) := box27686_20_gram477_run0Rows.map Grid.ofRows
private theorem box27686_20_gram477_run0_eq : (box27686_20_gram476_left.bind (run row27686Orientation.signs 12 0xa940b3989873a051503187a350735371a34175a1a471a371)) = box27686_20_gram477_run0 := by decide +kernel

private theorem box27686_20_gram477_run : box27686_20_gram476_left.bind (run row27686Orientation.signs 12 0xa940b3989873a051503187a350735371a34175a1a471a371) = box27686_20_gram477_run0 :=
  box27686_20_gram477_run0_eq

private def box27686_20_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram477_run0 0 0 3 7 (-232807159320) false).map Grid.toRows)
private def box27686_20_gram477_left : Option (Grid 12) := box27686_20_gram477_leftRows.map Grid.ofRows
private theorem box27686_20_gram477_left_eq : splitChild? row27686Orientation.signs box27686_20_gram477_run0 0 0 3 7 (-232807159320) false = box27686_20_gram477_left := by decide +kernel

private def box27686_20_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram477_run0 0 0 3 7 (-232807159320) true).map Grid.toRows)
private def box27686_20_gram477_right : Option (Grid 12) := box27686_20_gram477_rightRows.map Grid.ofRows
private theorem box27686_20_gram477_right_eq : splitChild? row27686Orientation.signs box27686_20_gram477_run0 0 0 3 7 (-232807159320) true = box27686_20_gram477_right := by decide +kernel

private def box27686_20_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram477_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573b562b732b3a9b7a852b6b265b2a3b573ba32a940b3a9b398b265a983b7839873b573a2735273a34140313270a9409740b398b79497a387a390a38793a983b7839873a073a371537143717031))).map Grid.toRows)
private def box27686_20_gram478_run0 : Option (Grid 12) := box27686_20_gram478_run0Rows.map Grid.ofRows
private theorem box27686_20_gram478_run0_eq : (box27686_20_gram477_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573b562b732b3a9b7a852b6b265b2a3b573ba32a940b3a9b398b265a983b7839873b573a2735273a34140313270a9409740b398b79497a387a390a38793a983b7839873a073a371537143717031)) = box27686_20_gram478_run0 := by decide +kernel

private def box27686_20_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram478_run0.bind (run row27686Orientation.signs 10 0x32b5b265b2a3b573b562b732b3a9b7a852b6b265))).map Grid.toRows)
private def box27686_20_gram478_run32 : Option (Grid 12) := box27686_20_gram478_run32Rows.map Grid.ofRows
private theorem box27686_20_gram478_run32_eq : (box27686_20_gram478_run0.bind (run row27686Orientation.signs 10 0x32b5b265b2a3b573b562b732b3a9b7a852b6b265)) = box27686_20_gram478_run32 := by decide +kernel

private theorem box27686_20_gram478_run : box27686_20_gram477_left.bind (run row27686Orientation.signs 42 0x32b5b265b2a3b573b562b732b3a9b7a852b6b265b2a3b573ba32a940b3a9b398b265a983b7839873b573a2735273a34140313270a9409740b398b79497a387a390a38793a983b7839873a073a371537143717031) = box27686_20_gram478_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x32b5b265b2a3b573b562b732b3a9b7a852b6b265b2a3b573ba32a940b3a9b398b265a983b7839873b573a2735273a34140313270a9409740b398b79497a387a390a38793a983b7839873a073a371537143717031 box27686_20_gram478_run0_eq (box27686_20_gram478_run32_eq)

def box27686_20_gram478 : Tree 12 := .close 42 0x32b5b265b2a3b573b562b732b3a9b7a852b6b265b2a3b573ba32a940b3a9b398b265a983b7839873b573a2735273a34140313270a9409740b398b79497a387a390a38793a983b7839873a073a371537143717031
private theorem box27686_20_gram478_checked : box27686_20_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram477_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram478_run (by decide +kernel)

private def box27686_20_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram477_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573b792ba3292a09740b3a9b398b265b79497a392a3a9839873b573a2735273a341503140313270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031))).map Grid.toRows)
private def box27686_20_gram479_run0 : Option (Grid 12) := box27686_20_gram479_run0Rows.map Grid.ofRows
private theorem box27686_20_gram479_run0_eq : (box27686_20_gram477_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573b792ba3292a09740b3a9b398b265b79497a392a3a9839873b573a2735273a341503140313270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031)) = box27686_20_gram479_run0 := by decide +kernel

private def box27686_20_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram479_run0.bind (run row27686Orientation.signs 7 0x7052753252b6b2a3b573b792ba32))).map Grid.toRows)
private def box27686_20_gram479_run32 : Option (Grid 12) := box27686_20_gram479_run32Rows.map Grid.ofRows
private theorem box27686_20_gram479_run32_eq : (box27686_20_gram479_run0.bind (run row27686Orientation.signs 7 0x7052753252b6b2a3b573b792ba32)) = box27686_20_gram479_run32 := by decide +kernel

private theorem box27686_20_gram479_run : box27686_20_gram477_right.bind (run row27686Orientation.signs 39 0x7052753252b6b2a3b573b792ba3292a09740b3a9b398b265b79497a392a3a9839873b573a2735273a341503140313270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031) = box27686_20_gram479_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x7052753252b6b2a3b573b792ba3292a09740b3a9b398b265b79497a392a3a9839873b573a2735273a341503140313270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031 box27686_20_gram479_run0_eq (box27686_20_gram479_run32_eq)

def box27686_20_gram479 : Tree 12 := .close 39 0x7052753252b6b2a3b573b792ba3292a09740b3a9b398b265b79497a392a3a9839873b573a2735273a341503140313270a9409740b398b79497a387a390a3a983b7839873a073a371537143717031
private theorem box27686_20_gram479_checked : box27686_20_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram477_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram479_run (by decide +kernel)

def box27686_20_gram477 : Tree 12 := .split 12 0xa940b3989873a051503187a350735371a34175a1a471a371 3 7 (-232807159320) box27686_20_gram478 box27686_20_gram479
private theorem box27686_20_gram477_checked : box27686_20_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram476_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram477_run box27686_20_gram477_left_eq box27686_20_gram477_right_eq box27686_20_gram478_checked box27686_20_gram479_checked

private def box27686_20_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram476_right.bind (run row27686Orientation.signs 6 0xb39887a39873a34175a1a471))).map Grid.toRows)
private def box27686_20_gram480_run0 : Option (Grid 12) := box27686_20_gram480_run0Rows.map Grid.ofRows
private theorem box27686_20_gram480_run0_eq : (box27686_20_gram476_right.bind (run row27686Orientation.signs 6 0xb39887a39873a34175a1a471)) = box27686_20_gram480_run0 := by decide +kernel

private theorem box27686_20_gram480_run : box27686_20_gram476_right.bind (run row27686Orientation.signs 6 0xb39887a39873a34175a1a471) = box27686_20_gram480_run0 :=
  box27686_20_gram480_run0_eq

private def box27686_20_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram480_run0 0 0 3 7 (-232807159320) false).map Grid.toRows)
private def box27686_20_gram480_left : Option (Grid 12) := box27686_20_gram480_leftRows.map Grid.ofRows
private theorem box27686_20_gram480_left_eq : splitChild? row27686Orientation.signs box27686_20_gram480_run0 0 0 3 7 (-232807159320) false = box27686_20_gram480_left := by decide +kernel

private def box27686_20_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram480_run0 0 0 3 7 (-232807159320) true).map Grid.toRows)
private def box27686_20_gram480_right : Option (Grid 12) := box27686_20_gram480_rightRows.map Grid.ofRows
private theorem box27686_20_gram480_right_eq : splitChild? row27686Orientation.signs box27686_20_gram480_run0 0 0 3 7 (-232807159320) true = box27686_20_gram480_right := by decide +kernel

private def box27686_20_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram480_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b398b2658793ba83b7839873b5739740b398b79487a3b78397839873a273527390735371a34140313270974087a375a38793537143717031))).map Grid.toRows)
private def box27686_20_gram481_run0 : Option (Grid 12) := box27686_20_gram481_run0Rows.map Grid.ofRows
private theorem box27686_20_gram481_run0_eq : (box27686_20_gram480_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b398b2658793ba83b7839873b5739740b398b79487a3b78397839873a273527390735371a34140313270974087a375a38793537143717031)) = box27686_20_gram481_run0 := by decide +kernel

private def box27686_20_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram481_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3))).map Grid.toRows)
private def box27686_20_gram481_run32 : Option (Grid 12) := box27686_20_gram481_run32Rows.map Grid.ofRows
private theorem box27686_20_gram481_run32_eq : (box27686_20_gram481_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3)) = box27686_20_gram481_run32 := by decide +kernel

private theorem box27686_20_gram481_run : box27686_20_gram480_left.bind (run row27686Orientation.signs 34 0x52b6b2a3b573ba32b732b7a8b398b2658793ba83b7839873b5739740b398b79487a3b78397839873a273527390735371a34140313270974087a375a38793537143717031) = box27686_20_gram481_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b2a3b573ba32b732b7a8b398b2658793ba83b7839873b5739740b398b79487a3b78397839873a273527390735371a34140313270974087a375a38793537143717031 box27686_20_gram481_run0_eq (box27686_20_gram481_run32_eq)

def box27686_20_gram481 : Tree 12 := .close 34 0x52b6b2a3b573ba32b732b7a8b398b2658793ba83b7839873b5739740b398b79487a3b78397839873a273527390735371a34140313270974087a375a38793537143717031
private theorem box27686_20_gram481_checked : box27686_20_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram480_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram481_run (by decide +kernel)

private def box27686_20_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram480_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b732ba81b781b7a8b398b198b2658793b1939873b57391738173ba329740b398b265b79487a38793b78397839873b573a27352739073a341403132709740b398b79487a375a38793b78397839873537143717031))).map Grid.toRows)
private def box27686_20_gram482_run0 : Option (Grid 12) := box27686_20_gram482_run0Rows.map Grid.ofRows
private theorem box27686_20_gram482_run0_eq : (box27686_20_gram480_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b732ba81b781b7a8b398b198b2658793b1939873b57391738173ba329740b398b265b79487a38793b78397839873b573a27352739073a341403132709740b398b79487a375a38793b78397839873537143717031)) = box27686_20_gram482_run0 := by decide +kernel

private def box27686_20_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram482_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573b732ba81b781b7a8b398b198b2658793b1939873))).map Grid.toRows)
private def box27686_20_gram482_run32 : Option (Grid 12) := box27686_20_gram482_run32Rows.map Grid.ofRows
private theorem box27686_20_gram482_run32_eq : (box27686_20_gram482_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573b732ba81b781b7a8b398b198b2658793b1939873)) = box27686_20_gram482_run32 := by decide +kernel

private theorem box27686_20_gram482_run : box27686_20_gram480_right.bind (run row27686Orientation.signs 45 0x52b6b2a3b573b732ba81b781b7a8b398b198b2658793b1939873b57391738173ba329740b398b265b79487a38793b78397839873b573a27352739073a341403132709740b398b79487a375a38793b78397839873537143717031) = box27686_20_gram482_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573b732ba81b781b7a8b398b198b2658793b1939873b57391738173ba329740b398b265b79487a38793b78397839873b573a27352739073a341403132709740b398b79487a375a38793b78397839873537143717031 box27686_20_gram482_run0_eq (box27686_20_gram482_run32_eq)

def box27686_20_gram482 : Tree 12 := .close 45 0x52b6b2a3b573b732ba81b781b7a8b398b198b2658793b1939873b57391738173ba329740b398b265b79487a38793b78397839873b573a27352739073a341403132709740b398b79487a375a38793b78397839873537143717031
private theorem box27686_20_gram482_checked : box27686_20_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram480_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram482_run (by decide +kernel)

def box27686_20_gram480 : Tree 12 := .split 6 0xb39887a39873a34175a1a471 3 7 (-232807159320) box27686_20_gram481 box27686_20_gram482
private theorem box27686_20_gram480_checked : box27686_20_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram480_run box27686_20_gram480_left_eq box27686_20_gram480_right_eq box27686_20_gram481_checked box27686_20_gram482_checked

def box27686_20_gram476 : Tree 12 := .split 17 0x8793984097408471879384939073807398714031974087a39143a371437197417031 1 10 (150397822255976) box27686_20_gram477 box27686_20_gram480
private theorem box27686_20_gram476_checked : box27686_20_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram475_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram476_run box27686_20_gram476_left_eq box27686_20_gram476_right_eq box27686_20_gram477_checked box27686_20_gram480_checked

private def box27686_20_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram475_right.bind (run row27686Orientation.signs 17 0x9840849398108073847197314031327084a787a3914387a1a471a371637143717031))).map Grid.toRows)
private def box27686_20_gram483_run0 : Option (Grid 12) := box27686_20_gram483_run0Rows.map Grid.ofRows
private theorem box27686_20_gram483_run0_eq : (box27686_20_gram475_right.bind (run row27686Orientation.signs 17 0x9840849398108073847197314031327084a787a3914387a1a471a371637143717031)) = box27686_20_gram483_run0 := by decide +kernel

private theorem box27686_20_gram483_run : box27686_20_gram475_right.bind (run row27686Orientation.signs 17 0x9840849398108073847197314031327084a787a3914387a1a471a371637143717031) = box27686_20_gram483_run0 :=
  box27686_20_gram483_run0_eq

private def box27686_20_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram483_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram483_left : Option (Grid 12) := box27686_20_gram483_leftRows.map Grid.ofRows
private theorem box27686_20_gram483_left_eq : splitChild? row27686Orientation.signs box27686_20_gram483_run0 0 0 1 10 (150397822255976) false = box27686_20_gram483_left := by decide +kernel

private def box27686_20_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram483_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram483_right : Option (Grid 12) := box27686_20_gram483_rightRows.map Grid.ofRows
private theorem box27686_20_gram483_right_eq : splitChild? row27686Orientation.signs box27686_20_gram483_run0 0 0 1 10 (150397822255976) true = box27686_20_gram483_right := by decide +kernel

private def box27686_20_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram483_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_20_gram484_run0 : Option (Grid 12) := box27686_20_gram484_run0Rows.map Grid.ofRows
private theorem box27686_20_gram484_run0_eq : (box27686_20_gram483_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_20_gram484_run0 := by decide +kernel

private theorem box27686_20_gram484_run : box27686_20_gram483_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_20_gram484_run0 :=
  box27686_20_gram484_run0_eq

private def box27686_20_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram484_run0 0 0 3 7 (-232807159320) false).map Grid.toRows)
private def box27686_20_gram484_left : Option (Grid 12) := box27686_20_gram484_leftRows.map Grid.ofRows
private theorem box27686_20_gram484_left_eq : splitChild? row27686Orientation.signs box27686_20_gram484_run0 0 0 3 7 (-232807159320) false = box27686_20_gram484_left := by decide +kernel

private def box27686_20_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram484_run0 0 0 3 7 (-232807159320) true).map Grid.toRows)
private def box27686_20_gram484_right : Option (Grid 12) := box27686_20_gram484_rightRows.map Grid.ofRows
private theorem box27686_20_gram484_right_eq : splitChild? row27686Orientation.signs box27686_20_gram484_run0 0 0 3 7 (-232807159320) true = box27686_20_gram484_right := by decide +kernel

private def box27686_20_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram484_left.bind (run row27686Orientation.signs 32 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b39861a5b79490a3879397839873a65376536352a0519740632087a3a983a27352732173507360525371a341503140313270a94075a35273a073a371537143717031))).map Grid.toRows)
private def box27686_20_gram485_run0 : Option (Grid 12) := box27686_20_gram485_run0Rows.map Grid.ofRows
private theorem box27686_20_gram485_run0_eq : (box27686_20_gram484_left.bind (run row27686Orientation.signs 32 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b39861a5b79490a3879397839873a65376536352a0519740632087a3a983a27352732173507360525371a341503140313270a94075a35273a073a371537143717031)) = box27686_20_gram485_run0 := by decide +kernel

private def box27686_20_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram485_run0.bind (run row27686Orientation.signs 32 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b398))).map Grid.toRows)
private def box27686_20_gram485_run32 : Option (Grid 12) := box27686_20_gram485_run32Rows.map Grid.ofRows
private theorem box27686_20_gram485_run32_eq : (box27686_20_gram485_run0.bind (run row27686Orientation.signs 32 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b398)) = box27686_20_gram485_run32 := by decide +kernel

private def box27686_20_gram485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram485_run32.bind (run row27686Orientation.signs 2 0x95629652))).map Grid.toRows)
private def box27686_20_gram485_run64 : Option (Grid 12) := box27686_20_gram485_run64Rows.map Grid.ofRows
private theorem box27686_20_gram485_run64_eq : (box27686_20_gram485_run32.bind (run row27686Orientation.signs 2 0x95629652)) = box27686_20_gram485_run64 := by decide +kernel

private theorem box27686_20_gram485_run : box27686_20_gram484_left.bind (run row27686Orientation.signs 66 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b39861a5b79490a3879397839873a65376536352a0519740632087a3a983a27352732173507360525371a341503140313270a94075a35273a073a371537143717031) = box27686_20_gram485_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b39861a5b79490a3879397839873a65376536352a0519740632087a3a983a27352732173507360525371a341503140313270a94075a35273a073a371537143717031 box27686_20_gram485_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b398 box27686_20_gram485_run32_eq (box27686_20_gram485_run64_eq))

def box27686_20_gram485 : Tree 12 := .close 66 0x956296529681926186b996b898b695b696a561a5a621862186b996b895b661a5b5739671a6218621b39861a5b78398739573827391738173a62192a0a94097409140b39861a5b79490a3879397839873a65376536352a0519740632087a3a983a27352732173507360525371a341503140313270a94075a35273a073a371537143717031
private theorem box27686_20_gram485_checked : box27686_20_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram485_run (by decide +kernel)

private def box27686_20_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram484_right.bind (run row27686Orientation.signs 32 0x7693967376926372976276919261962196b896a561a59671a621862161a595738273817376a2a62161a5879398739173a653635292a0a94097409140632087a392a390a3a983a2732173a0736052a341503140313270a9405273a073a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram486_run0 : Option (Grid 12) := box27686_20_gram486_run0Rows.map Grid.ofRows
private theorem box27686_20_gram486_run0_eq : (box27686_20_gram484_right.bind (run row27686Orientation.signs 32 0x7693967376926372976276919261962196b896a561a59671a621862161a595738273817376a2a62161a5879398739173a653635292a0a94097409140632087a392a390a3a983a2732173a0736052a341503140313270a9405273a073a3715371437170313270)) = box27686_20_gram486_run0 := by decide +kernel

private def box27686_20_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram486_run0.bind (run row27686Orientation.signs 19 0x7693967376926372976276919261962196b896a561a59671a621862161a595738273817376a2))).map Grid.toRows)
private def box27686_20_gram486_run32 : Option (Grid 12) := box27686_20_gram486_run32Rows.map Grid.ofRows
private theorem box27686_20_gram486_run32_eq : (box27686_20_gram486_run0.bind (run row27686Orientation.signs 19 0x7693967376926372976276919261962196b896a561a59671a621862161a595738273817376a2)) = box27686_20_gram486_run32 := by decide +kernel

private theorem box27686_20_gram486_run : box27686_20_gram484_right.bind (run row27686Orientation.signs 51 0x7693967376926372976276919261962196b896a561a59671a621862161a595738273817376a2a62161a5879398739173a653635292a0a94097409140632087a392a390a3a983a2732173a0736052a341503140313270a9405273a073a3715371437170313270) = box27686_20_gram486_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x7693967376926372976276919261962196b896a561a59671a621862161a595738273817376a2a62161a5879398739173a653635292a0a94097409140632087a392a390a3a983a2732173a0736052a341503140313270a9405273a073a3715371437170313270 box27686_20_gram486_run0_eq (box27686_20_gram486_run32_eq)

def box27686_20_gram486 : Tree 12 := .close 51 0x7693967376926372976276919261962196b896a561a59671a621862161a595738273817376a2a62161a5879398739173a653635292a0a94097409140632087a392a390a3a983a2732173a0736052a341503140313270a9405273a073a3715371437170313270
private theorem box27686_20_gram486_checked : box27686_20_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram484_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram486_run (by decide +kernel)

def box27686_20_gram484 : Tree 12 := .split 2 0x75a1a471 3 7 (-232807159320) box27686_20_gram485 box27686_20_gram486
private theorem box27686_20_gram484_checked : box27686_20_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram483_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram484_run box27686_20_gram484_left_eq box27686_20_gram484_right_eq box27686_20_gram485_checked box27686_20_gram486_checked

private def box27686_20_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram483_right.bind (run row27686Orientation.signs 13 0x6320527360525371503175a35273537175a387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram487_run0 : Option (Grid 12) := box27686_20_gram487_run0Rows.map Grid.ofRows
private theorem box27686_20_gram487_run0_eq : (box27686_20_gram483_right.bind (run row27686Orientation.signs 13 0x6320527360525371503175a35273537175a387a175a1a471a371)) = box27686_20_gram487_run0 := by decide +kernel

private theorem box27686_20_gram487_run : box27686_20_gram483_right.bind (run row27686Orientation.signs 13 0x6320527360525371503175a35273537175a387a175a1a471a371) = box27686_20_gram487_run0 :=
  box27686_20_gram487_run0_eq

private def box27686_20_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram487_run0 0 0 3 7 (-232807159320) false).map Grid.toRows)
private def box27686_20_gram487_left : Option (Grid 12) := box27686_20_gram487_leftRows.map Grid.ofRows
private theorem box27686_20_gram487_left_eq : splitChild? row27686Orientation.signs box27686_20_gram487_run0 0 0 3 7 (-232807159320) false = box27686_20_gram487_left := by decide +kernel

private def box27686_20_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram487_run0 0 0 3 7 (-232807159320) true).map Grid.toRows)
private def box27686_20_gram487_right : Option (Grid 12) := box27686_20_gram487_rightRows.map Grid.ofRows
private theorem box27686_20_gram487_right_eq : splitChild? row27686Orientation.signs box27686_20_gram487_run0 0 0 3 7 (-232807159320) true = box27686_20_gram487_right := by decide +kernel

private def box27686_20_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram487_left.bind (run row27686Orientation.signs 32 0x92659673975376929562769196716321914096b861a592a39783987376a2a621862192a0a940974061a587a390a39573a273827352739173817321735371a051a3414031a6213270a940974061a5a67587a375a3a2732173a0735073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram488_run0 : Option (Grid 12) := box27686_20_gram488_run0Rows.map Grid.ofRows
private theorem box27686_20_gram488_run0_eq : (box27686_20_gram487_left.bind (run row27686Orientation.signs 32 0x92659673975376929562769196716321914096b861a592a39783987376a2a621862192a0a940974061a587a390a39573a273827352739173817321735371a051a3414031a6213270a940974061a5a67587a375a3a2732173a0735073a6536352a3715371437170313270)) = box27686_20_gram488_run0 := by decide +kernel

private def box27686_20_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram488_run0.bind (run row27686Orientation.signs 21 0x92659673975376929562769196716321914096b861a592a39783987376a2a621862192a0a940974061a5))).map Grid.toRows)
private def box27686_20_gram488_run32 : Option (Grid 12) := box27686_20_gram488_run32Rows.map Grid.ofRows
private theorem box27686_20_gram488_run32_eq : (box27686_20_gram488_run0.bind (run row27686Orientation.signs 21 0x92659673975376929562769196716321914096b861a592a39783987376a2a621862192a0a940974061a5)) = box27686_20_gram488_run32 := by decide +kernel

private theorem box27686_20_gram488_run : box27686_20_gram487_left.bind (run row27686Orientation.signs 53 0x92659673975376929562769196716321914096b861a592a39783987376a2a621862192a0a940974061a587a390a39573a273827352739173817321735371a051a3414031a6213270a940974061a5a67587a375a3a2732173a0735073a6536352a3715371437170313270) = box27686_20_gram488_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x92659673975376929562769196716321914096b861a592a39783987376a2a621862192a0a940974061a587a390a39573a273827352739173817321735371a051a3414031a6213270a940974061a5a67587a375a3a2732173a0735073a6536352a3715371437170313270 box27686_20_gram488_run0_eq (box27686_20_gram488_run32_eq)

def box27686_20_gram488 : Tree 12 := .close 53 0x92659673975376929562769196716321914096b861a592a39783987376a2a621862192a0a940974061a587a390a39573a273827352739173817321735371a051a3414031a6213270a940974061a5a67587a375a3a2732173a0735073a6536352a3715371437170313270
private theorem box27686_20_gram488_checked : box27686_20_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram488_run (by decide +kernel)

private def box27686_20_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram487_right.bind (run row27686Orientation.signs 32 0x76939673769263729762769196719740914096b861a592a390a39873917376a2a621862192a0a940974061a587a3a273827381732173a3414031a621327061a5a67587a3a2732173a073a65363525371437170313270))).map Grid.toRows)
private def box27686_20_gram489_run0 : Option (Grid 12) := box27686_20_gram489_run0Rows.map Grid.ofRows
private theorem box27686_20_gram489_run0_eq : (box27686_20_gram487_right.bind (run row27686Orientation.signs 32 0x76939673769263729762769196719740914096b861a592a390a39873917376a2a621862192a0a940974061a587a3a273827381732173a3414031a621327061a5a67587a3a2732173a073a65363525371437170313270)) = box27686_20_gram489_run0 := by decide +kernel

private def box27686_20_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram489_run0.bind (run row27686Orientation.signs 11 0x76939673769263729762769196719740914096b861a5))).map Grid.toRows)
private def box27686_20_gram489_run32 : Option (Grid 12) := box27686_20_gram489_run32Rows.map Grid.ofRows
private theorem box27686_20_gram489_run32_eq : (box27686_20_gram489_run0.bind (run row27686Orientation.signs 11 0x76939673769263729762769196719740914096b861a5)) = box27686_20_gram489_run32 := by decide +kernel

private theorem box27686_20_gram489_run : box27686_20_gram487_right.bind (run row27686Orientation.signs 43 0x76939673769263729762769196719740914096b861a592a390a39873917376a2a621862192a0a940974061a587a3a273827381732173a3414031a621327061a5a67587a3a2732173a073a65363525371437170313270) = box27686_20_gram489_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x76939673769263729762769196719740914096b861a592a390a39873917376a2a621862192a0a940974061a587a3a273827381732173a3414031a621327061a5a67587a3a2732173a073a65363525371437170313270 box27686_20_gram489_run0_eq (box27686_20_gram489_run32_eq)

def box27686_20_gram489 : Tree 12 := .close 43 0x76939673769263729762769196719740914096b861a592a390a39873917376a2a621862192a0a940974061a587a3a273827381732173a3414031a621327061a5a67587a3a2732173a073a65363525371437170313270
private theorem box27686_20_gram489_checked : box27686_20_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram487_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram489_run (by decide +kernel)

def box27686_20_gram487 : Tree 12 := .split 13 0x6320527360525371503175a35273537175a387a175a1a471a371 3 7 (-232807159320) box27686_20_gram488 box27686_20_gram489
private theorem box27686_20_gram487_checked : box27686_20_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram483_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram487_run box27686_20_gram487_left_eq box27686_20_gram487_right_eq box27686_20_gram488_checked box27686_20_gram489_checked

def box27686_20_gram483 : Tree 12 := .split 17 0x9840849398108073847197314031327084a787a3914387a1a471a371637143717031 1 10 (150397822255976) box27686_20_gram484 box27686_20_gram487
private theorem box27686_20_gram483_checked : box27686_20_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram475_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram483_run box27686_20_gram483_left_eq box27686_20_gram483_right_eq box27686_20_gram484_checked box27686_20_gram487_checked

def box27686_20_gram475 : Tree 12 := .split 2 0x91434371 1 7 (-104582511931713) box27686_20_gram476 box27686_20_gram483
theorem box27686_20_gram475_checked : box27686_20_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram474_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram475_run box27686_20_gram475_left_eq box27686_20_gram475_right_eq box27686_20_gram476_checked box27686_20_gram483_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
