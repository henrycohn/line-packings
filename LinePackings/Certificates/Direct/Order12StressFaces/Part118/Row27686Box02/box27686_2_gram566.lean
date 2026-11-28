module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram566_run : box27686_2_gram565_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram565_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram565_left

private def box27686_2_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram565_left 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram566_left : Option (Grid 12) := box27686_2_gram566_leftRows.map Grid.ofRows
private theorem box27686_2_gram566_left_eq : splitChild? row27686Orientation.signs box27686_2_gram565_left 0 0 1 7 (-85803722768117) false = box27686_2_gram566_left := by decide +kernel

private def box27686_2_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram565_left 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram566_right : Option (Grid 12) := box27686_2_gram566_rightRows.map Grid.ofRows
private theorem box27686_2_gram566_right_eq : splitChild? row27686Orientation.signs box27686_2_gram565_left 0 0 1 7 (-85803722768117) true = box27686_2_gram566_right := by decide +kernel

private def box27686_2_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram566_left.bind (run row27686Orientation.signs 7 0x9230a93132705073914343717031))).map Grid.toRows)
private def box27686_2_gram567_run0 : Option (Grid 12) := box27686_2_gram567_run0Rows.map Grid.ofRows
private theorem box27686_2_gram567_run0_eq : (box27686_2_gram566_left.bind (run row27686Orientation.signs 7 0x9230a93132705073914343717031)) = box27686_2_gram567_run0 := by decide +kernel

private theorem box27686_2_gram567_run : box27686_2_gram566_left.bind (run row27686Orientation.signs 7 0x9230a93132705073914343717031) = box27686_2_gram567_run0 :=
  box27686_2_gram567_run0_eq

private def box27686_2_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram567_run0 0 0 1 10 (180634374152753) false).map Grid.toRows)
private def box27686_2_gram567_left : Option (Grid 12) := box27686_2_gram567_leftRows.map Grid.ofRows
private theorem box27686_2_gram567_left_eq : splitChild? row27686Orientation.signs box27686_2_gram567_run0 0 0 1 10 (180634374152753) false = box27686_2_gram567_left := by decide +kernel

private def box27686_2_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram567_run0 0 0 1 10 (180634374152753) true).map Grid.toRows)
private def box27686_2_gram567_right : Option (Grid 12) := box27686_2_gram567_rightRows.map Grid.ofRows
private theorem box27686_2_gram567_right_eq : splitChild? row27686Orientation.signs box27686_2_gram567_run0 0 0 1 10 (180634374152753) true = box27686_2_gram567_right := by decide +kernel

private def box27686_2_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram567_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_2_gram568_run0 : Option (Grid 12) := box27686_2_gram568_run0Rows.map Grid.ofRows
private theorem box27686_2_gram568_run0_eq : (box27686_2_gram567_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_2_gram568_run0 := by decide +kernel

private theorem box27686_2_gram568_run : box27686_2_gram567_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_2_gram568_run0 :=
  box27686_2_gram568_run0_eq

private def box27686_2_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram568_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram568_left : Option (Grid 12) := box27686_2_gram568_leftRows.map Grid.ofRows
private theorem box27686_2_gram568_left_eq : splitChild? row27686Orientation.signs box27686_2_gram568_run0 0 0 3 7 (22388331805466) false = box27686_2_gram568_left := by decide +kernel

private def box27686_2_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram568_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram568_right : Option (Grid 12) := box27686_2_gram568_rightRows.map Grid.ofRows
private theorem box27686_2_gram568_right_eq : splitChild? row27686Orientation.signs box27686_2_gram568_run0 0 0 3 7 (22388331805466) true = box27686_2_gram568_right := by decide +kernel

private def box27686_2_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram568_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371))).map Grid.toRows)
private def box27686_2_gram569_run0 : Option (Grid 12) := box27686_2_gram569_run0Rows.map Grid.ofRows
private theorem box27686_2_gram569_run0_eq : (box27686_2_gram568_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371)) = box27686_2_gram569_run0 := by decide +kernel

private theorem box27686_2_gram569_run : box27686_2_gram568_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371) = box27686_2_gram569_run0 :=
  box27686_2_gram569_run0_eq

private def box27686_2_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram569_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram569_left : Option (Grid 12) := box27686_2_gram569_leftRows.map Grid.ofRows
private theorem box27686_2_gram569_left_eq : splitChild? row27686Orientation.signs box27686_2_gram569_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram569_left := by decide +kernel

private def box27686_2_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram569_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram569_right : Option (Grid 12) := box27686_2_gram569_rightRows.map Grid.ofRows
private theorem box27686_2_gram569_right_eq : splitChild? row27686Orientation.signs box27686_2_gram569_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram569_right := by decide +kernel

private def box27686_2_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram569_left.bind (run row27686Orientation.signs 32 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a3b78397839873974087a387939783a273a341403132709740981087a380739143a471a371437197417031))).map Grid.toRows)
private def box27686_2_gram570_run0 : Option (Grid 12) := box27686_2_gram570_run0Rows.map Grid.ofRows
private theorem box27686_2_gram570_run0_eq : (box27686_2_gram569_left.bind (run row27686Orientation.signs 32 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a3b78397839873974087a387939783a273a341403132709740981087a380739143a471a371437197417031)) = box27686_2_gram570_run0 := by decide +kernel

private def box27686_2_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram570_run0.bind (run row27686Orientation.signs 3 0xb265b573b253))).map Grid.toRows)
private def box27686_2_gram570_run32 : Option (Grid 12) := box27686_2_gram570_run32Rows.map Grid.ofRows
private theorem box27686_2_gram570_run32_eq : (box27686_2_gram570_run0.bind (run row27686Orientation.signs 3 0xb265b573b253)) = box27686_2_gram570_run32 := by decide +kernel

private theorem box27686_2_gram570_run : box27686_2_gram569_left.bind (run row27686Orientation.signs 35 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a3b78397839873974087a387939783a273a341403132709740981087a380739143a471a371437197417031) = box27686_2_gram570_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a3b78397839873974087a387939783a273a341403132709740981087a380739143a471a371437197417031 box27686_2_gram570_run0_eq (box27686_2_gram570_run32_eq)

def box27686_2_gram570 : Tree 12 := .close 35 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a3b78397839873974087a387939783a273a341403132709740981087a380739143a471a371437197417031
private theorem box27686_2_gram570_checked : box27686_2_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram569_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram570_run (by decide +kernel)

private def box27686_2_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram569_right.bind (run row27686Orientation.signs 32 0x7693967376929672637297627691967196b861a592a3a651a621862192a0a94061a5827376a2a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173a07380736372809184715371a34197314031327084a775a38493914387a1a471a371637143717031))).map Grid.toRows)
private def box27686_2_gram571_run0 : Option (Grid 12) := box27686_2_gram571_run0Rows.map Grid.ofRows
private theorem box27686_2_gram571_run0_eq : (box27686_2_gram569_right.bind (run row27686Orientation.signs 32 0x7693967376929672637297627691967196b861a592a3a651a621862192a0a94061a5827376a2a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173a07380736372809184715371a34197314031327084a775a38493914387a1a471a371637143717031)) = box27686_2_gram571_run0 := by decide +kernel

private def box27686_2_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram571_run0.bind (run row27686Orientation.signs 24 0x7693967376929672637297627691967196b861a592a3a651a621862192a0a94061a5827376a2a0515031a62161a5a675))).map Grid.toRows)
private def box27686_2_gram571_run32 : Option (Grid 12) := box27686_2_gram571_run32Rows.map Grid.ofRows
private theorem box27686_2_gram571_run32_eq : (box27686_2_gram571_run0.bind (run row27686Orientation.signs 24 0x7693967376929672637297627691967196b861a592a3a651a621862192a0a94061a5827376a2a0515031a62161a5a675)) = box27686_2_gram571_run32 := by decide +kernel

private theorem box27686_2_gram571_run : box27686_2_gram569_right.bind (run row27686Orientation.signs 56 0x7693967376929672637297627691967196b861a592a3a651a621862192a0a94061a5827376a2a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173a07380736372809184715371a34197314031327084a775a38493914387a1a471a371637143717031) = box27686_2_gram571_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7693967376929672637297627691967196b861a592a3a651a621862192a0a94061a5827376a2a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173a07380736372809184715371a34197314031327084a775a38493914387a1a471a371637143717031 box27686_2_gram571_run0_eq (box27686_2_gram571_run32_eq)

def box27686_2_gram571 : Tree 12 := .close 56 0x7693967376929672637297627691967196b861a592a3a651a621862192a0a94061a5827376a2a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173a07380736372809184715371a34197314031327084a775a38493914387a1a471a371637143717031
private theorem box27686_2_gram571_checked : box27686_2_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram569_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram571_run (by decide +kernel)

def box27686_2_gram569 : Tree 12 := .split 4 0x87a3a34140314371 1 7 (-97657554191197) box27686_2_gram570 box27686_2_gram571
private theorem box27686_2_gram569_checked : box27686_2_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram568_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram569_run box27686_2_gram569_left_eq box27686_2_gram569_right_eq box27686_2_gram570_checked box27686_2_gram571_checked

private def box27686_2_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram568_right.bind (run row27686Orientation.signs 7 0x97a387a3a3414031a940a0734371))).map Grid.toRows)
private def box27686_2_gram572_run0 : Option (Grid 12) := box27686_2_gram572_run0Rows.map Grid.ofRows
private theorem box27686_2_gram572_run0_eq : (box27686_2_gram568_right.bind (run row27686Orientation.signs 7 0x97a387a3a3414031a940a0734371)) = box27686_2_gram572_run0 := by decide +kernel

private theorem box27686_2_gram572_run : box27686_2_gram568_right.bind (run row27686Orientation.signs 7 0x97a387a3a3414031a940a0734371) = box27686_2_gram572_run0 :=
  box27686_2_gram572_run0_eq

private def box27686_2_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram572_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram572_left : Option (Grid 12) := box27686_2_gram572_leftRows.map Grid.ofRows
private theorem box27686_2_gram572_left_eq : splitChild? row27686Orientation.signs box27686_2_gram572_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram572_left := by decide +kernel

private def box27686_2_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram572_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram572_right : Option (Grid 12) := box27686_2_gram572_rightRows.map Grid.ofRows
private theorem box27686_2_gram572_right_eq : splitChild? row27686Orientation.signs box27686_2_gram572_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram572_right := by decide +kernel

private def box27686_2_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram572_left.bind (run row27686Orientation.signs 32 0xa152215052b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031))).map Grid.toRows)
private def box27686_2_gram573_run0 : Option (Grid 12) := box27686_2_gram573_run0Rows.map Grid.ofRows
private theorem box27686_2_gram573_run0_eq : (box27686_2_gram572_left.bind (run row27686Orientation.signs 32 0xa152215052b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031)) = box27686_2_gram573_run0 := by decide +kernel

private theorem box27686_2_gram573_run : box27686_2_gram572_left.bind (run row27686Orientation.signs 32 0xa152215052b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031) = box27686_2_gram573_run0 :=
  box27686_2_gram573_run0_eq

def box27686_2_gram573 : Tree 12 := .close 32 0xa152215052b6b2a3b5735273b7815031b7a8b39875a38793b1938193987353719740914087a375a3a2739073a341403132709740981080739143a47143717031
private theorem box27686_2_gram573_checked : box27686_2_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram573_run (by decide +kernel)

private def box27686_2_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram572_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576a2a651a62186219740914061a5a62182a761a592a38793987382739073a65363525371a94098409740a67587a375a3a2735273217380736372809184715371a051a3414031327084a775a350739143a471a37143717031))).map Grid.toRows)
private def box27686_2_gram574_run0 : Option (Grid 12) := box27686_2_gram574_run0Rows.map Grid.ofRows
private theorem box27686_2_gram574_run0_eq : (box27686_2_gram572_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576a2a651a62186219740914061a5a62182a761a592a38793987382739073a65363525371a94098409740a67587a375a3a2735273217380736372809184715371a051a3414031327084a775a350739143a471a37143717031)) = box27686_2_gram574_run0 := by decide +kernel

private def box27686_2_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram574_run0.bind (run row27686Orientation.signs 19 0x9762769196719761762196b861a576a2a651a62186219740914061a5a62182a761a592a38793))).map Grid.toRows)
private def box27686_2_gram574_run32 : Option (Grid 12) := box27686_2_gram574_run32Rows.map Grid.ofRows
private theorem box27686_2_gram574_run32_eq : (box27686_2_gram574_run0.bind (run row27686Orientation.signs 19 0x9762769196719761762196b861a576a2a651a62186219740914061a5a62182a761a592a38793)) = box27686_2_gram574_run32 := by decide +kernel

private theorem box27686_2_gram574_run : box27686_2_gram572_right.bind (run row27686Orientation.signs 51 0x9762769196719761762196b861a576a2a651a62186219740914061a5a62182a761a592a38793987382739073a65363525371a94098409740a67587a375a3a2735273217380736372809184715371a051a3414031327084a775a350739143a471a37143717031) = box27686_2_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x9762769196719761762196b861a576a2a651a62186219740914061a5a62182a761a592a38793987382739073a65363525371a94098409740a67587a375a3a2735273217380736372809184715371a051a3414031327084a775a350739143a471a37143717031 box27686_2_gram574_run0_eq (box27686_2_gram574_run32_eq)

def box27686_2_gram574 : Tree 12 := .close 51 0x9762769196719761762196b861a576a2a651a62186219740914061a5a62182a761a592a38793987382739073a65363525371a94098409740a67587a375a3a2735273217380736372809184715371a051a3414031327084a775a350739143a471a37143717031
private theorem box27686_2_gram574_checked : box27686_2_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram572_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram574_run (by decide +kernel)

def box27686_2_gram572 : Tree 12 := .split 7 0x97a387a3a3414031a940a0734371 1 7 (-97657554191197) box27686_2_gram573 box27686_2_gram574
private theorem box27686_2_gram572_checked : box27686_2_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram572_run box27686_2_gram572_left_eq box27686_2_gram572_right_eq box27686_2_gram573_checked box27686_2_gram574_checked

def box27686_2_gram568 : Tree 12 := .split 1 0xa471 3 7 (22388331805466) box27686_2_gram569 box27686_2_gram572
private theorem box27686_2_gram568_checked : box27686_2_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram568_run box27686_2_gram568_left_eq box27686_2_gram568_right_eq box27686_2_gram569_checked box27686_2_gram572_checked

private def box27686_2_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram567_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7815371a34132a0b7a8b39875a3b193a273a13287a1ba81a03132a098409140b3a890a380a38493b193a983a273914384715371a341a031403132a0a9409840b3a843a787a375a381a371a380a3a273a4718471a341a031403184a743a787a371a380a1a471a351a051))).map Grid.toRows)
private def box27686_2_gram575_run0 : Option (Grid 12) := box27686_2_gram575_run0Rows.map Grid.ofRows
private theorem box27686_2_gram575_run0_eq : (box27686_2_gram567_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7815371a34132a0b7a8b39875a3b193a273a13287a1ba81a03132a098409140b3a890a380a38493b193a983a273914384715371a341a031403132a0a9409840b3a843a787a375a381a371a380a3a273a4718471a341a031403184a743a787a371a380a1a471a351a051)) = box27686_2_gram575_run0 := by decide +kernel

private def box27686_2_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram575_run0.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273ba81b7815371a34132a0b7a8b39875a3b193a273a13287a1ba81a03132a098409140b3a890a380a38493b193))).map Grid.toRows)
private def box27686_2_gram575_run32 : Option (Grid 12) := box27686_2_gram575_run32Rows.map Grid.ofRows
private theorem box27686_2_gram575_run32_eq : (box27686_2_gram575_run0.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273ba81b7815371a34132a0b7a8b39875a3b193a273a13287a1ba81a03132a098409140b3a890a380a38493b193)) = box27686_2_gram575_run32 := by decide +kernel

private theorem box27686_2_gram575_run : box27686_2_gram567_right.bind (run row27686Orientation.signs 59 0x52b6b2a3b573a2735273ba81b7815371a34132a0b7a8b39875a3b193a273a13287a1ba81a03132a098409140b3a890a380a38493b193a983a273914384715371a341a031403132a0a9409840b3a843a787a375a381a371a380a3a273a4718471a341a031403184a743a787a371a380a1a471a351a051) = box27686_2_gram575_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b2a3b573a2735273ba81b7815371a34132a0b7a8b39875a3b193a273a13287a1ba81a03132a098409140b3a890a380a38493b193a983a273914384715371a341a031403132a0a9409840b3a843a787a375a381a371a380a3a273a4718471a341a031403184a743a787a371a380a1a471a351a051 box27686_2_gram575_run0_eq (box27686_2_gram575_run32_eq)

def box27686_2_gram575 : Tree 12 := .close 59 0x52b6b2a3b573a2735273ba81b7815371a34132a0b7a8b39875a3b193a273a13287a1ba81a03132a098409140b3a890a380a38493b193a983a273914384715371a341a031403132a0a9409840b3a843a787a375a381a371a380a3a273a4718471a341a031403184a743a787a371a380a1a471a351a051
private theorem box27686_2_gram575_checked : box27686_2_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram567_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram575_run (by decide +kernel)

def box27686_2_gram567 : Tree 12 := .split 7 0x9230a93132705073914343717031 1 10 (180634374152753) box27686_2_gram568 box27686_2_gram575
private theorem box27686_2_gram567_checked : box27686_2_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram567_run box27686_2_gram567_left_eq box27686_2_gram567_right_eq box27686_2_gram568_checked box27686_2_gram575_checked

private def box27686_2_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram566_right.bind (run row27686Orientation.signs 20 0xa051a341504140315471923043a775a3a273a471a341a93150313270a173a072a471537143717031))).map Grid.toRows)
private def box27686_2_gram576_run0 : Option (Grid 12) := box27686_2_gram576_run0Rows.map Grid.ofRows
private theorem box27686_2_gram576_run0_eq : (box27686_2_gram566_right.bind (run row27686Orientation.signs 20 0xa051a341504140315471923043a775a3a273a471a341a93150313270a173a072a471537143717031)) = box27686_2_gram576_run0 := by decide +kernel

private theorem box27686_2_gram576_run : box27686_2_gram566_right.bind (run row27686Orientation.signs 20 0xa051a341504140315471923043a775a3a273a471a341a93150313270a173a072a471537143717031) = box27686_2_gram576_run0 :=
  box27686_2_gram576_run0_eq

private def box27686_2_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram576_run0 0 0 1 10 (177004770193067) false).map Grid.toRows)
private def box27686_2_gram576_left : Option (Grid 12) := box27686_2_gram576_leftRows.map Grid.ofRows
private theorem box27686_2_gram576_left_eq : splitChild? row27686Orientation.signs box27686_2_gram576_run0 0 0 1 10 (177004770193067) false = box27686_2_gram576_left := by decide +kernel

private def box27686_2_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram576_run0 0 0 1 10 (177004770193067) true).map Grid.toRows)
private def box27686_2_gram576_right : Option (Grid 12) := box27686_2_gram576_rightRows.map Grid.ofRows
private theorem box27686_2_gram576_right_eq : splitChild? row27686Orientation.signs box27686_2_gram576_run0 0 0 1 10 (177004770193067) true = box27686_2_gram576_right := by decide +kernel

private def box27686_2_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram576_left.bind (run row27686Orientation.signs 15 0x32a075a3a273a341a03132a043a7a341a031a27387a1a471a051a34132a0))).map Grid.toRows)
private def box27686_2_gram577_run0 : Option (Grid 12) := box27686_2_gram577_run0Rows.map Grid.ofRows
private theorem box27686_2_gram577_run0_eq : (box27686_2_gram576_left.bind (run row27686Orientation.signs 15 0x32a075a3a273a341a03132a043a7a341a031a27387a1a471a051a34132a0)) = box27686_2_gram577_run0 := by decide +kernel

private theorem box27686_2_gram577_run : box27686_2_gram576_left.bind (run row27686Orientation.signs 15 0x32a075a3a273a341a03132a043a7a341a031a27387a1a471a051a34132a0) = box27686_2_gram577_run0 :=
  box27686_2_gram577_run0_eq

private def box27686_2_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram577_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram577_left : Option (Grid 12) := box27686_2_gram577_leftRows.map Grid.ofRows
private theorem box27686_2_gram577_left_eq : splitChild? row27686Orientation.signs box27686_2_gram577_run0 0 0 3 7 (22388331805466) false = box27686_2_gram577_left := by decide +kernel

private def box27686_2_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram577_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram577_right : Option (Grid 12) := box27686_2_gram577_rightRows.map Grid.ofRows
private theorem box27686_2_gram577_right_eq : splitChild? row27686Orientation.signs box27686_2_gram577_run0 0 0 3 7 (22388331805466) true = box27686_2_gram577_right := by decide +kernel

private def box27686_2_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram577_left.bind (run row27686Orientation.signs 32 0x61a5a651827376a2a62161a5a621213061a5a62132a0a9409840213061a58493a273a62132a098402130321084a787a375a380a3a2732173615282a1a051a3415031403132a0213063203210a27352732173a073807350735371437170312130))).map Grid.toRows)
private def box27686_2_gram578_run0 : Option (Grid 12) := box27686_2_gram578_run0Rows.map Grid.ofRows
private theorem box27686_2_gram578_run0_eq : (box27686_2_gram577_left.bind (run row27686Orientation.signs 32 0x61a5a651827376a2a62161a5a621213061a5a62132a0a9409840213061a58493a273a62132a098402130321084a787a375a380a3a2732173615282a1a051a3415031403132a0213063203210a27352732173a073807350735371437170312130)) = box27686_2_gram578_run0 := by decide +kernel

private def box27686_2_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram578_run0.bind (run row27686Orientation.signs 16 0x61a5a651827376a2a62161a5a621213061a5a62132a0a9409840213061a58493))).map Grid.toRows)
private def box27686_2_gram578_run32 : Option (Grid 12) := box27686_2_gram578_run32Rows.map Grid.ofRows
private theorem box27686_2_gram578_run32_eq : (box27686_2_gram578_run0.bind (run row27686Orientation.signs 16 0x61a5a651827376a2a62161a5a621213061a5a62132a0a9409840213061a58493)) = box27686_2_gram578_run32 := by decide +kernel

private theorem box27686_2_gram578_run : box27686_2_gram577_left.bind (run row27686Orientation.signs 48 0x61a5a651827376a2a62161a5a621213061a5a62132a0a9409840213061a58493a273a62132a098402130321084a787a375a380a3a2732173615282a1a051a3415031403132a0213063203210a27352732173a073807350735371437170312130) = box27686_2_gram578_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a5a651827376a2a62161a5a621213061a5a62132a0a9409840213061a58493a273a62132a098402130321084a787a375a380a3a2732173615282a1a051a3415031403132a0213063203210a27352732173a073807350735371437170312130 box27686_2_gram578_run0_eq (box27686_2_gram578_run32_eq)

private def box27686_2_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram578_run32 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram578_left : Option (Grid 12) := box27686_2_gram578_leftRows.map Grid.ofRows
private theorem box27686_2_gram578_left_eq : splitChild? row27686Orientation.signs box27686_2_gram578_run32 0 0 1 7 (-73949891345038) false = box27686_2_gram578_left := by decide +kernel

private def box27686_2_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram578_run32 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram578_right : Option (Grid 12) := box27686_2_gram578_rightRows.map Grid.ofRows
private theorem box27686_2_gram578_right_eq : splitChild? row27686Orientation.signs box27686_2_gram578_run32 0 0 1 7 (-73949891345038) true = box27686_2_gram578_right := by decide +kernel

private def box27686_2_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram578_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967154715371a651a341762192a032a0a9409740914096b843a761a575a392a390a3a27352732173a07391435371a051a341973150314031a621862132a0a940984043a761a575a38493a2732173a07380739143a4718471a371637153714371a6517031))).map Grid.toRows)
private def box27686_2_gram579_run0 : Option (Grid 12) := box27686_2_gram579_run0Rows.map Grid.ofRows
private theorem box27686_2_gram579_run0_eq : (box27686_2_gram578_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967154715371a651a341762192a032a0a9409740914096b843a761a575a392a390a3a27352732173a07391435371a051a341973150314031a621862132a0a940984043a761a575a38493a2732173a07380739143a4718471a371637153714371a6517031)) = box27686_2_gram579_run0 := by decide +kernel

private def box27686_2_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram579_run0.bind (run row27686Orientation.signs 24 0xa9659574a693975395626352967154715371a651a341762192a032a0a9409740914096b843a761a575a392a390a3a273))).map Grid.toRows)
private def box27686_2_gram579_run32 : Option (Grid 12) := box27686_2_gram579_run32Rows.map Grid.ofRows
private theorem box27686_2_gram579_run32_eq : (box27686_2_gram579_run0.bind (run row27686Orientation.signs 24 0xa9659574a693975395626352967154715371a651a341762192a032a0a9409740914096b843a761a575a392a390a3a273)) = box27686_2_gram579_run32 := by decide +kernel

private theorem box27686_2_gram579_run : box27686_2_gram578_left.bind (run row27686Orientation.signs 56 0xa9659574a693975395626352967154715371a651a341762192a032a0a9409740914096b843a761a575a392a390a3a27352732173a07391435371a051a341973150314031a621862132a0a940984043a761a575a38493a2732173a07380739143a4718471a371637153714371a6517031) = box27686_2_gram579_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa9659574a693975395626352967154715371a651a341762192a032a0a9409740914096b843a761a575a392a390a3a27352732173a07391435371a051a341973150314031a621862132a0a940984043a761a575a38493a2732173a07380739143a4718471a371637153714371a6517031 box27686_2_gram579_run0_eq (box27686_2_gram579_run32_eq)

def box27686_2_gram579 : Tree 12 := .close 56 0xa9659574a693975395626352967154715371a651a341762192a032a0a9409740914096b843a761a575a392a390a3a27352732173a07391435371a051a341973150314031a621862132a0a940984043a761a575a38493a2732173a07380739143a4718471a371637153714371a6517031
private theorem box27686_2_gram579_checked : box27686_2_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram578_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram579_run (by decide +kernel)

private def box27686_2_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram578_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686a56375a693857387a19671a65197317621a94098409140213032106375617587a375a390a384932173a07380739143a4718471a3715371437170317621))).map Grid.toRows)
private def box27686_2_gram580_run0 : Option (Grid 12) := box27686_2_gram580_run0Rows.map Grid.ofRows
private theorem box27686_2_gram580_run0_eq : (box27686_2_gram578_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686a56375a693857387a19671a65197317621a94098409140213032106375617587a375a390a384932173a07380739143a4718471a3715371437170317621)) = box27686_2_gram580_run0 := by decide +kernel

private def box27686_2_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram580_run0.bind (run row27686Orientation.signs 4 0x63a996b863b8b398))).map Grid.toRows)
private def box27686_2_gram580_run32 : Option (Grid 12) := box27686_2_gram580_run32Rows.map Grid.ofRows
private theorem box27686_2_gram580_run32_eq : (box27686_2_gram580_run0.bind (run row27686Orientation.signs 4 0x63a996b863b8b398)) = box27686_2_gram580_run32 := by decide +kernel

private theorem box27686_2_gram580_run : box27686_2_gram578_right.bind (run row27686Orientation.signs 36 0x63a996b863b8b39898b686a56375a693857387a19671a65197317621a94098409140213032106375617587a375a390a384932173a07380739143a4718471a3715371437170317621) = box27686_2_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63a996b863b8b39898b686a56375a693857387a19671a65197317621a94098409140213032106375617587a375a390a384932173a07380739143a4718471a3715371437170317621 box27686_2_gram580_run0_eq (box27686_2_gram580_run32_eq)

def box27686_2_gram580 : Tree 12 := .close 36 0x63a996b863b8b39898b686a56375a693857387a19671a65197317621a94098409140213032106375617587a375a390a384932173a07380739143a4718471a3715371437170317621
private theorem box27686_2_gram580_checked : box27686_2_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram578_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram580_run (by decide +kernel)

def box27686_2_gram578 : Tree 12 := .split 48 0x61a5a651827376a2a62161a5a621213061a5a62132a0a9409840213061a58493a273a62132a098402130321084a787a375a380a3a2732173615282a1a051a3415031403132a0213063203210a27352732173a073807350735371437170312130 1 7 (-73949891345038) box27686_2_gram579 box27686_2_gram580
private theorem box27686_2_gram578_checked : box27686_2_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram577_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram578_run box27686_2_gram578_left_eq box27686_2_gram578_right_eq box27686_2_gram579_checked box27686_2_gram580_checked

private def box27686_2_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram577_right.bind (run row27686Orientation.signs 32 0x61a5a65161a5a62132a061a5a273217376a2a651a62132a061a5a27382732173a62132a061a5a0515041a621a940984061a5a273217380735471a051a34150414031a62132a09140213084a743a761a5a67587a375a3a2732173a653635254715371a051a3415041403132a043a775a3a27352736372a07253717031))).map Grid.toRows)
private def box27686_2_gram581_run0 : Option (Grid 12) := box27686_2_gram581_run0Rows.map Grid.ofRows
private theorem box27686_2_gram581_run0_eq : (box27686_2_gram577_right.bind (run row27686Orientation.signs 32 0x61a5a65161a5a62132a061a5a273217376a2a651a62132a061a5a27382732173a62132a061a5a0515041a621a940984061a5a273217380735471a051a34150414031a62132a09140213084a743a761a5a67587a375a3a2732173a653635254715371a051a3415041403132a043a775a3a27352736372a07253717031)) = box27686_2_gram581_run0 := by decide +kernel

private def box27686_2_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram581_run0.bind (run row27686Orientation.signs 30 0x61a5a65161a5a62132a061a5a273217376a2a651a62132a061a5a27382732173a62132a061a5a0515041a621a940984061a5a273217380735471a051))).map Grid.toRows)
private def box27686_2_gram581_run32 : Option (Grid 12) := box27686_2_gram581_run32Rows.map Grid.ofRows
private theorem box27686_2_gram581_run32_eq : (box27686_2_gram581_run0.bind (run row27686Orientation.signs 30 0x61a5a65161a5a62132a061a5a273217376a2a651a62132a061a5a27382732173a62132a061a5a0515041a621a940984061a5a273217380735471a051)) = box27686_2_gram581_run32 := by decide +kernel

private theorem box27686_2_gram581_run : box27686_2_gram577_right.bind (run row27686Orientation.signs 62 0x61a5a65161a5a62132a061a5a273217376a2a651a62132a061a5a27382732173a62132a061a5a0515041a621a940984061a5a273217380735471a051a34150414031a62132a09140213084a743a761a5a67587a375a3a2732173a653635254715371a051a3415041403132a043a775a3a27352736372a07253717031) = box27686_2_gram581_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x61a5a65161a5a62132a061a5a273217376a2a651a62132a061a5a27382732173a62132a061a5a0515041a621a940984061a5a273217380735471a051a34150414031a62132a09140213084a743a761a5a67587a375a3a2732173a653635254715371a051a3415041403132a043a775a3a27352736372a07253717031 box27686_2_gram581_run0_eq (box27686_2_gram581_run32_eq)

private def box27686_2_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram581_run32 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram581_left : Option (Grid 12) := box27686_2_gram581_leftRows.map Grid.ofRows
private theorem box27686_2_gram581_left_eq : splitChild? row27686Orientation.signs box27686_2_gram581_run32 0 0 1 7 (-73949891345038) false = box27686_2_gram581_left := by decide +kernel

private def box27686_2_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram581_run32 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram581_right : Option (Grid 12) := box27686_2_gram581_rightRows.map Grid.ofRows
private theorem box27686_2_gram581_right_eq : splitChild? row27686Orientation.signs box27686_2_gram581_run32 0 0 1 7 (-73949891345038) true = box27686_2_gram581_right := by decide +kernel

private def box27686_2_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram581_left.bind (run row27686Orientation.signs 32 0x64939673769264926472637297627691967192a042a032a0a9409740914096b843a761a592a390a39873914376a2a051a34150314031a62186213270a9409840974084a743a742a784932173a0738073a47163715371437197417031))).map Grid.toRows)
private def box27686_2_gram582_run0 : Option (Grid 12) := box27686_2_gram582_run0Rows.map Grid.ofRows
private theorem box27686_2_gram582_run0_eq : (box27686_2_gram581_left.bind (run row27686Orientation.signs 32 0x64939673769264926472637297627691967192a042a032a0a9409740914096b843a761a592a390a39873914376a2a051a34150314031a62186213270a9409840974084a743a742a784932173a0738073a47163715371437197417031)) = box27686_2_gram582_run0 := by decide +kernel

private def box27686_2_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram582_run0.bind (run row27686Orientation.signs 14 0x64939673769264926472637297627691967192a042a032a0a9409740))).map Grid.toRows)
private def box27686_2_gram582_run32 : Option (Grid 12) := box27686_2_gram582_run32Rows.map Grid.ofRows
private theorem box27686_2_gram582_run32_eq : (box27686_2_gram582_run0.bind (run row27686Orientation.signs 14 0x64939673769264926472637297627691967192a042a032a0a9409740)) = box27686_2_gram582_run32 := by decide +kernel

private theorem box27686_2_gram582_run : box27686_2_gram581_left.bind (run row27686Orientation.signs 46 0x64939673769264926472637297627691967192a042a032a0a9409740914096b843a761a592a390a39873914376a2a051a34150314031a62186213270a9409840974084a743a742a784932173a0738073a47163715371437197417031) = box27686_2_gram582_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x64939673769264926472637297627691967192a042a032a0a9409740914096b843a761a592a390a39873914376a2a051a34150314031a62186213270a9409840974084a743a742a784932173a0738073a47163715371437197417031 box27686_2_gram582_run0_eq (box27686_2_gram582_run32_eq)

def box27686_2_gram582 : Tree 12 := .close 46 0x64939673769264926472637297627691967192a042a032a0a9409740914096b843a761a592a390a39873914376a2a051a34150314031a62186213270a9409840974084a743a742a784932173a0738073a47163715371437197417031
private theorem box27686_2_gram582_checked : box27686_2_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram582_run (by decide +kernel)

private def box27686_2_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram581_right.bind (run row27686Orientation.signs 32 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a390a38493a27382735273217380739143a07287a1a471a371637153714371a6517031))).map Grid.toRows)
private def box27686_2_gram583_run0 : Option (Grid 12) := box27686_2_gram583_run0Rows.map Grid.ofRows
private theorem box27686_2_gram583_run0_eq : (box27686_2_gram581_right.bind (run row27686Orientation.signs 32 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a390a38493a27382735273217380739143a07287a1a471a371637153714371a6517031)) = box27686_2_gram583_run0 := by decide +kernel

private def box27686_2_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram583_run0.bind (run row27686Orientation.signs 32 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a341973150314031))).map Grid.toRows)
private def box27686_2_gram583_run32 : Option (Grid 12) := box27686_2_gram583_run32Rows.map Grid.ofRows
private theorem box27686_2_gram583_run32_eq : (box27686_2_gram583_run0.bind (run row27686Orientation.signs 32 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a341973150314031)) = box27686_2_gram583_run32 := by decide +kernel

private def box27686_2_gram583_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram583_run32.bind (run row27686Orientation.signs 20 0x906560945094957490a35493a95397536492a3829562605296719571647154715371826197314231))).map Grid.toRows)
private def box27686_2_gram583_run64 : Option (Grid 12) := box27686_2_gram583_run64Rows.map Grid.ofRows
private theorem box27686_2_gram583_run64_eq : (box27686_2_gram583_run32.bind (run row27686Orientation.signs 20 0x906560945094957490a35493a95397536492a3829562605296719571647154715371826197314231)) = box27686_2_gram583_run64 := by decide +kernel

private theorem box27686_2_gram583_run : box27686_2_gram581_right.bind (run row27686Orientation.signs 84 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a390a38493a27382735273217380739143a07287a1a471a371637153714371a6517031) = box27686_2_gram583_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a390a38493a27382735273217380739143a07287a1a471a371637153714371a6517031 box27686_2_gram583_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a341973150314031 box27686_2_gram583_run32_eq (box27686_2_gram583_run64_eq))

def box27686_2_gram583 : Tree 12 := .close 84 0x906560945094957490a35493a95397536492a38295626052967195716471547153718261973142314031762192a032a0a9409740914086b943a798b661a5a67575a392a390a3a693a273827352732173914395626352967153716451a0519741a3419731503140318621762192a032a0a940984091402130321084a743a742a761a587a375a390a38493a27382735273217380739143a07287a1a471a371637153714371a6517031
private theorem box27686_2_gram583_checked : box27686_2_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram581_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram583_run (by decide +kernel)

def box27686_2_gram581 : Tree 12 := .split 62 0x61a5a65161a5a62132a061a5a273217376a2a651a62132a061a5a27382732173a62132a061a5a0515041a621a940984061a5a273217380735471a051a34150414031a62132a09140213084a743a761a5a67587a375a3a2732173a653635254715371a051a3415041403132a043a775a3a27352736372a07253717031 1 7 (-73949891345038) box27686_2_gram582 box27686_2_gram583
private theorem box27686_2_gram581_checked : box27686_2_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram577_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram581_run box27686_2_gram581_left_eq box27686_2_gram581_right_eq box27686_2_gram582_checked box27686_2_gram583_checked

def box27686_2_gram577 : Tree 12 := .split 15 0x32a075a3a273a341a03132a043a7a341a031a27387a1a471a051a34132a0 3 7 (22388331805466) box27686_2_gram578 box27686_2_gram581
private theorem box27686_2_gram577_checked : box27686_2_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram576_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram577_run box27686_2_gram577_left_eq box27686_2_gram577_right_eq box27686_2_gram578_checked box27686_2_gram581_checked

private def box27686_2_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram576_right.bind (run row27686Orientation.signs 32 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a03132a0))).map Grid.toRows)
private def box27686_2_gram584_run0 : Option (Grid 12) := box27686_2_gram584_run0Rows.map Grid.ofRows
private theorem box27686_2_gram584_run0_eq : (box27686_2_gram576_right.bind (run row27686Orientation.signs 32 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a03132a0)) = box27686_2_gram584_run0 := by decide +kernel

private def box27686_2_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram584_run0.bind (run row27686Orientation.signs 23 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a352a3))).map Grid.toRows)
private def box27686_2_gram584_run32 : Option (Grid 12) := box27686_2_gram584_run32Rows.map Grid.ofRows
private theorem box27686_2_gram584_run32_eq : (box27686_2_gram584_run0.bind (run row27686Orientation.signs 23 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a352a3)) = box27686_2_gram584_run32 := by decide +kernel

private theorem box27686_2_gram584_run : box27686_2_gram576_right.bind (run row27686Orientation.signs 55 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a03132a0) = box27686_2_gram584_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a03132a0 box27686_2_gram584_run0_eq (box27686_2_gram584_run32_eq)

def box27686_2_gram584 : Tree 12 := .close 55 0x976597a396a376a375a3a693a97395739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a17373a1a471a341a431a03132a0
private theorem box27686_2_gram584_checked : box27686_2_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram584_run (by decide +kernel)

def box27686_2_gram576 : Tree 12 := .split 20 0xa051a341504140315471923043a775a3a273a471a341a93150313270a173a072a471537143717031 1 10 (177004770193067) box27686_2_gram577 box27686_2_gram584
private theorem box27686_2_gram576_checked : box27686_2_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram566_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram576_run box27686_2_gram576_left_eq box27686_2_gram576_right_eq box27686_2_gram577_checked box27686_2_gram584_checked

def box27686_2_gram566 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram567 box27686_2_gram576
theorem box27686_2_gram566_checked : box27686_2_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram565_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram566_run box27686_2_gram566_left_eq box27686_2_gram566_right_eq box27686_2_gram567_checked box27686_2_gram576_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
