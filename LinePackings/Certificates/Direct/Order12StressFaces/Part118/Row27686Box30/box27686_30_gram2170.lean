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
private def box27686_30_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2169_left.bind (run row27686Orientation.signs 6 0x321021303210213032717531))).map Grid.toRows)
private def box27686_30_gram2170_run0 : Option (Grid 12) := box27686_30_gram2170_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2170_run0_eq : (box27686_30_gram2169_left.bind (run row27686Orientation.signs 6 0x321021303210213032717531)) = box27686_30_gram2170_run0 := by decide +kernel

private theorem box27686_30_gram2170_run : box27686_30_gram2169_left.bind (run row27686Orientation.signs 6 0x321021303210213032717531) = box27686_30_gram2170_run0 :=
  box27686_30_gram2170_run0_eq

private def box27686_30_gram2170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2170_run0 0 0 1 10 (164604697760379) false).map Grid.toRows)
private def box27686_30_gram2170_left : Option (Grid 12) := box27686_30_gram2170_leftRows.map Grid.ofRows
private theorem box27686_30_gram2170_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2170_run0 0 0 1 10 (164604697760379) false = box27686_30_gram2170_left := by decide +kernel

private def box27686_30_gram2170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2170_run0 0 0 1 10 (164604697760379) true).map Grid.toRows)
private def box27686_30_gram2170_right : Option (Grid 12) := box27686_30_gram2170_rightRows.map Grid.ofRows
private theorem box27686_30_gram2170_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2170_run0 0 0 1 10 (164604697760379) true = box27686_30_gram2170_right := by decide +kernel

private theorem box27686_30_gram2171_run : box27686_30_gram2170_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2170_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2170_left

private def box27686_30_gram2171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2170_left 0 0 3 7 (59573047394026) false).map Grid.toRows)
private def box27686_30_gram2171_left : Option (Grid 12) := box27686_30_gram2171_leftRows.map Grid.ofRows
private theorem box27686_30_gram2171_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2170_left 0 0 3 7 (59573047394026) false = box27686_30_gram2171_left := by decide +kernel

private def box27686_30_gram2171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2170_left 0 0 3 7 (59573047394026) true).map Grid.toRows)
private def box27686_30_gram2171_right : Option (Grid 12) := box27686_30_gram2171_rightRows.map Grid.ofRows
private theorem box27686_30_gram2171_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2170_left 0 0 3 7 (59573047394026) true = box27686_30_gram2171_right := by decide +kernel

private def box27686_30_gram2172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2171_left.bind (run row27686Orientation.signs 2 0x95419173))).map Grid.toRows)
private def box27686_30_gram2172_run0 : Option (Grid 12) := box27686_30_gram2172_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2172_run0_eq : (box27686_30_gram2171_left.bind (run row27686Orientation.signs 2 0x95419173)) = box27686_30_gram2172_run0 := by decide +kernel

private theorem box27686_30_gram2172_run : box27686_30_gram2171_left.bind (run row27686Orientation.signs 2 0x95419173) = box27686_30_gram2172_run0 :=
  box27686_30_gram2172_run0_eq

private def box27686_30_gram2172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2172_run0 0 0 1 7 (-145943821027564) false).map Grid.toRows)
private def box27686_30_gram2172_left : Option (Grid 12) := box27686_30_gram2172_leftRows.map Grid.ofRows
private theorem box27686_30_gram2172_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2172_run0 0 0 1 7 (-145943821027564) false = box27686_30_gram2172_left := by decide +kernel

private def box27686_30_gram2172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2172_run0 0 0 1 7 (-145943821027564) true).map Grid.toRows)
private def box27686_30_gram2172_right : Option (Grid 12) := box27686_30_gram2172_rightRows.map Grid.ofRows
private theorem box27686_30_gram2172_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2172_run0 0 0 1 7 (-145943821027564) true = box27686_30_gram2172_right := by decide +kernel

private def box27686_30_gram2173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2172_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram2173_run0 : Option (Grid 12) := box27686_30_gram2173_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2173_run0_eq : (box27686_30_gram2172_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram2173_run0 := by decide +kernel

private theorem box27686_30_gram2173_run : box27686_30_gram2172_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram2173_run0 :=
  box27686_30_gram2173_run0_eq

def box27686_30_gram2173 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram2173_checked : box27686_30_gram2173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2172_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2173_run (by decide +kernel)

private def box27686_30_gram2174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2172_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031))).map Grid.toRows)
private def box27686_30_gram2174_run0 : Option (Grid 12) := box27686_30_gram2174_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2174_run0_eq : (box27686_30_gram2172_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031)) = box27686_30_gram2174_run0 := by decide +kernel

private theorem box27686_30_gram2174_run : box27686_30_gram2172_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031) = box27686_30_gram2174_run0 :=
  box27686_30_gram2174_run0_eq

private def box27686_30_gram2174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2174_run0 0 0 1 10 (142149976792583) false).map Grid.toRows)
private def box27686_30_gram2174_left : Option (Grid 12) := box27686_30_gram2174_leftRows.map Grid.ofRows
private theorem box27686_30_gram2174_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2174_run0 0 0 1 10 (142149976792583) false = box27686_30_gram2174_left := by decide +kernel

private def box27686_30_gram2174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2174_run0 0 0 1 10 (142149976792583) true).map Grid.toRows)
private def box27686_30_gram2174_right : Option (Grid 12) := box27686_30_gram2174_rightRows.map Grid.ofRows
private theorem box27686_30_gram2174_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2174_run0 0 0 1 10 (142149976792583) true = box27686_30_gram2174_right := by decide +kernel

private def box27686_30_gram2175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2174_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471))).map Grid.toRows)
private def box27686_30_gram2175_run0 : Option (Grid 12) := box27686_30_gram2175_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2175_run0_eq : (box27686_30_gram2174_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471)) = box27686_30_gram2175_run0 := by decide +kernel

private theorem box27686_30_gram2175_run : box27686_30_gram2174_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471) = box27686_30_gram2175_run0 :=
  box27686_30_gram2175_run0_eq

private def box27686_30_gram2175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2175_run0 0 0 3 7 (40690801550227) false).map Grid.toRows)
private def box27686_30_gram2175_left : Option (Grid 12) := box27686_30_gram2175_leftRows.map Grid.ofRows
private theorem box27686_30_gram2175_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2175_run0 0 0 3 7 (40690801550227) false = box27686_30_gram2175_left := by decide +kernel

private def box27686_30_gram2175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2175_run0 0 0 3 7 (40690801550227) true).map Grid.toRows)
private def box27686_30_gram2175_right : Option (Grid 12) := box27686_30_gram2175_rightRows.map Grid.ofRows
private theorem box27686_30_gram2175_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2175_run0 0 0 3 7 (40690801550227) true = box27686_30_gram2175_right := by decide +kernel

private def box27686_30_gram2176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2175_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_30_gram2176_run0 : Option (Grid 12) := box27686_30_gram2176_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2176_run0_eq : (box27686_30_gram2175_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_30_gram2176_run0 := by decide +kernel

private theorem box27686_30_gram2176_run : box27686_30_gram2175_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_30_gram2176_run0 :=
  box27686_30_gram2176_run0_eq

private def box27686_30_gram2176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2176_run0 0 0 1 7 (-131720553223609) false).map Grid.toRows)
private def box27686_30_gram2176_left : Option (Grid 12) := box27686_30_gram2176_leftRows.map Grid.ofRows
private theorem box27686_30_gram2176_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2176_run0 0 0 1 7 (-131720553223609) false = box27686_30_gram2176_left := by decide +kernel

private def box27686_30_gram2176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2176_run0 0 0 1 7 (-131720553223609) true).map Grid.toRows)
private def box27686_30_gram2176_right : Option (Grid 12) := box27686_30_gram2176_rightRows.map Grid.ofRows
private theorem box27686_30_gram2176_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2176_run0 0 0 1 7 (-131720553223609) true = box27686_30_gram2176_right := by decide +kernel

private def box27686_30_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2176_left.bind (run row27686Orientation.signs 32 0x40a940a550a4a094a9839073a341543198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_30_gram2177_run0 : Option (Grid 12) := box27686_30_gram2177_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2177_run0_eq : (box27686_30_gram2176_left.bind (run row27686Orientation.signs 32 0x40a940a550a4a094a9839073a341543198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031)) = box27686_30_gram2177_run0 := by decide +kernel

private def box27686_30_gram2177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2177_run0.bind (run row27686Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box27686_30_gram2177_run32 : Option (Grid 12) := box27686_30_gram2177_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2177_run32_eq : (box27686_30_gram2177_run0.bind (run row27686Orientation.signs 1 0x40a9)) = box27686_30_gram2177_run32 := by decide +kernel

private theorem box27686_30_gram2177_run : box27686_30_gram2176_left.bind (run row27686Orientation.signs 33 0x40a940a550a4a094a9839073a341543198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031) = box27686_30_gram2177_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x40a940a550a4a094a9839073a341543198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031 box27686_30_gram2177_run0_eq (box27686_30_gram2177_run32_eq)

def box27686_30_gram2177 : Tree 12 := .close 33 0x40a940a550a4a094a9839073a341543198a0a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a375807375a1a4715371437175317031
private theorem box27686_30_gram2177_checked : box27686_30_gram2177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2176_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2177_run (by decide +kernel)

private def box27686_30_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2176_right.bind (run row27686Orientation.signs 19 0x84a787938493984084a7879384939073974098a3a94087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_30_gram2178_run0 : Option (Grid 12) := box27686_30_gram2178_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2178_run0_eq : (box27686_30_gram2176_right.bind (run row27686Orientation.signs 19 0x84a787938493984084a7879384939073974098a3a94087a380a3a073a3414031a47143717031)) = box27686_30_gram2178_run0 := by decide +kernel

private theorem box27686_30_gram2178_run : box27686_30_gram2176_right.bind (run row27686Orientation.signs 19 0x84a787938493984084a7879384939073974098a3a94087a380a3a073a3414031a47143717031) = box27686_30_gram2178_run0 :=
  box27686_30_gram2178_run0_eq

private def box27686_30_gram2178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2178_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2178_left : Option (Grid 12) := box27686_30_gram2178_leftRows.map Grid.ofRows
private theorem box27686_30_gram2178_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2178_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2178_left := by decide +kernel

private def box27686_30_gram2178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2178_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2178_right : Option (Grid 12) := box27686_30_gram2178_rightRows.map Grid.ofRows
private theorem box27686_30_gram2178_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2178_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2178_right := by decide +kernel

private def box27686_30_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2178_left.bind (run row27686Orientation.signs 6 0xa094a983a471a051a3419840))).map Grid.toRows)
private def box27686_30_gram2179_run0 : Option (Grid 12) := box27686_30_gram2179_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2179_run0_eq : (box27686_30_gram2178_left.bind (run row27686Orientation.signs 6 0xa094a983a471a051a3419840)) = box27686_30_gram2179_run0 := by decide +kernel

private theorem box27686_30_gram2179_run : box27686_30_gram2178_left.bind (run row27686Orientation.signs 6 0xa094a983a471a051a3419840) = box27686_30_gram2179_run0 :=
  box27686_30_gram2179_run0_eq

def box27686_30_gram2179 : Tree 12 := .close 6 0xa094a983a471a051a3419840
private theorem box27686_30_gram2179_checked : box27686_30_gram2179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2178_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2179_run (by decide +kernel)

private def box27686_30_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2178_right.bind (run row27686Orientation.signs 19 0xa09490a3a983a341a490a983a0734351a341984084a787a38793849354a1a471a051a3419840))).map Grid.toRows)
private def box27686_30_gram2180_run0 : Option (Grid 12) := box27686_30_gram2180_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2180_run0_eq : (box27686_30_gram2178_right.bind (run row27686Orientation.signs 19 0xa09490a3a983a341a490a983a0734351a341984084a787a38793849354a1a471a051a3419840)) = box27686_30_gram2180_run0 := by decide +kernel

private theorem box27686_30_gram2180_run : box27686_30_gram2178_right.bind (run row27686Orientation.signs 19 0xa09490a3a983a341a490a983a0734351a341984084a787a38793849354a1a471a051a3419840) = box27686_30_gram2180_run0 :=
  box27686_30_gram2180_run0_eq

def box27686_30_gram2180 : Tree 12 := .close 19 0xa09490a3a983a341a490a983a0734351a341984084a787a38793849354a1a471a051a3419840
private theorem box27686_30_gram2180_checked : box27686_30_gram2180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2178_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2180_run (by decide +kernel)

def box27686_30_gram2178 : Tree 12 := .split 19 0x84a787938493984084a7879384939073974098a3a94087a380a3a073a3414031a47143717031 1 10 (130922616308685) box27686_30_gram2179 box27686_30_gram2180
private theorem box27686_30_gram2178_checked : box27686_30_gram2178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2176_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2178_run box27686_30_gram2178_left_eq box27686_30_gram2178_right_eq box27686_30_gram2179_checked box27686_30_gram2180_checked

def box27686_30_gram2176 : Tree 12 := .split 1 0x87a3 1 7 (-131720553223609) box27686_30_gram2177 box27686_30_gram2178
private theorem box27686_30_gram2176_checked : box27686_30_gram2176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2175_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2176_run box27686_30_gram2176_left_eq box27686_30_gram2176_right_eq box27686_30_gram2177_checked box27686_30_gram2178_checked

private def box27686_30_gram2181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2175_right.bind (run row27686Orientation.signs 10 0x7032321021303210435121305471437132717531))).map Grid.toRows)
private def box27686_30_gram2181_run0 : Option (Grid 12) := box27686_30_gram2181_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2181_run0_eq : (box27686_30_gram2175_right.bind (run row27686Orientation.signs 10 0x7032321021303210435121305471437132717531)) = box27686_30_gram2181_run0 := by decide +kernel

private theorem box27686_30_gram2181_run : box27686_30_gram2175_right.bind (run row27686Orientation.signs 10 0x7032321021303210435121305471437132717531) = box27686_30_gram2181_run0 :=
  box27686_30_gram2181_run0_eq

private def box27686_30_gram2181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2181_run0 0 0 1 7 (-131214910081934) false).map Grid.toRows)
private def box27686_30_gram2181_left : Option (Grid 12) := box27686_30_gram2181_leftRows.map Grid.ofRows
private theorem box27686_30_gram2181_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2181_run0 0 0 1 7 (-131214910081934) false = box27686_30_gram2181_left := by decide +kernel

private def box27686_30_gram2181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2181_run0 0 0 1 7 (-131214910081934) true).map Grid.toRows)
private def box27686_30_gram2181_right : Option (Grid 12) := box27686_30_gram2181_rightRows.map Grid.ofRows
private theorem box27686_30_gram2181_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2181_run0 0 0 1 7 (-131214910081934) true = box27686_30_gram2181_right := by decide +kernel

private def box27686_30_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2181_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_30_gram2182_run0 : Option (Grid 12) := box27686_30_gram2182_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2182_run0_eq : (box27686_30_gram2181_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_30_gram2182_run0 := by decide +kernel

private theorem box27686_30_gram2182_run : box27686_30_gram2181_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_30_gram2182_run0 :=
  box27686_30_gram2182_run0_eq

def box27686_30_gram2182 : Tree 12 := .close 2 0xa7517531
private theorem box27686_30_gram2182_checked : box27686_30_gram2182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2181_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2182_run (by decide +kernel)

private def box27686_30_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2181_right.bind (run row27686Orientation.signs 30 0x93a8a398a37598a375a3a9839873a3419870a940a37587a380a3a07390735371a45143517051a341543140319740a37575a1a4715471437170314031))).map Grid.toRows)
private def box27686_30_gram2183_run0 : Option (Grid 12) := box27686_30_gram2183_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2183_run0_eq : (box27686_30_gram2181_right.bind (run row27686Orientation.signs 30 0x93a8a398a37598a375a3a9839873a3419870a940a37587a380a3a07390735371a45143517051a341543140319740a37575a1a4715471437170314031)) = box27686_30_gram2183_run0 := by decide +kernel

private theorem box27686_30_gram2183_run : box27686_30_gram2181_right.bind (run row27686Orientation.signs 30 0x93a8a398a37598a375a3a9839873a3419870a940a37587a380a3a07390735371a45143517051a341543140319740a37575a1a4715471437170314031) = box27686_30_gram2183_run0 :=
  box27686_30_gram2183_run0_eq

def box27686_30_gram2183 : Tree 12 := .close 30 0x93a8a398a37598a375a3a9839873a3419870a940a37587a380a3a07390735371a45143517051a341543140319740a37575a1a4715471437170314031
private theorem box27686_30_gram2183_checked : box27686_30_gram2183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2181_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2183_run (by decide +kernel)

def box27686_30_gram2181 : Tree 12 := .split 10 0x7032321021303210435121305471437132717531 1 7 (-131214910081934) box27686_30_gram2182 box27686_30_gram2183
private theorem box27686_30_gram2181_checked : box27686_30_gram2181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2175_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2181_run box27686_30_gram2181_left_eq box27686_30_gram2181_right_eq box27686_30_gram2182_checked box27686_30_gram2183_checked

def box27686_30_gram2175 : Tree 12 := .split 8 0xa34140314351a051507375a154a1a471 3 7 (40690801550227) box27686_30_gram2176 box27686_30_gram2181
private theorem box27686_30_gram2175_checked : box27686_30_gram2175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2174_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2175_run box27686_30_gram2175_left_eq box27686_30_gram2175_right_eq box27686_30_gram2176_checked box27686_30_gram2181_checked

private def box27686_30_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2174_right.bind (run row27686Orientation.signs 6 0x735175a3537175a3a341a471))).map Grid.toRows)
private def box27686_30_gram2184_run0 : Option (Grid 12) := box27686_30_gram2184_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2184_run0_eq : (box27686_30_gram2174_right.bind (run row27686Orientation.signs 6 0x735175a3537175a3a341a471)) = box27686_30_gram2184_run0 := by decide +kernel

private theorem box27686_30_gram2184_run : box27686_30_gram2174_right.bind (run row27686Orientation.signs 6 0x735175a3537175a3a341a471) = box27686_30_gram2184_run0 :=
  box27686_30_gram2184_run0_eq

private def box27686_30_gram2184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2184_run0 0 0 3 7 (37753704538104) false).map Grid.toRows)
private def box27686_30_gram2184_left : Option (Grid 12) := box27686_30_gram2184_leftRows.map Grid.ofRows
private theorem box27686_30_gram2184_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2184_run0 0 0 3 7 (37753704538104) false = box27686_30_gram2184_left := by decide +kernel

private def box27686_30_gram2184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2184_run0 0 0 3 7 (37753704538104) true).map Grid.toRows)
private def box27686_30_gram2184_right : Option (Grid 12) := box27686_30_gram2184_rightRows.map Grid.ofRows
private theorem box27686_30_gram2184_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2184_run0 0 0 3 7 (37753704538104) true = box27686_30_gram2184_right := by decide +kernel

private theorem box27686_30_gram2185_run : box27686_30_gram2184_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2184_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2184_left

private def box27686_30_gram2185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2184_left 0 0 1 7 (-131720553223609) false).map Grid.toRows)
private def box27686_30_gram2185_left : Option (Grid 12) := box27686_30_gram2185_leftRows.map Grid.ofRows
private theorem box27686_30_gram2185_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2184_left 0 0 1 7 (-131720553223609) false = box27686_30_gram2185_left := by decide +kernel

private def box27686_30_gram2185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2184_left 0 0 1 7 (-131720553223609) true).map Grid.toRows)
private def box27686_30_gram2185_right : Option (Grid 12) := box27686_30_gram2185_rightRows.map Grid.ofRows
private theorem box27686_30_gram2185_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2184_left 0 0 1 7 (-131720553223609) true = box27686_30_gram2185_right := by decide +kernel

private def box27686_30_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2185_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_30_gram2186_run0 : Option (Grid 12) := box27686_30_gram2186_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2186_run0_eq : (box27686_30_gram2185_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_30_gram2186_run0 := by decide +kernel

private theorem box27686_30_gram2186_run : box27686_30_gram2185_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_30_gram2186_run0 :=
  box27686_30_gram2186_run0_eq

def box27686_30_gram2186 : Tree 12 := .close 2 0x71a57531
private theorem box27686_30_gram2186_checked : box27686_30_gram2186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2185_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2186_run (by decide +kernel)

private def box27686_30_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2185_right.bind (run row27686Orientation.signs 16 0x5371984084a775a38493807398a387a3a3414031a940a0735073a47143717031))).map Grid.toRows)
private def box27686_30_gram2187_run0 : Option (Grid 12) := box27686_30_gram2187_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2187_run0_eq : (box27686_30_gram2185_right.bind (run row27686Orientation.signs 16 0x5371984084a775a38493807398a387a3a3414031a940a0735073a47143717031)) = box27686_30_gram2187_run0 := by decide +kernel

private theorem box27686_30_gram2187_run : box27686_30_gram2185_right.bind (run row27686Orientation.signs 16 0x5371984084a775a38493807398a387a3a3414031a940a0735073a47143717031) = box27686_30_gram2187_run0 :=
  box27686_30_gram2187_run0_eq

private def box27686_30_gram2187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2187_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram2187_left : Option (Grid 12) := box27686_30_gram2187_leftRows.map Grid.ofRows
private theorem box27686_30_gram2187_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2187_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2187_left := by decide +kernel

private def box27686_30_gram2187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2187_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram2187_right : Option (Grid 12) := box27686_30_gram2187_rightRows.map Grid.ofRows
private theorem box27686_30_gram2187_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2187_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2187_right := by decide +kernel

private def box27686_30_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2187_left.bind (run row27686Orientation.signs 9 0x97409073a341974075a370a3a471a051a341))).map Grid.toRows)
private def box27686_30_gram2188_run0 : Option (Grid 12) := box27686_30_gram2188_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2188_run0_eq : (box27686_30_gram2187_left.bind (run row27686Orientation.signs 9 0x97409073a341974075a370a3a471a051a341)) = box27686_30_gram2188_run0 := by decide +kernel

private theorem box27686_30_gram2188_run : box27686_30_gram2187_left.bind (run row27686Orientation.signs 9 0x97409073a341974075a370a3a471a051a341) = box27686_30_gram2188_run0 :=
  box27686_30_gram2188_run0_eq

private def box27686_30_gram2188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2188_run0 0 0 3 7 (29781130122266) false).map Grid.toRows)
private def box27686_30_gram2188_left : Option (Grid 12) := box27686_30_gram2188_leftRows.map Grid.ofRows
private theorem box27686_30_gram2188_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2188_run0 0 0 3 7 (29781130122266) false = box27686_30_gram2188_left := by decide +kernel

private def box27686_30_gram2188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2188_run0 0 0 3 7 (29781130122266) true).map Grid.toRows)
private def box27686_30_gram2188_right : Option (Grid 12) := box27686_30_gram2188_rightRows.map Grid.ofRows
private theorem box27686_30_gram2188_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2188_run0 0 0 3 7 (29781130122266) true = box27686_30_gram2188_right := by decide +kernel

private def box27686_30_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2188_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a38793b783ba739873b573a2739740b3a9b7a8ba83b783a940b3a9b3988793a9839873a3414031a940974087a3a073907343717031))).map Grid.toRows)
private def box27686_30_gram2189_run0 : Option (Grid 12) := box27686_30_gram2189_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2189_run0_eq : (box27686_30_gram2188_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a38793b783ba739873b573a2739740b3a9b7a8ba83b783a940b3a9b3988793a9839873a3414031a940974087a3a073907343717031)) = box27686_30_gram2189_run0 := by decide +kernel

private def box27686_30_gram2189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2189_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b2735273b753))).map Grid.toRows)
private def box27686_30_gram2189_run32 : Option (Grid 12) := box27686_30_gram2189_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2189_run32_eq : (box27686_30_gram2189_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b2735273b753)) = box27686_30_gram2189_run32 := by decide +kernel

private theorem box27686_30_gram2189_run : box27686_30_gram2188_left.bind (run row27686Orientation.signs 38 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a38793b783ba739873b573a2739740b3a9b7a8ba83b783a940b3a9b3988793a9839873a3414031a940974087a3a073907343717031) = box27686_30_gram2189_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a38793b783ba739873b573a2739740b3a9b7a8ba83b783a940b3a9b3988793a9839873a3414031a940974087a3a073907343717031 box27686_30_gram2189_run0_eq (box27686_30_gram2189_run32_eq)

def box27686_30_gram2189 : Tree 12 := .close 38 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a38793b783ba739873b573a2739740b3a9b7a8ba83b783a940b3a9b3988793a9839873a3414031a940974087a3a073907343717031
private theorem box27686_30_gram2189_checked : box27686_30_gram2189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2188_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2189_run (by decide +kernel)

private def box27686_30_gram2190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2188_right.bind (run row27686Orientation.signs 13 0xa9839873a341a9409740a37575a3a07390735371437175317031))).map Grid.toRows)
private def box27686_30_gram2190_run0 : Option (Grid 12) := box27686_30_gram2190_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2190_run0_eq : (box27686_30_gram2188_right.bind (run row27686Orientation.signs 13 0xa9839873a341a9409740a37575a3a07390735371437175317031)) = box27686_30_gram2190_run0 := by decide +kernel

private theorem box27686_30_gram2190_run : box27686_30_gram2188_right.bind (run row27686Orientation.signs 13 0xa9839873a341a9409740a37575a3a07390735371437175317031) = box27686_30_gram2190_run0 :=
  box27686_30_gram2190_run0_eq

def box27686_30_gram2190 : Tree 12 := .close 13 0xa9839873a341a9409740a37575a3a07390735371437175317031
private theorem box27686_30_gram2190_checked : box27686_30_gram2190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2188_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2190_run (by decide +kernel)

def box27686_30_gram2188 : Tree 12 := .split 9 0x97409073a341974075a370a3a471a051a341 3 7 (29781130122266) box27686_30_gram2189 box27686_30_gram2190
private theorem box27686_30_gram2188_checked : box27686_30_gram2188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2187_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2188_run box27686_30_gram2188_left_eq box27686_30_gram2188_right_eq box27686_30_gram2189_checked box27686_30_gram2190_checked

private def box27686_30_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2187_right.bind (run row27686Orientation.signs 32 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a94097406320b3a8b398437587a375a370a39873a27352739173a0739073547153717351a3414031602132a0974061a5437587a375a370a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2191_run0 : Option (Grid 12) := box27686_30_gram2191_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2191_run0_eq : (box27686_30_gram2187_right.bind (run row27686Orientation.signs 32 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a94097406320b3a8b398437587a375a370a39873a27352739173a0739073547153717351a3414031602132a0974061a5437587a375a370a3a273a07354a1a471a051a341)) = box27686_30_gram2191_run0 := by decide +kernel

private def box27686_30_gram2191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2191_run0.bind (run row27686Orientation.signs 32 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a9409740))).map Grid.toRows)
private def box27686_30_gram2191_run32 : Option (Grid 12) := box27686_30_gram2191_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2191_run32_eq : (box27686_30_gram2191_run0.bind (run row27686Orientation.signs 32 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a9409740)) = box27686_30_gram2191_run32 := by decide +kernel

private def box27686_30_gram2191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2191_run32.bind (run row27686Orientation.signs 32 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a0739073765363527351))).map Grid.toRows)
private def box27686_30_gram2191_run64 : Option (Grid 12) := box27686_30_gram2191_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2191_run64_eq : (box27686_30_gram2191_run32.bind (run row27686Orientation.signs 32 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a0739073765363527351)) = box27686_30_gram2191_run64 := by decide +kernel

private def box27686_30_gram2191_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2191_run64.bind (run row27686Orientation.signs 16 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b2618621))).map Grid.toRows)
private def box27686_30_gram2191_run96 : Option (Grid 12) := box27686_30_gram2191_run96Rows.map Grid.ofRows
private theorem box27686_30_gram2191_run96_eq : (box27686_30_gram2191_run64.bind (run row27686Orientation.signs 16 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b2618621)) = box27686_30_gram2191_run96 := by decide +kernel

private theorem box27686_30_gram2191_run : box27686_30_gram2187_right.bind (run row27686Orientation.signs 112 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a94097406320b3a8b398437587a375a370a39873a27352739173a0739073547153717351a3414031602132a0974061a5437587a375a370a3a273a07354a1a471a051a341) = box27686_30_gram2191_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a94097406320b3a8b398437587a375a370a39873a27352739173a0739073547153717351a3414031602132a0974061a5437587a375a370a3a273a07354a1a471a051a341 box27686_30_gram2191_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a9409740 box27686_30_gram2191_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a0739073765363527351 box27686_30_gram2191_run64_eq (box27686_30_gram2191_run96_eq)))

def box27686_30_gram2191 : Tree 12 := .close 112 0x95b895a885a798b685b6879398739673b5737653b3a2ba32b732b781b26186217621632132a0a9409740213086b9b7a8b398b198639791a561a5b265b18487a387938493b1938193ba8398739673b5739573a2738273a073907376536352735170314031a621632132a097402130b7a8b39891a561a5a675437587a375a3ba83b78398739573a27352739073a65363525371735154317031403132a0a94097406320b3a8b398437587a375a370a39873a27352739173a0739073547153717351a3414031602132a0974061a5437587a375a370a3a273a07354a1a471a051a341
private theorem box27686_30_gram2191_checked : box27686_30_gram2191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2187_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2191_run (by decide +kernel)

def box27686_30_gram2187 : Tree 12 := .split 16 0x5371984084a775a38493807398a387a3a3414031a940a0735073a47143717031 1 10 (153377337276481) box27686_30_gram2188 box27686_30_gram2191
private theorem box27686_30_gram2187_checked : box27686_30_gram2187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2185_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2187_run box27686_30_gram2187_left_eq box27686_30_gram2187_right_eq box27686_30_gram2188_checked box27686_30_gram2191_checked

def box27686_30_gram2185 : Tree 12 := .split 0 0x0 1 7 (-131720553223609) box27686_30_gram2186 box27686_30_gram2187
private theorem box27686_30_gram2185_checked : box27686_30_gram2185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2184_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2185_run box27686_30_gram2185_left_eq box27686_30_gram2185_right_eq box27686_30_gram2186_checked box27686_30_gram2187_checked

private def box27686_30_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2184_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531))).map Grid.toRows)
private def box27686_30_gram2192_run0 : Option (Grid 12) := box27686_30_gram2192_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2192_run0_eq : (box27686_30_gram2184_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531)) = box27686_30_gram2192_run0 := by decide +kernel

private theorem box27686_30_gram2192_run : box27686_30_gram2184_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531) = box27686_30_gram2192_run0 :=
  box27686_30_gram2192_run0_eq

def box27686_30_gram2192 : Tree 12 := .close 5 0xa031a37575a353717531
private theorem box27686_30_gram2192_checked : box27686_30_gram2192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2184_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2192_run (by decide +kernel)

def box27686_30_gram2184 : Tree 12 := .split 6 0x735175a3537175a3a341a471 3 7 (37753704538104) box27686_30_gram2185 box27686_30_gram2192
private theorem box27686_30_gram2184_checked : box27686_30_gram2184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2174_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2184_run box27686_30_gram2184_left_eq box27686_30_gram2184_right_eq box27686_30_gram2185_checked box27686_30_gram2192_checked

def box27686_30_gram2174 : Tree 12 := .split 7 0x43515471a97475a1437197417031 1 10 (142149976792583) box27686_30_gram2175 box27686_30_gram2184
private theorem box27686_30_gram2174_checked : box27686_30_gram2174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2172_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2174_run box27686_30_gram2174_left_eq box27686_30_gram2174_right_eq box27686_30_gram2175_checked box27686_30_gram2184_checked

def box27686_30_gram2172 : Tree 12 := .split 2 0x95419173 1 7 (-145943821027564) box27686_30_gram2173 box27686_30_gram2174
private theorem box27686_30_gram2172_checked : box27686_30_gram2172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2171_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2172_run box27686_30_gram2172_left_eq box27686_30_gram2172_right_eq box27686_30_gram2173_checked box27686_30_gram2174_checked

private def box27686_30_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2171_right.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_30_gram2193_run0 : Option (Grid 12) := box27686_30_gram2193_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2193_run0_eq : (box27686_30_gram2171_right.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_30_gram2193_run0 := by decide +kernel

private theorem box27686_30_gram2193_run : box27686_30_gram2171_right.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_30_gram2193_run0 :=
  box27686_30_gram2193_run0_eq

def box27686_30_gram2193 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_30_gram2193_checked : box27686_30_gram2193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2171_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2193_run (by decide +kernel)

def box27686_30_gram2171 : Tree 12 := .split 0 0x0 3 7 (59573047394026) box27686_30_gram2172 box27686_30_gram2193
private theorem box27686_30_gram2171_checked : box27686_30_gram2171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2170_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2171_run box27686_30_gram2171_left_eq box27686_30_gram2171_right_eq box27686_30_gram2172_checked box27686_30_gram2193_checked

private def box27686_30_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2170_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_30_gram2194_run0 : Option (Grid 12) := box27686_30_gram2194_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2194_run0_eq : (box27686_30_gram2170_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_30_gram2194_run0 := by decide +kernel

private theorem box27686_30_gram2194_run : box27686_30_gram2170_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_30_gram2194_run0 :=
  box27686_30_gram2194_run0_eq

def box27686_30_gram2194 : Tree 12 := .close 1 0xa531
private theorem box27686_30_gram2194_checked : box27686_30_gram2194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2170_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2194_run (by decide +kernel)

def box27686_30_gram2170 : Tree 12 := .split 6 0x321021303210213032717531 1 10 (164604697760379) box27686_30_gram2171 box27686_30_gram2194
theorem box27686_30_gram2170_checked : box27686_30_gram2170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2169_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2170_run box27686_30_gram2170_left_eq box27686_30_gram2170_right_eq box27686_30_gram2171_checked box27686_30_gram2194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
