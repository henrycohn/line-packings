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
private def box27686_24_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1476_right.bind (run row27686Orientation.signs 9 0x98a397a3a940a073a051a341507375a1a471))).map Grid.toRows)
private def box27686_24_gram1488_run0 : Option (Grid 12) := box27686_24_gram1488_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1488_run0_eq : (box27686_24_gram1476_right.bind (run row27686Orientation.signs 9 0x98a397a3a940a073a051a341507375a1a471)) = box27686_24_gram1488_run0 := by decide +kernel

private theorem box27686_24_gram1488_run : box27686_24_gram1476_right.bind (run row27686Orientation.signs 9 0x98a397a3a940a073a051a341507375a1a471) = box27686_24_gram1488_run0 :=
  box27686_24_gram1488_run0_eq

private def box27686_24_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1488_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram1488_left : Option (Grid 12) := box27686_24_gram1488_leftRows.map Grid.ofRows
private theorem box27686_24_gram1488_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1488_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1488_left := by decide +kernel

private def box27686_24_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1488_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram1488_right : Option (Grid 12) := box27686_24_gram1488_rightRows.map Grid.ofRows
private theorem box27686_24_gram1488_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1488_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1488_right := by decide +kernel

private def box27686_24_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1488_left.bind (run row27686Orientation.signs 6 0x954140313270914343717031))).map Grid.toRows)
private def box27686_24_gram1489_run0 : Option (Grid 12) := box27686_24_gram1489_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1489_run0_eq : (box27686_24_gram1488_left.bind (run row27686Orientation.signs 6 0x954140313270914343717031)) = box27686_24_gram1489_run0 := by decide +kernel

private theorem box27686_24_gram1489_run : box27686_24_gram1488_left.bind (run row27686Orientation.signs 6 0x954140313270914343717031) = box27686_24_gram1489_run0 :=
  box27686_24_gram1489_run0_eq

private def box27686_24_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1489_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1489_left : Option (Grid 12) := box27686_24_gram1489_leftRows.map Grid.ofRows
private theorem box27686_24_gram1489_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1489_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1489_left := by decide +kernel

private def box27686_24_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1489_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1489_right : Option (Grid 12) := box27686_24_gram1489_rightRows.map Grid.ofRows
private theorem box27686_24_gram1489_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1489_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1489_right := by decide +kernel

private def box27686_24_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1489_left.bind (run row27686Orientation.signs 8 0x84a787a38073a34187a38493a471a051))).map Grid.toRows)
private def box27686_24_gram1490_run0 : Option (Grid 12) := box27686_24_gram1490_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1490_run0_eq : (box27686_24_gram1489_left.bind (run row27686Orientation.signs 8 0x84a787a38073a34187a38493a471a051)) = box27686_24_gram1490_run0 := by decide +kernel

private theorem box27686_24_gram1490_run : box27686_24_gram1489_left.bind (run row27686Orientation.signs 8 0x84a787a38073a34187a38493a471a051) = box27686_24_gram1490_run0 :=
  box27686_24_gram1490_run0_eq

private def box27686_24_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1490_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1490_left : Option (Grid 12) := box27686_24_gram1490_leftRows.map Grid.ofRows
private theorem box27686_24_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1490_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1490_left := by decide +kernel

private def box27686_24_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1490_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1490_right : Option (Grid 12) := box27686_24_gram1490_rightRows.map Grid.ofRows
private theorem box27686_24_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1490_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1490_right := by decide +kernel

private def box27686_24_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1490_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a940974087a390a3a983a073a3414031a940984084a78493a0738073a471437170319840))).map Grid.toRows)
private def box27686_24_gram1491_run0 : Option (Grid 12) := box27686_24_gram1491_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1491_run0_eq : (box27686_24_gram1490_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a940974087a390a3a983a073a3414031a940984084a78493a0738073a471437170319840)) = box27686_24_gram1491_run0 := by decide +kernel

private theorem box27686_24_gram1491_run : box27686_24_gram1490_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a940974087a390a3a983a073a3414031a940984084a78493a0738073a471437170319840) = box27686_24_gram1491_run0 :=
  box27686_24_gram1491_run0_eq

def box27686_24_gram1491 : Tree 12 := .close 24 0x93a898a3a9839873a341a490a940974087a390a3a983a073a3414031a940984084a78493a0738073a471437170319840
private theorem box27686_24_gram1491_checked : box27686_24_gram1491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1490_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1491_run (by decide +kernel)

private def box27686_24_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1490_right.bind (run row27686Orientation.signs 15 0x90a3a940984097408493a9839273a073a3414031984084a775a1a4714371))).map Grid.toRows)
private def box27686_24_gram1492_run0 : Option (Grid 12) := box27686_24_gram1492_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1492_run0_eq : (box27686_24_gram1490_right.bind (run row27686Orientation.signs 15 0x90a3a940984097408493a9839273a073a3414031984084a775a1a4714371)) = box27686_24_gram1492_run0 := by decide +kernel

private theorem box27686_24_gram1492_run : box27686_24_gram1490_right.bind (run row27686Orientation.signs 15 0x90a3a940984097408493a9839273a073a3414031984084a775a1a4714371) = box27686_24_gram1492_run0 :=
  box27686_24_gram1492_run0_eq

private def box27686_24_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1492_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1492_left : Option (Grid 12) := box27686_24_gram1492_leftRows.map Grid.ofRows
private theorem box27686_24_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1492_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1492_left := by decide +kernel

private def box27686_24_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1492_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1492_right : Option (Grid 12) := box27686_24_gram1492_rightRows.map Grid.ofRows
private theorem box27686_24_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1492_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1492_right := by decide +kernel

private def box27686_24_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1492_left.bind (run row27686Orientation.signs 18 0xb783a940b398b79497a390a38793a9839873637240313270a940974087a3a07343717031))).map Grid.toRows)
private def box27686_24_gram1493_run0 : Option (Grid 12) := box27686_24_gram1493_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1493_run0_eq : (box27686_24_gram1492_left.bind (run row27686Orientation.signs 18 0xb783a940b398b79497a390a38793a9839873637240313270a940974087a3a07343717031)) = box27686_24_gram1493_run0 := by decide +kernel

private theorem box27686_24_gram1493_run : box27686_24_gram1492_left.bind (run row27686Orientation.signs 18 0xb783a940b398b79497a390a38793a9839873637240313270a940974087a3a07343717031) = box27686_24_gram1493_run0 :=
  box27686_24_gram1493_run0_eq

private def box27686_24_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1493_run0 0 0 1 7 (-100451590121312) false).map Grid.toRows)
private def box27686_24_gram1493_left : Option (Grid 12) := box27686_24_gram1493_leftRows.map Grid.ofRows
private theorem box27686_24_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1493_run0 0 0 1 7 (-100451590121312) false = box27686_24_gram1493_left := by decide +kernel

private def box27686_24_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1493_run0 0 0 1 7 (-100451590121312) true).map Grid.toRows)
private def box27686_24_gram1493_right : Option (Grid 12) := box27686_24_gram1493_rightRows.map Grid.ofRows
private theorem box27686_24_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1493_run0 0 0 1 7 (-100451590121312) true = box27686_24_gram1493_right := by decide +kernel

private def box27686_24_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1493_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba92b79292a03270b3a9b265b79497a392a3a983b573a2735273a37153717031))).map Grid.toRows)
private def box27686_24_gram1494_run0 : Option (Grid 12) := box27686_24_gram1494_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1494_run0_eq : (box27686_24_gram1493_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba92b79292a03270b3a9b265b79497a392a3a983b573a2735273a37153717031)) = box27686_24_gram1494_run0 := by decide +kernel

private theorem box27686_24_gram1494_run : box27686_24_gram1493_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba92b79292a03270b3a9b265b79497a392a3a983b573a2735273a37153717031) = box27686_24_gram1494_run0 :=
  box27686_24_gram1494_run0_eq

def box27686_24_gram1494 : Tree 12 := .close 21 0x52b6b2a3b573a2735273ba92b79292a03270b3a9b265b79497a392a3a983b573a2735273a37153717031
private theorem box27686_24_gram1494_checked : box27686_24_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1493_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1494_run (by decide +kernel)

private def box27686_24_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1493_right.bind (run row27686Orientation.signs 32 0xb162b132b261b3a9b2a8b19861a582a3a9839873a27382732173a653ba9263525371a34192a032a03270a940b265b18487a392a38493b193a983b573a2735273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1495_run0 : Option (Grid 12) := box27686_24_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1495_run0_eq : (box27686_24_gram1493_right.bind (run row27686Orientation.signs 32 0xb162b132b261b3a9b2a8b19861a582a3a9839873a27382732173a653ba9263525371a34192a032a03270a940b265b18487a392a38493b193a983b573a2735273a073914375a1a471a371537143717031)) = box27686_24_gram1495_run0 := by decide +kernel

private def box27686_24_gram1495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1495_run0.bind (run row27686Orientation.signs 8 0xb162b132b261b3a9b2a8b19861a582a3))).map Grid.toRows)
private def box27686_24_gram1495_run32 : Option (Grid 12) := box27686_24_gram1495_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1495_run32_eq : (box27686_24_gram1495_run0.bind (run row27686Orientation.signs 8 0xb162b132b261b3a9b2a8b19861a582a3)) = box27686_24_gram1495_run32 := by decide +kernel

private theorem box27686_24_gram1495_run : box27686_24_gram1493_right.bind (run row27686Orientation.signs 40 0xb162b132b261b3a9b2a8b19861a582a3a9839873a27382732173a653ba9263525371a34192a032a03270a940b265b18487a392a38493b193a983b573a2735273a073914375a1a471a371537143717031) = box27686_24_gram1495_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb162b132b261b3a9b2a8b19861a582a3a9839873a27382732173a653ba9263525371a34192a032a03270a940b265b18487a392a38493b193a983b573a2735273a073914375a1a471a371537143717031 box27686_24_gram1495_run0_eq (box27686_24_gram1495_run32_eq)

def box27686_24_gram1495 : Tree 12 := .close 40 0xb162b132b261b3a9b2a8b19861a582a3a9839873a27382732173a653ba9263525371a34192a032a03270a940b265b18487a392a38493b193a983b573a2735273a073914375a1a471a371537143717031
private theorem box27686_24_gram1495_checked : box27686_24_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1493_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1495_run (by decide +kernel)

def box27686_24_gram1493 : Tree 12 := .split 18 0xb783a940b398b79497a390a38793a9839873637240313270a940974087a3a07343717031 1 7 (-100451590121312) box27686_24_gram1494 box27686_24_gram1495
private theorem box27686_24_gram1493_checked : box27686_24_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1492_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1493_run box27686_24_gram1493_left_eq box27686_24_gram1493_right_eq box27686_24_gram1494_checked box27686_24_gram1495_checked

private def box27686_24_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1492_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b352b73252b6b265b2a3ba83b783b573b3a9b398b7839873a273a9409740b398b79497a390a38793a98398735273a073a34140313270a940974087a38793537143717031))).map Grid.toRows)
private def box27686_24_gram1496_run0 : Option (Grid 12) := box27686_24_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1496_run0_eq : (box27686_24_gram1492_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b352b73252b6b265b2a3ba83b783b573b3a9b398b7839873a273a9409740b398b79497a390a38793a98398735273a073a34140313270a940974087a38793537143717031)) = box27686_24_gram1496_run0 := by decide +kernel

private def box27686_24_gram1496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1496_run0.bind (run row27686Orientation.signs 6 0xb265b573b253b562b352b732))).map Grid.toRows)
private def box27686_24_gram1496_run32 : Option (Grid 12) := box27686_24_gram1496_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1496_run32_eq : (box27686_24_gram1496_run0.bind (run row27686Orientation.signs 6 0xb265b573b253b562b352b732)) = box27686_24_gram1496_run32 := by decide +kernel

private theorem box27686_24_gram1496_run : box27686_24_gram1492_right.bind (run row27686Orientation.signs 38 0xb265b573b253b562b352b73252b6b265b2a3ba83b783b573b3a9b398b7839873a273a9409740b398b79497a390a38793a98398735273a073a34140313270a940974087a38793537143717031) = box27686_24_gram1496_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb265b573b253b562b352b73252b6b265b2a3ba83b783b573b3a9b398b7839873a273a9409740b398b79497a390a38793a98398735273a073a34140313270a940974087a38793537143717031 box27686_24_gram1496_run0_eq (box27686_24_gram1496_run32_eq)

def box27686_24_gram1496 : Tree 12 := .close 38 0xb265b573b253b562b352b73252b6b265b2a3ba83b783b573b3a9b398b7839873a273a9409740b398b79497a390a38793a98398735273a073a34140313270a940974087a38793537143717031
private theorem box27686_24_gram1496_checked : box27686_24_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1492_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1496_run (by decide +kernel)

def box27686_24_gram1492 : Tree 12 := .split 15 0x90a3a940984097408493a9839273a073a3414031984084a775a1a4714371 3 7 (25173532746442) box27686_24_gram1493 box27686_24_gram1496
private theorem box27686_24_gram1492_checked : box27686_24_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1490_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1492_run box27686_24_gram1492_left_eq box27686_24_gram1492_right_eq box27686_24_gram1493_checked box27686_24_gram1496_checked

def box27686_24_gram1490 : Tree 12 := .split 8 0x84a787a38073a34187a38493a471a051 1 7 (-106133392324147) box27686_24_gram1491 box27686_24_gram1492
private theorem box27686_24_gram1490_checked : box27686_24_gram1490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1489_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1490_run box27686_24_gram1490_left_eq box27686_24_gram1490_right_eq box27686_24_gram1491_checked box27686_24_gram1492_checked

private def box27686_24_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1489_right.bind (run row27686Orientation.signs 7 0x927332a084a787a3a273a051a341))).map Grid.toRows)
private def box27686_24_gram1497_run0 : Option (Grid 12) := box27686_24_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1497_run0_eq : (box27686_24_gram1489_right.bind (run row27686Orientation.signs 7 0x927332a084a787a3a273a051a341)) = box27686_24_gram1497_run0 := by decide +kernel

private theorem box27686_24_gram1497_run : box27686_24_gram1489_right.bind (run row27686Orientation.signs 7 0x927332a084a787a3a273a051a341) = box27686_24_gram1497_run0 :=
  box27686_24_gram1497_run0_eq

private def box27686_24_gram1497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1497_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1497_left : Option (Grid 12) := box27686_24_gram1497_leftRows.map Grid.ofRows
private theorem box27686_24_gram1497_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1497_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1497_left := by decide +kernel

private def box27686_24_gram1497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1497_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1497_right : Option (Grid 12) := box27686_24_gram1497_rightRows.map Grid.ofRows
private theorem box27686_24_gram1497_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1497_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1497_right := by decide +kernel

private def box27686_24_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1497_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27397408793ba83907332a0b3989873a27332a0974061a5a67587a375a390a3a983a273a073a3414031a9409840a073807375a1a4718471537143717031))).map Grid.toRows)
private def box27686_24_gram1498_run0 : Option (Grid 12) := box27686_24_gram1498_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1498_run0_eq : (box27686_24_gram1497_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27397408793ba83907332a0b3989873a27332a0974061a5a67587a375a390a3a983a273a073a3414031a9409840a073807375a1a4718471537143717031)) = box27686_24_gram1498_run0 := by decide +kernel

private def box27686_24_gram1498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1498_run0.bind (run row27686Orientation.signs 3 0xa27332a0a273))).map Grid.toRows)
private def box27686_24_gram1498_run32 : Option (Grid 12) := box27686_24_gram1498_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1498_run32_eq : (box27686_24_gram1498_run0.bind (run row27686Orientation.signs 3 0xa27332a0a273)) = box27686_24_gram1498_run32 := by decide +kernel

private theorem box27686_24_gram1498_run : box27686_24_gram1497_left.bind (run row27686Orientation.signs 35 0xa27332a0a27332a0a27397408793ba83907332a0b3989873a27332a0974061a5a67587a375a390a3a983a273a073a3414031a9409840a073807375a1a4718471537143717031) = box27686_24_gram1498_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa27332a0a27332a0a27397408793ba83907332a0b3989873a27332a0974061a5a67587a375a390a3a983a273a073a3414031a9409840a073807375a1a4718471537143717031 box27686_24_gram1498_run0_eq (box27686_24_gram1498_run32_eq)

private def box27686_24_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1498_run32 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1498_left : Option (Grid 12) := box27686_24_gram1498_leftRows.map Grid.ofRows
private theorem box27686_24_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1498_run32 0 0 3 7 (25173532746442) false = box27686_24_gram1498_left := by decide +kernel

private def box27686_24_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1498_run32 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1498_right : Option (Grid 12) := box27686_24_gram1498_rightRows.map Grid.ofRows
private theorem box27686_24_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1498_run32 0 0 3 7 (25173532746442) true = box27686_24_gram1498_right := by decide +kernel

private def box27686_24_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1498_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b78153718271a940b7a8b398b198b1938193ba83987391734031327097409140b39887a387939873907343717031))).map Grid.toRows)
private def box27686_24_gram1499_run0 : Option (Grid 12) := box27686_24_gram1499_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1499_run0_eq : (box27686_24_gram1498_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b78153718271a940b7a8b398b198b1938193ba83987391734031327097409140b39887a387939873907343717031)) = box27686_24_gram1499_run0 := by decide +kernel

private def box27686_24_gram1499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1499_run0.bind (run row27686Orientation.signs 6 0xb753b562b732b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_24_gram1499_run32 : Option (Grid 12) := box27686_24_gram1499_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1499_run32_eq : (box27686_24_gram1499_run0.bind (run row27686Orientation.signs 6 0xb753b562b732b3a9a9b8b7a8)) = box27686_24_gram1499_run32 := by decide +kernel

private theorem box27686_24_gram1499_run : box27686_24_gram1498_left.bind (run row27686Orientation.signs 38 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b78153718271a940b7a8b398b198b1938193ba83987391734031327097409140b39887a387939873907343717031) = box27686_24_gram1499_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b78153718271a940b7a8b398b198b1938193ba83987391734031327097409140b39887a387939873907343717031 box27686_24_gram1499_run0_eq (box27686_24_gram1499_run32_eq)

def box27686_24_gram1499 : Tree 12 := .close 38 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b78153718271a940b7a8b398b198b1938193ba83987391734031327097409140b39887a387939873907343717031
private theorem box27686_24_gram1499_checked : box27686_24_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1498_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1499_run (by decide +kernel)

private def box27686_24_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1498_right.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793ba839873b573a27392735273217390735371a3414031a62132a0a9409740b7a8b39887a375a38793b7839873a2732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_24_gram1500_run0 : Option (Grid 12) := box27686_24_gram1500_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1500_run0_eq : (box27686_24_gram1498_right.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793ba839873b573a27392735273217390735371a3414031a62132a0a9409740b7a8b39887a375a38793b7839873a2732173a07390735371437132717531703132a0)) = box27686_24_gram1500_run0 := by decide +kernel

private def box27686_24_gram1500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1500_run0.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793))).map Grid.toRows)
private def box27686_24_gram1500_run32 : Option (Grid 12) := box27686_24_gram1500_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1500_run32_eq : (box27686_24_gram1500_run0.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793)) = box27686_24_gram1500_run32 := by decide +kernel

private def box27686_24_gram1500_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1500_run32.bind (run row27686Orientation.signs 1 0xb182))).map Grid.toRows)
private def box27686_24_gram1500_run64 : Option (Grid 12) := box27686_24_gram1500_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1500_run64_eq : (box27686_24_gram1500_run32.bind (run row27686Orientation.signs 1 0xb182)) = box27686_24_gram1500_run64 := by decide +kernel

private theorem box27686_24_gram1500_run : box27686_24_gram1498_right.bind (run row27686Orientation.signs 65 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793ba839873b573a27392735273217390735371a3414031a62132a0a9409740b7a8b39887a375a38793b7839873a2732173a07390735371437132717531703132a0) = box27686_24_gram1500_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793ba839873b573a27392735273217390735371a3414031a62132a0a9409740b7a8b39887a375a38793b7839873a2732173a07390735371437132717531703132a0 box27686_24_gram1500_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793 box27686_24_gram1500_run32_eq (box27686_24_gram1500_run64_eq))

def box27686_24_gram1500 : Tree 12 := .close 65 0xb182b16282b1b261b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5a675b26587a375a392a38793ba839873b573a27392735273217390735371a3414031a62132a0a9409740b7a8b39887a375a38793b7839873a2732173a07390735371437132717531703132a0
private theorem box27686_24_gram1500_checked : box27686_24_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1498_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1500_run (by decide +kernel)

def box27686_24_gram1498 : Tree 12 := .split 35 0xa27332a0a27332a0a27397408793ba83907332a0b3989873a27332a0974061a5a67587a375a390a3a983a273a073a3414031a9409840a073807375a1a4718471537143717031 3 7 (25173532746442) box27686_24_gram1499 box27686_24_gram1500
private theorem box27686_24_gram1498_checked : box27686_24_gram1498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1497_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1498_run box27686_24_gram1498_left_eq box27686_24_gram1498_right_eq box27686_24_gram1499_checked box27686_24_gram1500_checked

private def box27686_24_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1497_right.bind (run row27686Orientation.signs 15 0x90a35371a3414031a940984061a5a675a073807375a1a471847143717031))).map Grid.toRows)
private def box27686_24_gram1501_run0 : Option (Grid 12) := box27686_24_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1501_run0_eq : (box27686_24_gram1497_right.bind (run row27686Orientation.signs 15 0x90a35371a3414031a940984061a5a675a073807375a1a471847143717031)) = box27686_24_gram1501_run0 := by decide +kernel

private theorem box27686_24_gram1501_run : box27686_24_gram1497_right.bind (run row27686Orientation.signs 15 0x90a35371a3414031a940984061a5a675a073807375a1a471847143717031) = box27686_24_gram1501_run0 :=
  box27686_24_gram1501_run0_eq

private def box27686_24_gram1501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1501_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1501_left : Option (Grid 12) := box27686_24_gram1501_leftRows.map Grid.ofRows
private theorem box27686_24_gram1501_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1501_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1501_left := by decide +kernel

private def box27686_24_gram1501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1501_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1501_right : Option (Grid 12) := box27686_24_gram1501_rightRows.map Grid.ofRows
private theorem box27686_24_gram1501_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1501_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1501_right := by decide +kernel

private def box27686_24_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1501_left.bind (run row27686Orientation.signs 32 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a9409740b7a8b26592a390a38793ba83b573a940b7a8b398ba83b78398739740b39890a387939873a2735273a073a34140313270a940974087a375a3a07343717031))).map Grid.toRows)
private def box27686_24_gram1502_run0 : Option (Grid 12) := box27686_24_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1502_run0_eq : (box27686_24_gram1501_left.bind (run row27686Orientation.signs 32 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a9409740b7a8b26592a390a38793ba83b573a940b7a8b398ba83b78398739740b39890a387939873a2735273a073a34140313270a940974087a375a3a07343717031)) = box27686_24_gram1502_run0 := by decide +kernel

private def box27686_24_gram1502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1502_run0.bind (run row27686Orientation.signs 32 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a940))).map Grid.toRows)
private def box27686_24_gram1502_run32 : Option (Grid 12) := box27686_24_gram1502_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1502_run32_eq : (box27686_24_gram1502_run0.bind (run row27686Orientation.signs 32 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a940)) = box27686_24_gram1502_run32 := by decide +kernel

private def box27686_24_gram1502_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1502_run32.bind (run row27686Orientation.signs 4 0xb793b753b5629740))).map Grid.toRows)
private def box27686_24_gram1502_run64 : Option (Grid 12) := box27686_24_gram1502_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1502_run64_eq : (box27686_24_gram1502_run32.bind (run row27686Orientation.signs 4 0xb793b753b5629740)) = box27686_24_gram1502_run64 := by decide +kernel

private theorem box27686_24_gram1502_run : box27686_24_gram1501_left.bind (run row27686Orientation.signs 68 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a9409740b7a8b26592a390a38793ba83b573a940b7a8b398ba83b78398739740b39890a387939873a2735273a073a34140313270a940974087a375a3a07343717031) = box27686_24_gram1502_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a9409740b7a8b26592a390a38793ba83b573a940b7a8b398ba83b78398739740b39890a387939873a2735273a073a34140313270a940974087a375a3a07343717031 box27686_24_gram1502_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a940 box27686_24_gram1502_run32_eq (box27686_24_gram1502_run64_eq))

def box27686_24_gram1502 : Tree 12 := .close 68 0xb793b753b5629740b2a852b6b375b26590a3ba93b573b732a9b8b7a8b2a8b398b375b265b5738273ba92b79292a0a9409740b7a8b26592a390a387939873b573ba92b79292a0a9409740b7a8b26592a390a38793ba83b573a940b7a8b398ba83b78398739740b39890a387939873a2735273a073a34140313270a940974087a375a3a07343717031
private theorem box27686_24_gram1502_checked : box27686_24_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1501_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1502_run (by decide +kernel)

private def box27686_24_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1501_right.bind (run row27686Orientation.signs 32 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a9409140b7a8b39861a575a38793ba83b7839873a6219740b398a67587a390a387939873a27321735371a341403132a03270a940974087a375a3a073537143717031))).map Grid.toRows)
private def box27686_24_gram1503_run0 : Option (Grid 12) := box27686_24_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1503_run0_eq : (box27686_24_gram1501_right.bind (run row27686Orientation.signs 32 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a9409140b7a8b39861a575a38793ba83b7839873a6219740b398a67587a390a387939873a27321735371a341403132a03270a940974087a375a3a073537143717031)) = box27686_24_gram1503_run0 := by decide +kernel

private def box27686_24_gram1503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1503_run0.bind (run row27686Orientation.signs 32 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a940))).map Grid.toRows)
private def box27686_24_gram1503_run32 : Option (Grid 12) := box27686_24_gram1503_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1503_run32_eq : (box27686_24_gram1503_run0.bind (run row27686Orientation.signs 32 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a940)) = box27686_24_gram1503_run32 := by decide +kernel

private def box27686_24_gram1503_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1503_run32.bind (run row27686Orientation.signs 13 0x95b6b586b5739573b792967185718621762192a0a940974086b9))).map Grid.toRows)
private def box27686_24_gram1503_run64 : Option (Grid 12) := box27686_24_gram1503_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1503_run64_eq : (box27686_24_gram1503_run32.bind (run row27686Orientation.signs 13 0x95b6b586b5739573b792967185718621762192a0a940974086b9)) = box27686_24_gram1503_run64 := by decide +kernel

private theorem box27686_24_gram1503_run : box27686_24_gram1501_right.bind (run row27686Orientation.signs 77 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a9409140b7a8b39861a575a38793ba83b7839873a6219740b398a67587a390a387939873a27321735371a341403132a03270a940974087a375a3a073537143717031) = box27686_24_gram1503_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a9409140b7a8b39861a575a38793ba83b7839873a6219740b398a67587a390a387939873a27321735371a341403132a03270a940974087a375a3a073537143717031 box27686_24_gram1503_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a940 box27686_24_gram1503_run32_eq (box27686_24_gram1503_run64_eq))

def box27686_24_gram1503 : Tree 12 := .close 77 0x95b6b586b5739573b792967185718621762192a0a940974086b996b8b7a896a561a5ba65b265b5739573b79296719571a621862192a09140b7a861a5a675b26575a392a390a38193ba83b57382735273917376a25371a621a9409140b7a8b39861a575a38793ba83b7839873a6219740b398a67587a390a387939873a27321735371a341403132a03270a940974087a375a3a073537143717031
private theorem box27686_24_gram1503_checked : box27686_24_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1501_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1503_run (by decide +kernel)

def box27686_24_gram1501 : Tree 12 := .split 15 0x90a35371a3414031a940984061a5a675a073807375a1a471847143717031 3 7 (25173532746442) box27686_24_gram1502 box27686_24_gram1503
private theorem box27686_24_gram1501_checked : box27686_24_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1497_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1501_run box27686_24_gram1501_left_eq box27686_24_gram1501_right_eq box27686_24_gram1502_checked box27686_24_gram1503_checked

def box27686_24_gram1497 : Tree 12 := .split 7 0x927332a084a787a3a273a051a341 1 7 (-106133392324147) box27686_24_gram1498 box27686_24_gram1501
private theorem box27686_24_gram1497_checked : box27686_24_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1489_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1497_run box27686_24_gram1497_left_eq box27686_24_gram1497_right_eq box27686_24_gram1498_checked box27686_24_gram1501_checked

def box27686_24_gram1489 : Tree 12 := .split 6 0x954140313270914343717031 1 10 (151587809946824) box27686_24_gram1490 box27686_24_gram1497
private theorem box27686_24_gram1489_checked : box27686_24_gram1489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1488_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1489_run box27686_24_gram1489_left_eq box27686_24_gram1489_right_eq box27686_24_gram1490_checked box27686_24_gram1497_checked

private def box27686_24_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1488_right.bind (run row27686Orientation.signs 6 0x954140319173914343717031))).map Grid.toRows)
private def box27686_24_gram1504_run0 : Option (Grid 12) := box27686_24_gram1504_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1504_run0_eq : (box27686_24_gram1488_right.bind (run row27686Orientation.signs 6 0x954140319173914343717031)) = box27686_24_gram1504_run0 := by decide +kernel

private theorem box27686_24_gram1504_run : box27686_24_gram1488_right.bind (run row27686Orientation.signs 6 0x954140319173914343717031) = box27686_24_gram1504_run0 :=
  box27686_24_gram1504_run0_eq

private def box27686_24_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1504_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1504_left : Option (Grid 12) := box27686_24_gram1504_leftRows.map Grid.ofRows
private theorem box27686_24_gram1504_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1504_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1504_left := by decide +kernel

private def box27686_24_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1504_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1504_right : Option (Grid 12) := box27686_24_gram1504_rightRows.map Grid.ofRows
private theorem box27686_24_gram1504_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1504_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1504_right := by decide +kernel

private def box27686_24_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1504_left.bind (run row27686Orientation.signs 15 0x84a7879398409740849398408493984084a78493807387a3a341a471a051))).map Grid.toRows)
private def box27686_24_gram1505_run0 : Option (Grid 12) := box27686_24_gram1505_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1505_run0_eq : (box27686_24_gram1504_left.bind (run row27686Orientation.signs 15 0x84a7879398409740849398408493984084a78493807387a3a341a471a051)) = box27686_24_gram1505_run0 := by decide +kernel

private theorem box27686_24_gram1505_run : box27686_24_gram1504_left.bind (run row27686Orientation.signs 15 0x84a7879398409740849398408493984084a78493807387a3a341a471a051) = box27686_24_gram1505_run0 :=
  box27686_24_gram1505_run0_eq

private def box27686_24_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1505_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1505_left : Option (Grid 12) := box27686_24_gram1505_leftRows.map Grid.ofRows
private theorem box27686_24_gram1505_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1505_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1505_left := by decide +kernel

private def box27686_24_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1505_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1505_right : Option (Grid 12) := box27686_24_gram1505_rightRows.map Grid.ofRows
private theorem box27686_24_gram1505_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1505_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1505_right := by decide +kernel

private def box27686_24_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1505_left.bind (run row27686Orientation.signs 19 0x941040a991a490a4917497a390a3a493a9839873a073a341a940984097408073a47143717031))).map Grid.toRows)
private def box27686_24_gram1506_run0 : Option (Grid 12) := box27686_24_gram1506_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1506_run0_eq : (box27686_24_gram1505_left.bind (run row27686Orientation.signs 19 0x941040a991a490a4917497a390a3a493a9839873a073a341a940984097408073a47143717031)) = box27686_24_gram1506_run0 := by decide +kernel

private theorem box27686_24_gram1506_run : box27686_24_gram1505_left.bind (run row27686Orientation.signs 19 0x941040a991a490a4917497a390a3a493a9839873a073a341a940984097408073a47143717031) = box27686_24_gram1506_run0 :=
  box27686_24_gram1506_run0_eq

def box27686_24_gram1506 : Tree 12 := .close 19 0x941040a991a490a4917497a390a3a493a9839873a073a341a940984097408073a47143717031
private theorem box27686_24_gram1506_checked : box27686_24_gram1506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1505_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1506_run (by decide +kernel)

private def box27686_24_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1505_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b7327532b78132a0b3a9b7a852b6b265b2a38793b573a2735273ba81b78132a0a940b7a8b1988193ba83b1839873a27397409140b3a9b39890a387938193987332a0a94097409140917497a387a390a3a9839873a273a0735371a34140313270a94098409740a07375a1a471847143717031))).map Grid.toRows)
private def box27686_24_gram1507_run0 : Option (Grid 12) := box27686_24_gram1507_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1507_run0_eq : (box27686_24_gram1505_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b7327532b78132a0b3a9b7a852b6b265b2a38793b573a2735273ba81b78132a0a940b7a8b1988193ba83b1839873a27397409140b3a9b39890a387938193987332a0a94097409140917497a387a390a3a9839873a273a0735371a34140313270a94098409740a07375a1a471847143717031)) = box27686_24_gram1507_run0 := by decide +kernel

private def box27686_24_gram1507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1507_run0.bind (run row27686Orientation.signs 30 0xb265b573b273b753b562b7327532b78132a0b3a9b7a852b6b265b2a38793b573a2735273ba81b78132a0a940b7a8b1988193ba83b1839873a2739740))).map Grid.toRows)
private def box27686_24_gram1507_run32 : Option (Grid 12) := box27686_24_gram1507_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1507_run32_eq : (box27686_24_gram1507_run0.bind (run row27686Orientation.signs 30 0xb265b573b273b753b562b7327532b78132a0b3a9b7a852b6b265b2a38793b573a2735273ba81b78132a0a940b7a8b1988193ba83b1839873a2739740)) = box27686_24_gram1507_run32 := by decide +kernel

private theorem box27686_24_gram1507_run : box27686_24_gram1505_right.bind (run row27686Orientation.signs 62 0xb265b573b273b753b562b7327532b78132a0b3a9b7a852b6b265b2a38793b573a2735273ba81b78132a0a940b7a8b1988193ba83b1839873a27397409140b3a9b39890a387938193987332a0a94097409140917497a387a390a3a9839873a273a0735371a34140313270a94098409740a07375a1a471847143717031) = box27686_24_gram1507_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb265b573b273b753b562b7327532b78132a0b3a9b7a852b6b265b2a38793b573a2735273ba81b78132a0a940b7a8b1988193ba83b1839873a27397409140b3a9b39890a387938193987332a0a94097409140917497a387a390a3a9839873a273a0735371a34140313270a94098409740a07375a1a471847143717031 box27686_24_gram1507_run0_eq (box27686_24_gram1507_run32_eq)

def box27686_24_gram1507 : Tree 12 := .close 62 0xb265b573b273b753b562b7327532b78132a0b3a9b7a852b6b265b2a38793b573a2735273ba81b78132a0a940b7a8b1988193ba83b1839873a27397409140b3a9b39890a387938193987332a0a94097409140917497a387a390a3a9839873a273a0735371a34140313270a94098409740a07375a1a471847143717031
private theorem box27686_24_gram1507_checked : box27686_24_gram1507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1505_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1507_run (by decide +kernel)

def box27686_24_gram1505 : Tree 12 := .split 15 0x84a7879398409740849398408493984084a78493807387a3a341a471a051 1 7 (-106133392324147) box27686_24_gram1506 box27686_24_gram1507
private theorem box27686_24_gram1505_checked : box27686_24_gram1505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1504_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1505_run box27686_24_gram1505_left_eq box27686_24_gram1505_right_eq box27686_24_gram1506_checked box27686_24_gram1507_checked

private def box27686_24_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1504_right.bind (run row27686Orientation.signs 22 0xa27332a0a27332a0a27332a0984075a38493a2735371a3413270984084a787a375a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_24_gram1508_run0 : Option (Grid 12) := box27686_24_gram1508_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1508_run0_eq : (box27686_24_gram1504_right.bind (run row27686Orientation.signs 22 0xa27332a0a27332a0a27332a0984075a38493a2735371a3413270984084a787a375a380a3a073a471a051a341)) = box27686_24_gram1508_run0 := by decide +kernel

private theorem box27686_24_gram1508_run : box27686_24_gram1504_right.bind (run row27686Orientation.signs 22 0xa27332a0a27332a0a27332a0984075a38493a2735371a3413270984084a787a375a380a3a073a471a051a341) = box27686_24_gram1508_run0 :=
  box27686_24_gram1508_run0_eq

private def box27686_24_gram1508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1508_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1508_left : Option (Grid 12) := box27686_24_gram1508_leftRows.map Grid.ofRows
private theorem box27686_24_gram1508_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1508_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1508_left := by decide +kernel

private def box27686_24_gram1508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1508_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1508_right : Option (Grid 12) := box27686_24_gram1508_rightRows.map Grid.ofRows
private theorem box27686_24_gram1508_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1508_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1508_right := by decide +kernel

private def box27686_24_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1508_left.bind (run row27686Orientation.signs 32 0x98b698739673637186217621632132a0974086b996a561a5819398739573a2738273917321739073a62132a0a94097409540914061a5a67587a375a390a370a3a983a2732173a073a653765363525371a34154315031403132a075a3a2735273a0736372a4715371437132717531703132a0))).map Grid.toRows)
private def box27686_24_gram1509_run0 : Option (Grid 12) := box27686_24_gram1509_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1509_run0_eq : (box27686_24_gram1508_left.bind (run row27686Orientation.signs 32 0x98b698739673637186217621632132a0974086b996a561a5819398739573a2738273917321739073a62132a0a94097409540914061a5a67587a375a390a370a3a983a2732173a073a653765363525371a34154315031403132a075a3a2735273a0736372a4715371437132717531703132a0)) = box27686_24_gram1509_run0 := by decide +kernel

private def box27686_24_gram1509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1509_run0.bind (run row27686Orientation.signs 25 0x98b698739673637186217621632132a0974086b996a561a5819398739573a2738273917321739073a62132a0a94097409540))).map Grid.toRows)
private def box27686_24_gram1509_run32 : Option (Grid 12) := box27686_24_gram1509_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1509_run32_eq : (box27686_24_gram1509_run0.bind (run row27686Orientation.signs 25 0x98b698739673637186217621632132a0974086b996a561a5819398739573a2738273917321739073a62132a0a94097409540)) = box27686_24_gram1509_run32 := by decide +kernel

private theorem box27686_24_gram1509_run : box27686_24_gram1508_left.bind (run row27686Orientation.signs 57 0x98b698739673637186217621632132a0974086b996a561a5819398739573a2738273917321739073a62132a0a94097409540914061a5a67587a375a390a370a3a983a2732173a073a653765363525371a34154315031403132a075a3a2735273a0736372a4715371437132717531703132a0) = box27686_24_gram1509_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b698739673637186217621632132a0974086b996a561a5819398739573a2738273917321739073a62132a0a94097409540914061a5a67587a375a390a370a3a983a2732173a073a653765363525371a34154315031403132a075a3a2735273a0736372a4715371437132717531703132a0 box27686_24_gram1509_run0_eq (box27686_24_gram1509_run32_eq)

def box27686_24_gram1509 : Tree 12 := .close 57 0x98b698739673637186217621632132a0974086b996a561a5819398739573a2738273917321739073a62132a0a94097409540914061a5a67587a375a390a370a3a983a2732173a073a653765363525371a34154315031403132a075a3a2735273a0736372a4715371437132717531703132a0
private theorem box27686_24_gram1509_checked : box27686_24_gram1509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1508_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1509_run (by decide +kernel)

private def box27686_24_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1508_right.bind (run row27686Orientation.signs 32 0x63a996b898b69671a62186217621632132a0a94086b961a590a3819398739673a2738273917321739671a6217621632132a0a9409740914061a5a27376a2a62161a5a62161a52173a62132a0a273217332a087a390a3a273a073a341403132a0a94061a5a675a273637275a1a47163714371703132a0))).map Grid.toRows)
private def box27686_24_gram1510_run0 : Option (Grid 12) := box27686_24_gram1510_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1510_run0_eq : (box27686_24_gram1508_right.bind (run row27686Orientation.signs 32 0x63a996b898b69671a62186217621632132a0a94086b961a590a3819398739673a2738273917321739671a6217621632132a0a9409740914061a5a27376a2a62161a5a62161a52173a62132a0a273217332a087a390a3a273a073a341403132a0a94061a5a675a273637275a1a47163714371703132a0)) = box27686_24_gram1510_run0 := by decide +kernel

private def box27686_24_gram1510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1510_run0.bind (run row27686Orientation.signs 27 0x63a996b898b69671a62186217621632132a0a94086b961a590a3819398739673a2738273917321739671a6217621632132a0a9409740))).map Grid.toRows)
private def box27686_24_gram1510_run32 : Option (Grid 12) := box27686_24_gram1510_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1510_run32_eq : (box27686_24_gram1510_run0.bind (run row27686Orientation.signs 27 0x63a996b898b69671a62186217621632132a0a94086b961a590a3819398739673a2738273917321739671a6217621632132a0a9409740)) = box27686_24_gram1510_run32 := by decide +kernel

private theorem box27686_24_gram1510_run : box27686_24_gram1508_right.bind (run row27686Orientation.signs 59 0x63a996b898b69671a62186217621632132a0a94086b961a590a3819398739673a2738273917321739671a6217621632132a0a9409740914061a5a27376a2a62161a5a62161a52173a62132a0a273217332a087a390a3a273a073a341403132a0a94061a5a675a273637275a1a47163714371703132a0) = box27686_24_gram1510_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63a996b898b69671a62186217621632132a0a94086b961a590a3819398739673a2738273917321739671a6217621632132a0a9409740914061a5a27376a2a62161a5a62161a52173a62132a0a273217332a087a390a3a273a073a341403132a0a94061a5a675a273637275a1a47163714371703132a0 box27686_24_gram1510_run0_eq (box27686_24_gram1510_run32_eq)

def box27686_24_gram1510 : Tree 12 := .close 59 0x63a996b898b69671a62186217621632132a0a94086b961a590a3819398739673a2738273917321739671a6217621632132a0a9409740914061a5a27376a2a62161a5a62161a52173a62132a0a273217332a087a390a3a273a073a341403132a0a94061a5a675a273637275a1a47163714371703132a0
private theorem box27686_24_gram1510_checked : box27686_24_gram1510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1508_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1510_run (by decide +kernel)

def box27686_24_gram1508 : Tree 12 := .split 22 0xa27332a0a27332a0a27332a0984075a38493a2735371a3413270984084a787a375a380a3a073a471a051a341 1 7 (-106133392324147) box27686_24_gram1509 box27686_24_gram1510
private theorem box27686_24_gram1508_checked : box27686_24_gram1508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1504_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1508_run box27686_24_gram1508_left_eq box27686_24_gram1508_right_eq box27686_24_gram1509_checked box27686_24_gram1510_checked

def box27686_24_gram1504 : Tree 12 := .split 6 0x954140319173914343717031 1 10 (151587809946824) box27686_24_gram1505 box27686_24_gram1508
private theorem box27686_24_gram1504_checked : box27686_24_gram1504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1488_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1504_run box27686_24_gram1504_left_eq box27686_24_gram1504_right_eq box27686_24_gram1505_checked box27686_24_gram1508_checked

def box27686_24_gram1488 : Tree 12 := .split 9 0x98a397a3a940a073a051a341507375a1a471 3 7 (31084252076401) box27686_24_gram1489 box27686_24_gram1504
theorem box27686_24_gram1488_checked : box27686_24_gram1488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1476_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1488_run box27686_24_gram1488_left_eq box27686_24_gram1488_right_eq box27686_24_gram1489_checked box27686_24_gram1504_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
