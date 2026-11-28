module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1592_left.bind (run row27686Orientation.signs 4 0x954187a391434371))).map Grid.toRows)
private def box27686_25_gram1593_run0 : Option (Grid 12) := box27686_25_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1593_run0_eq : (box27686_25_gram1592_left.bind (run row27686Orientation.signs 4 0x954187a391434371)) = box27686_25_gram1593_run0 := by decide +kernel

private theorem box27686_25_gram1593_run : box27686_25_gram1592_left.bind (run row27686Orientation.signs 4 0x954187a391434371) = box27686_25_gram1593_run0 :=
  box27686_25_gram1593_run0_eq

private def box27686_25_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1593_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1593_left : Option (Grid 12) := box27686_25_gram1593_leftRows.map Grid.ofRows
private theorem box27686_25_gram1593_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1593_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1593_left := by decide +kernel

private def box27686_25_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1593_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1593_right : Option (Grid 12) := box27686_25_gram1593_rightRows.map Grid.ofRows
private theorem box27686_25_gram1593_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1593_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1593_right := by decide +kernel

private def box27686_25_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1593_left.bind (run row27686Orientation.signs 21 0xb78387939873974090739840974084a787a38493a34140313270981080735073914375a1a47143717031))).map Grid.toRows)
private def box27686_25_gram1594_run0 : Option (Grid 12) := box27686_25_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1594_run0_eq : (box27686_25_gram1593_left.bind (run row27686Orientation.signs 21 0xb78387939873974090739840974084a787a38493a34140313270981080735073914375a1a47143717031)) = box27686_25_gram1594_run0 := by decide +kernel

private theorem box27686_25_gram1594_run : box27686_25_gram1593_left.bind (run row27686Orientation.signs 21 0xb78387939873974090739840974084a787a38493a34140313270981080735073914375a1a47143717031) = box27686_25_gram1594_run0 :=
  box27686_25_gram1594_run0_eq

private def box27686_25_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1594_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1594_left : Option (Grid 12) := box27686_25_gram1594_leftRows.map Grid.ofRows
private theorem box27686_25_gram1594_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1594_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1594_left := by decide +kernel

private def box27686_25_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1594_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1594_right : Option (Grid 12) := box27686_25_gram1594_rightRows.map Grid.ofRows
private theorem box27686_25_gram1594_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1594_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1594_right := by decide +kernel

private def box27686_25_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1594_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b781b3a9b398b19852b698a3b7a3b2a3b793b1938193ba839873b573a273a34132a0a490a9409140b3a9b398b794917497a387a390a3a9835371a341a940a07375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1595_run0 : Option (Grid 12) := box27686_25_gram1595_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1595_run0_eq : (box27686_25_gram1594_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b781b3a9b398b19852b698a3b7a3b2a3b793b1938193ba839873b573a273a34132a0a490a9409140b3a9b398b794917497a387a390a3a9835371a341a940a07375a1a471a051a341)) = box27686_25_gram1595_run0 := by decide +kernel

private def box27686_25_gram1595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1595_run0.bind (run row27686Orientation.signs 9 0xb265b573b2735273b753b781b3a9b398b198))).map Grid.toRows)
private def box27686_25_gram1595_run32 : Option (Grid 12) := box27686_25_gram1595_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1595_run32_eq : (box27686_25_gram1595_run0.bind (run row27686Orientation.signs 9 0xb265b573b2735273b753b781b3a9b398b198)) = box27686_25_gram1595_run32 := by decide +kernel

private theorem box27686_25_gram1595_run : box27686_25_gram1594_left.bind (run row27686Orientation.signs 41 0xb265b573b2735273b753b781b3a9b398b19852b698a3b7a3b2a3b793b1938193ba839873b573a273a34132a0a490a9409140b3a9b398b794917497a387a390a3a9835371a341a940a07375a1a471a051a341) = box27686_25_gram1595_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b2735273b753b781b3a9b398b19852b698a3b7a3b2a3b793b1938193ba839873b573a273a34132a0a490a9409140b3a9b398b794917497a387a390a3a9835371a341a940a07375a1a471a051a341 box27686_25_gram1595_run0_eq (box27686_25_gram1595_run32_eq)

def box27686_25_gram1595 : Tree 12 := .close 41 0xb265b573b2735273b753b781b3a9b398b19852b698a3b7a3b2a3b793b1938193ba839873b573a273a34132a0a490a9409140b3a9b398b794917497a387a390a3a9835371a341a940a07375a1a471a051a341
private theorem box27686_25_gram1595_checked : box27686_25_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1594_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1595_run (by decide +kernel)

private def box27686_25_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1594_right.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a273ba8332a0b3989873a27332a061a5a67587a375a3a0735371a341a27375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1596_run0 : Option (Grid 12) := box27686_25_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1596_run0_eq : (box27686_25_gram1594_right.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a273ba8332a0b3989873a27332a061a5a67587a375a3a0735371a341a27375a1a471a051a341)) = box27686_25_gram1596_run0 := by decide +kernel

private theorem box27686_25_gram1596_run : box27686_25_gram1594_right.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a273ba8332a0b3989873a27332a061a5a67587a375a3a0735371a341a27375a1a471a051a341) = box27686_25_gram1596_run0 :=
  box27686_25_gram1596_run0_eq

private def box27686_25_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1596_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1596_left : Option (Grid 12) := box27686_25_gram1596_leftRows.map Grid.ofRows
private theorem box27686_25_gram1596_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1596_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1596_left := by decide +kernel

private def box27686_25_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1596_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1596_right : Option (Grid 12) := box27686_25_gram1596_rightRows.map Grid.ofRows
private theorem box27686_25_gram1596_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1596_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1596_right := by decide +kernel

private def box27686_25_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1596_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a27391739073403132a097409140b39887a39873a073907343717031))).map Grid.toRows)
private def box27686_25_gram1597_run0 : Option (Grid 12) := box27686_25_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1597_run0_eq : (box27686_25_gram1596_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a27391739073403132a097409140b39887a39873a073907343717031)) = box27686_25_gram1597_run0 := by decide +kernel

private def box27686_25_gram1597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1597_run0.bind (run row27686Orientation.signs 9 0xb753b562b732b3a9a9b8b7a8b2a852b6b265))).map Grid.toRows)
private def box27686_25_gram1597_run32 : Option (Grid 12) := box27686_25_gram1597_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1597_run32_eq : (box27686_25_gram1597_run0.bind (run row27686Orientation.signs 9 0xb753b562b732b3a9a9b8b7a8b2a852b6b265)) = box27686_25_gram1597_run32 := by decide +kernel

private theorem box27686_25_gram1597_run : box27686_25_gram1596_left.bind (run row27686Orientation.signs 41 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a27391739073403132a097409140b39887a39873a073907343717031) = box27686_25_gram1597_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a27391739073403132a097409140b39887a39873a073907343717031 box27686_25_gram1597_run0_eq (box27686_25_gram1597_run32_eq)

def box27686_25_gram1597 : Tree 12 := .close 41 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a27391739073403132a097409140b39887a39873a073907343717031
private theorem box27686_25_gram1597_checked : box27686_25_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1596_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1597_run (by decide +kernel)

private def box27686_25_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1596_right.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a387938493b7839873a2732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_25_gram1598_run0 : Option (Grid 12) := box27686_25_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1598_run0_eq : (box27686_25_gram1596_right.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a387938493b7839873a2732173a07390735371437132717531703132a0)) = box27686_25_gram1598_run0 := by decide +kernel

private def box27686_25_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1598_run0.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873))).map Grid.toRows)
private def box27686_25_gram1598_run32 : Option (Grid 12) := box27686_25_gram1598_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1598_run32_eq : (box27686_25_gram1598_run0.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873)) = box27686_25_gram1598_run32 := by decide +kernel

private def box27686_25_gram1598_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1598_run32.bind (run row27686Orientation.signs 9 0xb182b16282b1b261b2a8b198b1a561a5a675))).map Grid.toRows)
private def box27686_25_gram1598_run64 : Option (Grid 12) := box27686_25_gram1598_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1598_run64_eq : (box27686_25_gram1598_run32.bind (run row27686Orientation.signs 9 0xb182b16282b1b261b2a8b198b1a561a5a675)) = box27686_25_gram1598_run64 := by decide +kernel

private theorem box27686_25_gram1598_run : box27686_25_gram1596_right.bind (run row27686Orientation.signs 73 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a387938493b7839873a2732173a07390735371437132717531703132a0) = box27686_25_gram1598_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a387938493b7839873a2732173a07390735371437132717531703132a0 box27686_25_gram1598_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873 box27686_25_gram1598_run32_eq (box27686_25_gram1598_run64_eq))

def box27686_25_gram1598 : Tree 12 := .close 73 0xb182b16282b1b261b2a8b198b1a561a5a675b175ba65b184b7a375a381939873b573a273827391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a387938493b7839873a2732173a07390735371437132717531703132a0
private theorem box27686_25_gram1598_checked : box27686_25_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1596_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1598_run (by decide +kernel)

def box27686_25_gram1596 : Tree 12 := .split 23 0xa27332a0a27332a0a273ba8332a0b3989873a27332a061a5a67587a375a3a0735371a341a27375a1a471a051a341 3 7 (25587726577939) box27686_25_gram1597 box27686_25_gram1598
private theorem box27686_25_gram1596_checked : box27686_25_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1594_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1596_run box27686_25_gram1596_left_eq box27686_25_gram1596_right_eq box27686_25_gram1597_checked box27686_25_gram1598_checked

def box27686_25_gram1594 : Tree 12 := .split 21 0xb78387939873974090739840974084a787a38493a34140313270981080735073914375a1a47143717031 1 10 (151885685685651) box27686_25_gram1595 box27686_25_gram1596
private theorem box27686_25_gram1594_checked : box27686_25_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1593_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1594_run box27686_25_gram1594_left_eq box27686_25_gram1594_right_eq box27686_25_gram1595_checked box27686_25_gram1596_checked

private def box27686_25_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1593_right.bind (run row27686Orientation.signs 16 0x984084a787a384939273a34140313270981080735073914375a1a47143717031))).map Grid.toRows)
private def box27686_25_gram1599_run0 : Option (Grid 12) := box27686_25_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1599_run0_eq : (box27686_25_gram1593_right.bind (run row27686Orientation.signs 16 0x984084a787a384939273a34140313270981080735073914375a1a47143717031)) = box27686_25_gram1599_run0 := by decide +kernel

private theorem box27686_25_gram1599_run : box27686_25_gram1593_right.bind (run row27686Orientation.signs 16 0x984084a787a384939273a34140313270981080735073914375a1a47143717031) = box27686_25_gram1599_run0 :=
  box27686_25_gram1599_run0_eq

private def box27686_25_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1599_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1599_left : Option (Grid 12) := box27686_25_gram1599_leftRows.map Grid.ofRows
private theorem box27686_25_gram1599_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1599_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1599_left := by decide +kernel

private def box27686_25_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1599_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1599_right : Option (Grid 12) := box27686_25_gram1599_rightRows.map Grid.ofRows
private theorem box27686_25_gram1599_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1599_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1599_right := by decide +kernel

private def box27686_25_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1599_left.bind (run row27686Orientation.signs 5 0x9740a34175a1a471a051))).map Grid.toRows)
private def box27686_25_gram1600_run0 : Option (Grid 12) := box27686_25_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1600_run0_eq : (box27686_25_gram1599_left.bind (run row27686Orientation.signs 5 0x9740a34175a1a471a051)) = box27686_25_gram1600_run0 := by decide +kernel

private theorem box27686_25_gram1600_run : box27686_25_gram1599_left.bind (run row27686Orientation.signs 5 0x9740a34175a1a471a051) = box27686_25_gram1600_run0 :=
  box27686_25_gram1600_run0_eq

private def box27686_25_gram1600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1600_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1600_left : Option (Grid 12) := box27686_25_gram1600_leftRows.map Grid.ofRows
private theorem box27686_25_gram1600_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1600_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1600_left := by decide +kernel

private def box27686_25_gram1600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1600_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1600_right : Option (Grid 12) := box27686_25_gram1600_rightRows.map Grid.ofRows
private theorem box27686_25_gram1600_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1600_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1600_right := by decide +kernel

private def box27686_25_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1600_left.bind (run row27686Orientation.signs 20 0xb783a940b398879398739740b79497a390a3a98398736372a34140313270a94087a3879343717031))).map Grid.toRows)
private def box27686_25_gram1601_run0 : Option (Grid 12) := box27686_25_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1601_run0_eq : (box27686_25_gram1600_left.bind (run row27686Orientation.signs 20 0xb783a940b398879398739740b79497a390a3a98398736372a34140313270a94087a3879343717031)) = box27686_25_gram1601_run0 := by decide +kernel

private theorem box27686_25_gram1601_run : box27686_25_gram1600_left.bind (run row27686Orientation.signs 20 0xb783a940b398879398739740b79497a390a3a98398736372a34140313270a94087a3879343717031) = box27686_25_gram1601_run0 :=
  box27686_25_gram1601_run0_eq

private def box27686_25_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1601_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram1601_left : Option (Grid 12) := box27686_25_gram1601_leftRows.map Grid.ofRows
private theorem box27686_25_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1601_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram1601_left := by decide +kernel

private def box27686_25_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1601_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram1601_right : Option (Grid 12) := box27686_25_gram1601_rightRows.map Grid.ofRows
private theorem box27686_25_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1601_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram1601_right := by decide +kernel

private def box27686_25_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1601_left.bind (run row27686Orientation.signs 29 0x85b995b8b59885a498a395a3a9839873b5738573957154715371a341a9409740914084a797a387a38493a0739073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1602_run0 : Option (Grid 12) := box27686_25_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1602_run0_eq : (box27686_25_gram1601_left.bind (run row27686Orientation.signs 29 0x85b995b8b59885a498a395a3a9839873b5738573957154715371a341a9409740914084a797a387a38493a0739073914375a1a471a37143717031)) = box27686_25_gram1602_run0 := by decide +kernel

private theorem box27686_25_gram1602_run : box27686_25_gram1601_left.bind (run row27686Orientation.signs 29 0x85b995b8b59885a498a395a3a9839873b5738573957154715371a341a9409740914084a797a387a38493a0739073914375a1a471a37143717031) = box27686_25_gram1602_run0 :=
  box27686_25_gram1602_run0_eq

def box27686_25_gram1602 : Tree 12 := .close 29 0x85b995b8b59885a498a395a3a9839873b5738573957154715371a341a9409740914084a797a387a38493a0739073914375a1a471a37143717031
private theorem box27686_25_gram1602_checked : box27686_25_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1601_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1602_run (by decide +kernel)

private def box27686_25_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1601_right.bind (run row27686Orientation.signs 32 0xb253b3a2b382b562b532b261826186b9b3a9b2a8b19861a5b18496a3a9839873a2738273527381732173a653ba92967263525371a34192a032a03270a9409740a675b26597a387a392a390a38493b193a983b573a2735273a073914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram1603_run0 : Option (Grid 12) := box27686_25_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1603_run0_eq : (box27686_25_gram1601_right.bind (run row27686Orientation.signs 32 0xb253b3a2b382b562b532b261826186b9b3a9b2a8b19861a5b18496a3a9839873a2738273527381732173a653ba92967263525371a34192a032a03270a9409740a675b26597a387a392a390a38493b193a983b573a2735273a073914375a1a471a3716371537143717031)) = box27686_25_gram1603_run0 := by decide +kernel

private def box27686_25_gram1603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1603_run0.bind (run row27686Orientation.signs 21 0xb253b3a2b382b562b532b261826186b9b3a9b2a8b19861a5b18496a3a9839873a2738273527381732173))).map Grid.toRows)
private def box27686_25_gram1603_run32 : Option (Grid 12) := box27686_25_gram1603_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1603_run32_eq : (box27686_25_gram1603_run0.bind (run row27686Orientation.signs 21 0xb253b3a2b382b562b532b261826186b9b3a9b2a8b19861a5b18496a3a9839873a2738273527381732173)) = box27686_25_gram1603_run32 := by decide +kernel

private theorem box27686_25_gram1603_run : box27686_25_gram1601_right.bind (run row27686Orientation.signs 53 0xb253b3a2b382b562b532b261826186b9b3a9b2a8b19861a5b18496a3a9839873a2738273527381732173a653ba92967263525371a34192a032a03270a9409740a675b26597a387a392a390a38493b193a983b573a2735273a073914375a1a471a3716371537143717031) = box27686_25_gram1603_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb253b3a2b382b562b532b261826186b9b3a9b2a8b19861a5b18496a3a9839873a2738273527381732173a653ba92967263525371a34192a032a03270a9409740a675b26597a387a392a390a38493b193a983b573a2735273a073914375a1a471a3716371537143717031 box27686_25_gram1603_run0_eq (box27686_25_gram1603_run32_eq)

def box27686_25_gram1603 : Tree 12 := .close 53 0xb253b3a2b382b562b532b261826186b9b3a9b2a8b19861a5b18496a3a9839873a2738273527381732173a653ba92967263525371a34192a032a03270a9409740a675b26597a387a392a390a38493b193a983b573a2735273a073914375a1a471a3716371537143717031
private theorem box27686_25_gram1603_checked : box27686_25_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1601_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1603_run (by decide +kernel)

def box27686_25_gram1601 : Tree 12 := .split 20 0xb783a940b398879398739740b79497a390a3a98398736372a34140313270a94087a3879343717031 1 7 (-100851307866963) box27686_25_gram1602 box27686_25_gram1603
private theorem box27686_25_gram1601_checked : box27686_25_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1600_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1601_run box27686_25_gram1601_left_eq box27686_25_gram1601_right_eq box27686_25_gram1602_checked box27686_25_gram1603_checked

private def box27686_25_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1600_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573b732b781b3a9b7a8b198b265b2a38793b1938193ba83b5739173a94097409140b3a9b39890a3b7839873a940b398b79497a387a390a38793a9839873a2735273a073a34140313270a940974087a3879343717031))).map Grid.toRows)
private def box27686_25_gram1604_run0 : Option (Grid 12) := box27686_25_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1604_run0_eq : (box27686_25_gram1600_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573b732b781b3a9b7a8b198b265b2a38793b1938193ba83b5739173a94097409140b3a9b39890a3b7839873a940b398b79497a387a390a38793a9839873a2735273a073a34140313270a940974087a3879343717031)) = box27686_25_gram1604_run0 := by decide +kernel

private def box27686_25_gram1604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1604_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3ba73b573b732b781b3a9b7a8b198b265b2a38793b1938193))).map Grid.toRows)
private def box27686_25_gram1604_run32 : Option (Grid 12) := box27686_25_gram1604_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1604_run32_eq : (box27686_25_gram1604_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3ba73b573b732b781b3a9b7a8b198b265b2a38793b1938193)) = box27686_25_gram1604_run32 := by decide +kernel

private theorem box27686_25_gram1604_run : box27686_25_gram1600_right.bind (run row27686Orientation.signs 46 0x52b6b2a3ba73b573b732b781b3a9b7a8b198b265b2a38793b1938193ba83b5739173a94097409140b3a9b39890a3b7839873a940b398b79497a387a390a38793a9839873a2735273a073a34140313270a940974087a3879343717031) = box27686_25_gram1604_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b2a3ba73b573b732b781b3a9b7a8b198b265b2a38793b1938193ba83b5739173a94097409140b3a9b39890a3b7839873a940b398b79497a387a390a38793a9839873a2735273a073a34140313270a940974087a3879343717031 box27686_25_gram1604_run0_eq (box27686_25_gram1604_run32_eq)

def box27686_25_gram1604 : Tree 12 := .close 46 0x52b6b2a3ba73b573b732b781b3a9b7a8b198b265b2a38793b1938193ba83b5739173a94097409140b3a9b39890a3b7839873a940b398b79497a387a390a38793a9839873a2735273a073a34140313270a940974087a3879343717031
private theorem box27686_25_gram1604_checked : box27686_25_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1600_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1604_run (by decide +kernel)

def box27686_25_gram1600 : Tree 12 := .split 5 0x9740a34175a1a471a051 3 7 (25587726577939) box27686_25_gram1601 box27686_25_gram1604
private theorem box27686_25_gram1600_checked : box27686_25_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1599_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1600_run box27686_25_gram1600_left_eq box27686_25_gram1600_right_eq box27686_25_gram1601_checked box27686_25_gram1604_checked

private def box27686_25_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1599_right.bind (run row27686Orientation.signs 7 0x5371a34161a5a67575a1a471a051))).map Grid.toRows)
private def box27686_25_gram1605_run0 : Option (Grid 12) := box27686_25_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1605_run0_eq : (box27686_25_gram1599_right.bind (run row27686Orientation.signs 7 0x5371a34161a5a67575a1a471a051)) = box27686_25_gram1605_run0 := by decide +kernel

private theorem box27686_25_gram1605_run : box27686_25_gram1599_right.bind (run row27686Orientation.signs 7 0x5371a34161a5a67575a1a471a051) = box27686_25_gram1605_run0 :=
  box27686_25_gram1605_run0_eq

private def box27686_25_gram1605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1605_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1605_left : Option (Grid 12) := box27686_25_gram1605_leftRows.map Grid.ofRows
private theorem box27686_25_gram1605_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1605_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1605_left := by decide +kernel

private def box27686_25_gram1605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1605_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1605_right : Option (Grid 12) := box27686_25_gram1605_rightRows.map Grid.ofRows
private theorem box27686_25_gram1605_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1605_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1605_right := by decide +kernel

private def box27686_25_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1605_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a852b6b265ba93b573b7a8b2a8b375ba92b792b265b5738273b79292a09740b7a8b398b26592a390a38793ba839873b573a9409740b7a8b39890a3ba83b7839873a9409740b39890a387939873a2735273a07340313270a940974087a375a343717031))).map Grid.toRows)
private def box27686_25_gram1606_run0 : Option (Grid 12) := box27686_25_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1606_run0_eq : (box27686_25_gram1605_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a852b6b265ba93b573b7a8b2a8b375ba92b792b265b5738273b79292a09740b7a8b398b26592a390a38793ba839873b573a9409740b7a8b39890a3ba83b7839873a9409740b39890a387939873a2735273a07340313270a940974087a375a343717031)) = box27686_25_gram1606_run0 := by decide +kernel

private def box27686_25_gram1606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1606_run0.bind (run row27686Orientation.signs 23 0x52b6b573b562b732b7a8b2a852b6b265ba93b573b7a8b2a8b375ba92b792b265b5738273b79292a09740b7a8b398))).map Grid.toRows)
private def box27686_25_gram1606_run32 : Option (Grid 12) := box27686_25_gram1606_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1606_run32_eq : (box27686_25_gram1606_run0.bind (run row27686Orientation.signs 23 0x52b6b573b562b732b7a8b2a852b6b265ba93b573b7a8b2a8b375ba92b792b265b5738273b79292a09740b7a8b398)) = box27686_25_gram1606_run32 := by decide +kernel

private theorem box27686_25_gram1606_run : box27686_25_gram1605_left.bind (run row27686Orientation.signs 55 0x52b6b573b562b732b7a8b2a852b6b265ba93b573b7a8b2a8b375ba92b792b265b5738273b79292a09740b7a8b398b26592a390a38793ba839873b573a9409740b7a8b39890a3ba83b7839873a9409740b39890a387939873a2735273a07340313270a940974087a375a343717031) = box27686_25_gram1606_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b573b562b732b7a8b2a852b6b265ba93b573b7a8b2a8b375ba92b792b265b5738273b79292a09740b7a8b398b26592a390a38793ba839873b573a9409740b7a8b39890a3ba83b7839873a9409740b39890a387939873a2735273a07340313270a940974087a375a343717031 box27686_25_gram1606_run0_eq (box27686_25_gram1606_run32_eq)

def box27686_25_gram1606 : Tree 12 := .close 55 0x52b6b573b562b732b7a8b2a852b6b265ba93b573b7a8b2a8b375ba92b792b265b5738273b79292a09740b7a8b398b26592a390a38793ba839873b573a9409740b7a8b39890a3ba83b7839873a9409740b39890a387939873a2735273a07340313270a940974087a375a343717031
private theorem box27686_25_gram1606_checked : box27686_25_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1605_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1606_run (by decide +kernel)

private def box27686_25_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1605_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b896a561a581939873957396719571a6218621a9409740914061a5a67575a390a3819398738273917376a25371a621a9409740914061a575a390a35371a62132a0a2732173a0736372a341403132a03270a94087a3a07343717031))).map Grid.toRows)
private def box27686_25_gram1607_run0 : Option (Grid 12) := box27686_25_gram1607_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1607_run0_eq : (box27686_25_gram1605_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b896a561a581939873957396719571a6218621a9409740914061a5a67575a390a3819398738273917376a25371a621a9409740914061a575a390a35371a62132a0a2732173a0736372a341403132a03270a94087a3a07343717031)) = box27686_25_gram1607_run0 := by decide +kernel

private def box27686_25_gram1607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1607_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b6967186217621632186b996b896a561a581939873957396719571a6218621a9409740914061a5))).map Grid.toRows)
private def box27686_25_gram1607_run32 : Option (Grid 12) := box27686_25_gram1607_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1607_run32_eq : (box27686_25_gram1607_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b6967186217621632186b996b896a561a581939873957396719571a6218621a9409740914061a5)) = box27686_25_gram1607_run32 := by decide +kernel

private theorem box27686_25_gram1607_run : box27686_25_gram1605_right.bind (run row27686Orientation.signs 54 0x63b8b39898b6967186217621632186b996b896a561a581939873957396719571a6218621a9409740914061a5a67575a390a3819398738273917376a25371a621a9409740914061a575a390a35371a62132a0a2732173a0736372a341403132a03270a94087a3a07343717031) = box27686_25_gram1607_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b8b39898b6967186217621632186b996b896a561a581939873957396719571a6218621a9409740914061a5a67575a390a3819398738273917376a25371a621a9409740914061a575a390a35371a62132a0a2732173a0736372a341403132a03270a94087a3a07343717031 box27686_25_gram1607_run0_eq (box27686_25_gram1607_run32_eq)

def box27686_25_gram1607 : Tree 12 := .close 54 0x63b8b39898b6967186217621632186b996b896a561a581939873957396719571a6218621a9409740914061a5a67575a390a3819398738273917376a25371a621a9409740914061a575a390a35371a62132a0a2732173a0736372a341403132a03270a94087a3a07343717031
private theorem box27686_25_gram1607_checked : box27686_25_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1605_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1607_run (by decide +kernel)

def box27686_25_gram1605 : Tree 12 := .split 7 0x5371a34161a5a67575a1a471a051 3 7 (25587726577939) box27686_25_gram1606 box27686_25_gram1607
private theorem box27686_25_gram1605_checked : box27686_25_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1599_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1605_run box27686_25_gram1605_left_eq box27686_25_gram1605_right_eq box27686_25_gram1606_checked box27686_25_gram1607_checked

def box27686_25_gram1599 : Tree 12 := .split 16 0x984084a787a384939273a34140313270981080735073914375a1a47143717031 1 10 (151885685685651) box27686_25_gram1600 box27686_25_gram1605
private theorem box27686_25_gram1599_checked : box27686_25_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1593_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1599_run box27686_25_gram1599_left_eq box27686_25_gram1599_right_eq box27686_25_gram1600_checked box27686_25_gram1605_checked

def box27686_25_gram1593 : Tree 12 := .split 4 0x954187a391434371 1 7 (-106521794291262) box27686_25_gram1594 box27686_25_gram1599
theorem box27686_25_gram1593_checked : box27686_25_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1592_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1593_run box27686_25_gram1593_left_eq box27686_25_gram1593_right_eq box27686_25_gram1594_checked box27686_25_gram1599_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
