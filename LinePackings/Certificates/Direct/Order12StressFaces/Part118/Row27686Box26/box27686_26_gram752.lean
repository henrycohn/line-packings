module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram732_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_26_gram752_run0 : Option (Grid 12) := box27686_26_gram752_run0Rows.map Grid.ofRows
private theorem box27686_26_gram752_run0_eq : (box27686_26_gram732_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_26_gram752_run0 := by decide +kernel

private theorem box27686_26_gram752_run : box27686_26_gram732_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_26_gram752_run0 :=
  box27686_26_gram752_run0_eq

private def box27686_26_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram752_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram752_left : Option (Grid 12) := box27686_26_gram752_leftRows.map Grid.ofRows
private theorem box27686_26_gram752_left_eq : splitChild? row27686Orientation.signs box27686_26_gram752_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram752_left := by decide +kernel

private def box27686_26_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram752_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram752_right : Option (Grid 12) := box27686_26_gram752_rightRows.map Grid.ofRows
private theorem box27686_26_gram752_right_eq : splitChild? row27686Orientation.signs box27686_26_gram752_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram752_right := by decide +kernel

private def box27686_26_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram752_left.bind (run row27686Orientation.signs 19 0x98408493907380739840974084a787a38493a34140319810807350739143a471437197417031))).map Grid.toRows)
private def box27686_26_gram753_run0 : Option (Grid 12) := box27686_26_gram753_run0Rows.map Grid.ofRows
private theorem box27686_26_gram753_run0_eq : (box27686_26_gram752_left.bind (run row27686Orientation.signs 19 0x98408493907380739840974084a787a38493a34140319810807350739143a471437197417031)) = box27686_26_gram753_run0 := by decide +kernel

private theorem box27686_26_gram753_run : box27686_26_gram752_left.bind (run row27686Orientation.signs 19 0x98408493907380739840974084a787a38493a34140319810807350739143a471437197417031) = box27686_26_gram753_run0 :=
  box27686_26_gram753_run0_eq

private def box27686_26_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram753_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram753_left : Option (Grid 12) := box27686_26_gram753_leftRows.map Grid.ofRows
private theorem box27686_26_gram753_left_eq : splitChild? row27686Orientation.signs box27686_26_gram753_run0 0 0 1 10 (151863933498162) false = box27686_26_gram753_left := by decide +kernel

private def box27686_26_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram753_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram753_right : Option (Grid 12) := box27686_26_gram753_rightRows.map Grid.ofRows
private theorem box27686_26_gram753_right_eq : splitChild? row27686Orientation.signs box27686_26_gram753_run0 0 0 1 10 (151863933498162) true = box27686_26_gram753_right := by decide +kernel

private def box27686_26_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram753_left.bind (run row27686Orientation.signs 11 0xa94097408793503187a3a9835371a34175a1a471a051))).map Grid.toRows)
private def box27686_26_gram754_run0 : Option (Grid 12) := box27686_26_gram754_run0Rows.map Grid.ofRows
private theorem box27686_26_gram754_run0_eq : (box27686_26_gram753_left.bind (run row27686Orientation.signs 11 0xa94097408793503187a3a9835371a34175a1a471a051)) = box27686_26_gram754_run0 := by decide +kernel

private theorem box27686_26_gram754_run : box27686_26_gram753_left.bind (run row27686Orientation.signs 11 0xa94097408793503187a3a9835371a34175a1a471a051) = box27686_26_gram754_run0 :=
  box27686_26_gram754_run0_eq

private def box27686_26_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram754_run0 0 0 3 7 (14211201545229) false).map Grid.toRows)
private def box27686_26_gram754_left : Option (Grid 12) := box27686_26_gram754_leftRows.map Grid.ofRows
private theorem box27686_26_gram754_left_eq : splitChild? row27686Orientation.signs box27686_26_gram754_run0 0 0 3 7 (14211201545229) false = box27686_26_gram754_left := by decide +kernel

private def box27686_26_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram754_run0 0 0 3 7 (14211201545229) true).map Grid.toRows)
private def box27686_26_gram754_right : Option (Grid 12) := box27686_26_gram754_rightRows.map Grid.ofRows
private theorem box27686_26_gram754_right_eq : splitChild? row27686Orientation.signs box27686_26_gram754_run0 0 0 3 7 (14211201545229) true = box27686_26_gram754_right := by decide +kernel

private def box27686_26_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram754_left.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3ba73b573b732b3a9b7a8b375b265ba83b783b573a940b3a9b398b79497a38793a983b7839873a2735273a0739073a34140313270a9409740b39897a387a387939873a073907343717031))).map Grid.toRows)
private def box27686_26_gram755_run0 : Option (Grid 12) := box27686_26_gram755_run0Rows.map Grid.ofRows
private theorem box27686_26_gram755_run0_eq : (box27686_26_gram754_left.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3ba73b573b732b3a9b7a8b375b265ba83b783b573a940b3a9b398b79497a38793a983b7839873a2735273a0739073a34140313270a9409740b39897a387a387939873a073907343717031)) = box27686_26_gram755_run0 := by decide +kernel

private def box27686_26_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram755_run0.bind (run row27686Orientation.signs 9 0x7052753252b6b2a3ba73b573b732b3a9b7a8))).map Grid.toRows)
private def box27686_26_gram755_run32 : Option (Grid 12) := box27686_26_gram755_run32Rows.map Grid.ofRows
private theorem box27686_26_gram755_run32_eq : (box27686_26_gram755_run0.bind (run row27686Orientation.signs 9 0x7052753252b6b2a3ba73b573b732b3a9b7a8)) = box27686_26_gram755_run32 := by decide +kernel

private theorem box27686_26_gram755_run : box27686_26_gram754_left.bind (run row27686Orientation.signs 41 0x7052753252b6b2a3ba73b573b732b3a9b7a8b375b265ba83b783b573a940b3a9b398b79497a38793a983b7839873a2735273a0739073a34140313270a9409740b39897a387a387939873a073907343717031) = box27686_26_gram755_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7052753252b6b2a3ba73b573b732b3a9b7a8b375b265ba83b783b573a940b3a9b398b79497a38793a983b7839873a2735273a0739073a34140313270a9409740b39897a387a387939873a073907343717031 box27686_26_gram755_run0_eq (box27686_26_gram755_run32_eq)

def box27686_26_gram755 : Tree 12 := .close 41 0x7052753252b6b2a3ba73b573b732b3a9b7a8b375b265ba83b783b573a940b3a9b398b79497a38793a983b7839873a2735273a0739073a34140313270a9409740b39897a387a387939873a073907343717031
private theorem box27686_26_gram755_checked : box27686_26_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram755_run (by decide +kernel)

private def box27686_26_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram754_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b3a9b7a852b6b265b2a38793ba83b783b573a2735273a9409740b3a9b79497a3a983b783a341403132a03270a940b3989873a073907343717031))).map Grid.toRows)
private def box27686_26_gram756_run0 : Option (Grid 12) := box27686_26_gram756_run0Rows.map Grid.ofRows
private theorem box27686_26_gram756_run0_eq : (box27686_26_gram754_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b3a9b7a852b6b265b2a38793ba83b783b573a2735273a9409740b3a9b79497a3a983b783a341403132a03270a940b3989873a073907343717031)) = box27686_26_gram756_run0 := by decide +kernel

private def box27686_26_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram756_run0.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_26_gram756_run32 : Option (Grid 12) := box27686_26_gram756_run32Rows.map Grid.ofRows
private theorem box27686_26_gram756_run32_eq : (box27686_26_gram756_run0.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_26_gram756_run32 := by decide +kernel

private theorem box27686_26_gram756_run : box27686_26_gram754_right.bind (run row27686Orientation.signs 34 0xb265b573b273b753b562b3a9b7a852b6b265b2a38793ba83b783b573a2735273a9409740b3a9b79497a3a983b783a341403132a03270a940b3989873a073907343717031) = box27686_26_gram756_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b573b273b753b562b3a9b7a852b6b265b2a38793ba83b783b573a2735273a9409740b3a9b79497a3a983b783a341403132a03270a940b3989873a073907343717031 box27686_26_gram756_run0_eq (box27686_26_gram756_run32_eq)

def box27686_26_gram756 : Tree 12 := .close 34 0xb265b573b273b753b562b3a9b7a852b6b265b2a38793ba83b783b573a2735273a9409740b3a9b79497a3a983b783a341403132a03270a940b3989873a073907343717031
private theorem box27686_26_gram756_checked : box27686_26_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram754_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram756_run (by decide +kernel)

def box27686_26_gram754 : Tree 12 := .split 11 0xa94097408793503187a3a9835371a34175a1a471a051 3 7 (14211201545229) box27686_26_gram755 box27686_26_gram756
private theorem box27686_26_gram754_checked : box27686_26_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram753_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram754_run box27686_26_gram754_left_eq box27686_26_gram754_right_eq box27686_26_gram755_checked box27686_26_gram756_checked

private def box27686_26_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram753_right.bind (run row27686Orientation.signs 3 0x87a3a341a471))).map Grid.toRows)
private def box27686_26_gram757_run0 : Option (Grid 12) := box27686_26_gram757_run0Rows.map Grid.ofRows
private theorem box27686_26_gram757_run0_eq : (box27686_26_gram753_right.bind (run row27686Orientation.signs 3 0x87a3a341a471)) = box27686_26_gram757_run0 := by decide +kernel

private theorem box27686_26_gram757_run : box27686_26_gram753_right.bind (run row27686Orientation.signs 3 0x87a3a341a471) = box27686_26_gram757_run0 :=
  box27686_26_gram757_run0_eq

private def box27686_26_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram757_run0 0 0 3 7 (14211201545229) false).map Grid.toRows)
private def box27686_26_gram757_left : Option (Grid 12) := box27686_26_gram757_leftRows.map Grid.ofRows
private theorem box27686_26_gram757_left_eq : splitChild? row27686Orientation.signs box27686_26_gram757_run0 0 0 3 7 (14211201545229) false = box27686_26_gram757_left := by decide +kernel

private def box27686_26_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram757_run0 0 0 3 7 (14211201545229) true).map Grid.toRows)
private def box27686_26_gram757_right : Option (Grid 12) := box27686_26_gram757_rightRows.map Grid.ofRows
private theorem box27686_26_gram757_right_eq : splitChild? row27686Orientation.signs box27686_26_gram757_run0 0 0 3 7 (14211201545229) true = box27686_26_gram757_right := by decide +kernel

private def box27686_26_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram757_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b198b1939873527391738173a0739073327097409140b39887a375a38793987390737031))).map Grid.toRows)
private def box27686_26_gram758_run0 : Option (Grid 12) := box27686_26_gram758_run0Rows.map Grid.ofRows
private theorem box27686_26_gram758_run0_eq : (box27686_26_gram757_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b198b1939873527391738173a0739073327097409140b39887a375a38793987390737031)) = box27686_26_gram758_run0 := by decide +kernel

private theorem box27686_26_gram758_run : box27686_26_gram757_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b198b1939873527391738173a0739073327097409140b39887a375a38793987390737031) = box27686_26_gram758_run0 :=
  box27686_26_gram758_run0_eq

def box27686_26_gram758 : Tree 12 := .close 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b198b1939873527391738173a0739073327097409140b39887a375a38793987390737031
private theorem box27686_26_gram758_checked : box27686_26_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram757_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram758_run (by decide +kernel)

private def box27686_26_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram757_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b398b1988793b193819398735273917397409140b39875a3987340313270a940a073907343717031))).map Grid.toRows)
private def box27686_26_gram759_run0 : Option (Grid 12) := box27686_26_gram759_run0Rows.map Grid.ofRows
private theorem box27686_26_gram759_run0_eq : (box27686_26_gram757_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b398b1988793b193819398735273917397409140b39875a3987340313270a940a073907343717031)) = box27686_26_gram759_run0 := by decide +kernel

private theorem box27686_26_gram759_run : box27686_26_gram757_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b398b1988793b193819398735273917397409140b39875a3987340313270a940a073907343717031) = box27686_26_gram759_run0 :=
  box27686_26_gram759_run0_eq

def box27686_26_gram759 : Tree 12 := .close 29 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b398b1988793b193819398735273917397409140b39875a3987340313270a940a073907343717031
private theorem box27686_26_gram759_checked : box27686_26_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram759_run (by decide +kernel)

def box27686_26_gram757 : Tree 12 := .split 3 0x87a3a341a471 3 7 (14211201545229) box27686_26_gram758 box27686_26_gram759
private theorem box27686_26_gram757_checked : box27686_26_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram753_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram757_run box27686_26_gram757_left_eq box27686_26_gram757_right_eq box27686_26_gram758_checked box27686_26_gram759_checked

def box27686_26_gram753 : Tree 12 := .split 19 0x98408493907380739840974084a787a38493a34140319810807350739143a471437197417031 1 10 (151863933498162) box27686_26_gram754 box27686_26_gram757
private theorem box27686_26_gram753_checked : box27686_26_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram752_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram753_run box27686_26_gram753_left_eq box27686_26_gram753_right_eq box27686_26_gram754_checked box27686_26_gram757_checked

private def box27686_26_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram752_right.bind (run row27686Orientation.signs 14 0x984084938471981084a787a3a3419731403180739143a47143717031))).map Grid.toRows)
private def box27686_26_gram760_run0 : Option (Grid 12) := box27686_26_gram760_run0Rows.map Grid.ofRows
private theorem box27686_26_gram760_run0_eq : (box27686_26_gram752_right.bind (run row27686Orientation.signs 14 0x984084938471981084a787a3a3419731403180739143a47143717031)) = box27686_26_gram760_run0 := by decide +kernel

private theorem box27686_26_gram760_run : box27686_26_gram752_right.bind (run row27686Orientation.signs 14 0x984084938471981084a787a3a3419731403180739143a47143717031) = box27686_26_gram760_run0 :=
  box27686_26_gram760_run0_eq

private def box27686_26_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram760_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram760_left : Option (Grid 12) := box27686_26_gram760_leftRows.map Grid.ofRows
private theorem box27686_26_gram760_left_eq : splitChild? row27686Orientation.signs box27686_26_gram760_run0 0 0 1 10 (151863933498162) false = box27686_26_gram760_left := by decide +kernel

private def box27686_26_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram760_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram760_right : Option (Grid 12) := box27686_26_gram760_rightRows.map Grid.ofRows
private theorem box27686_26_gram760_right_eq : splitChild? row27686Orientation.signs box27686_26_gram760_run0 0 0 1 10 (151863933498162) true = box27686_26_gram760_right := by decide +kernel

private def box27686_26_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram760_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_26_gram761_run0 : Option (Grid 12) := box27686_26_gram761_run0Rows.map Grid.ofRows
private theorem box27686_26_gram761_run0_eq : (box27686_26_gram760_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_26_gram761_run0 := by decide +kernel

private theorem box27686_26_gram761_run : box27686_26_gram760_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_26_gram761_run0 :=
  box27686_26_gram761_run0_eq

private def box27686_26_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram761_run0 0 0 3 7 (14211201545229) false).map Grid.toRows)
private def box27686_26_gram761_left : Option (Grid 12) := box27686_26_gram761_leftRows.map Grid.ofRows
private theorem box27686_26_gram761_left_eq : splitChild? row27686Orientation.signs box27686_26_gram761_run0 0 0 3 7 (14211201545229) false = box27686_26_gram761_left := by decide +kernel

private def box27686_26_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram761_run0 0 0 3 7 (14211201545229) true).map Grid.toRows)
private def box27686_26_gram761_right : Option (Grid 12) := box27686_26_gram761_rightRows.map Grid.ofRows
private theorem box27686_26_gram761_right_eq : splitChild? row27686Orientation.signs box27686_26_gram761_run0 0 0 3 7 (14211201545229) true = box27686_26_gram761_right := by decide +kernel

private def box27686_26_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram761_left.bind (run row27686Orientation.signs 17 0xb398b78387939873a940974087a38793a07390736372a34140313270974043717031))).map Grid.toRows)
private def box27686_26_gram762_run0 : Option (Grid 12) := box27686_26_gram762_run0Rows.map Grid.ofRows
private theorem box27686_26_gram762_run0_eq : (box27686_26_gram761_left.bind (run row27686Orientation.signs 17 0xb398b78387939873a940974087a38793a07390736372a34140313270974043717031)) = box27686_26_gram762_run0 := by decide +kernel

private theorem box27686_26_gram762_run : box27686_26_gram761_left.bind (run row27686Orientation.signs 17 0xb398b78387939873a940974087a38793a07390736372a34140313270974043717031) = box27686_26_gram762_run0 :=
  box27686_26_gram762_run0_eq

private def box27686_26_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram762_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram762_left : Option (Grid 12) := box27686_26_gram762_leftRows.map Grid.ofRows
private theorem box27686_26_gram762_left_eq : splitChild? row27686Orientation.signs box27686_26_gram762_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram762_left := by decide +kernel

private def box27686_26_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram762_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram762_right : Option (Grid 12) := box27686_26_gram762_rightRows.map Grid.ofRows
private theorem box27686_26_gram762_right_eq : splitChild? row27686Orientation.signs box27686_26_gram762_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram762_right := by decide +kernel

private def box27686_26_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram762_left.bind (run row27686Orientation.signs 23 0x52b6b2a3ba73b573a2735273b3a9b398b79497a3a983b78398735371a3413270a9409740904375a1a47143717031))).map Grid.toRows)
private def box27686_26_gram763_run0 : Option (Grid 12) := box27686_26_gram763_run0Rows.map Grid.ofRows
private theorem box27686_26_gram763_run0_eq : (box27686_26_gram762_left.bind (run row27686Orientation.signs 23 0x52b6b2a3ba73b573a2735273b3a9b398b79497a3a983b78398735371a3413270a9409740904375a1a47143717031)) = box27686_26_gram763_run0 := by decide +kernel

private theorem box27686_26_gram763_run : box27686_26_gram762_left.bind (run row27686Orientation.signs 23 0x52b6b2a3ba73b573a2735273b3a9b398b79497a3a983b78398735371a3413270a9409740904375a1a47143717031) = box27686_26_gram763_run0 :=
  box27686_26_gram763_run0_eq

def box27686_26_gram763 : Tree 12 := .close 23 0x52b6b2a3ba73b573a2735273b3a9b398b79497a3a983b78398735371a3413270a9409740904375a1a47143717031
private theorem box27686_26_gram763_checked : box27686_26_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram762_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram763_run (by decide +kernel)

private def box27686_26_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram762_right.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b8b39898b696a561a5b375b794987395732173ba92b7929562a6219621862192a032a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537692635260525371a3415031403192a03270a940b79497a387a392a3a983a2735273914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram764_run0 : Option (Grid 12) := box27686_26_gram764_run0Rows.map Grid.ofRows
private theorem box27686_26_gram764_run0_eq : (box27686_26_gram762_right.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b8b39898b696a561a5b375b794987395732173ba92b7929562a6219621862192a032a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537692635260525371a3415031403192a03270a940b79497a387a392a3a983a2735273914375a1a471a371537143717031)) = box27686_26_gram764_run0 := by decide +kernel

private def box27686_26_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram764_run0.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b8b39898b696a561a5b375b794987395732173ba92b7929562a6219621862192a032a09670a9409740914061a5b26587a392a390a3a983))).map Grid.toRows)
private def box27686_26_gram764_run32 : Option (Grid 12) := box27686_26_gram764_run32Rows.map Grid.ofRows
private theorem box27686_26_gram764_run32_eq : (box27686_26_gram764_run0.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b8b39898b696a561a5b375b794987395732173ba92b7929562a6219621862192a032a09670a9409740914061a5b26587a392a390a3a983)) = box27686_26_gram764_run32 := by decide +kernel

private theorem box27686_26_gram764_run : box27686_26_gram762_right.bind (run row27686Orientation.signs 64 0x632163b9b3a9a9b896b8b39898b696a561a5b375b794987395732173ba92b7929562a6219621862192a032a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537692635260525371a3415031403192a03270a940b79497a387a392a3a983a2735273914375a1a471a371537143717031) = box27686_26_gram764_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x632163b9b3a9a9b896b8b39898b696a561a5b375b794987395732173ba92b7929562a6219621862192a032a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537692635260525371a3415031403192a03270a940b79497a387a392a3a983a2735273914375a1a471a371537143717031 box27686_26_gram764_run0_eq (box27686_26_gram764_run32_eq)

def box27686_26_gram764 : Tree 12 := .close 64 0x632163b9b3a9a9b896b8b39898b696a561a5b375b794987395732173ba92b7929562a6219621862192a032a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537692635260525371a3415031403192a03270a940b79497a387a392a3a983a2735273914375a1a471a371537143717031
private theorem box27686_26_gram764_checked : box27686_26_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram762_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram764_run (by decide +kernel)

def box27686_26_gram762 : Tree 12 := .split 17 0xb398b78387939873a940974087a38793a07390736372a34140313270974043717031 1 7 (-101251313512863) box27686_26_gram763 box27686_26_gram764
private theorem box27686_26_gram762_checked : box27686_26_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram761_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram762_run box27686_26_gram762_left_eq box27686_26_gram762_right_eq box27686_26_gram763_checked box27686_26_gram764_checked

private def box27686_26_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram761_right.bind (run row27686Orientation.signs 12 0xb3989873a94097408793a0739073a3414031974043717031))).map Grid.toRows)
private def box27686_26_gram765_run0 : Option (Grid 12) := box27686_26_gram765_run0Rows.map Grid.ofRows
private theorem box27686_26_gram765_run0_eq : (box27686_26_gram761_right.bind (run row27686Orientation.signs 12 0xb3989873a94097408793a0739073a3414031974043717031)) = box27686_26_gram765_run0 := by decide +kernel

private theorem box27686_26_gram765_run : box27686_26_gram761_right.bind (run row27686Orientation.signs 12 0xb3989873a94097408793a0739073a3414031974043717031) = box27686_26_gram765_run0 :=
  box27686_26_gram765_run0_eq

private def box27686_26_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram765_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram765_left : Option (Grid 12) := box27686_26_gram765_leftRows.map Grid.ofRows
private theorem box27686_26_gram765_left_eq : splitChild? row27686Orientation.signs box27686_26_gram765_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram765_left := by decide +kernel

private def box27686_26_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram765_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram765_right : Option (Grid 12) := box27686_26_gram765_rightRows.map Grid.ofRows
private theorem box27686_26_gram765_right_eq : splitChild? row27686Orientation.signs box27686_26_gram765_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram765_right := by decide +kernel

private def box27686_26_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram765_left.bind (run row27686Orientation.signs 32 0x21b6b175617576b3b7a3b2a3ba73b573b173b7637692967263526152b78192a032a0a940b3a9b398b198b79497a392a38793a9839873a273527381732173a073907363725371a3413270a940974087a3b19376539143904375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram766_run0 : Option (Grid 12) := box27686_26_gram766_run0Rows.map Grid.ofRows
private theorem box27686_26_gram766_run0_eq : (box27686_26_gram765_left.bind (run row27686Orientation.signs 32 0x21b6b175617576b3b7a3b2a3ba73b573b173b7637692967263526152b78192a032a0a940b3a9b398b198b79497a392a38793a9839873a273527381732173a073907363725371a3413270a940974087a3b19376539143904375a1a471a3716371537143717031)) = box27686_26_gram766_run0 := by decide +kernel

private def box27686_26_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram766_run0.bind (run row27686Orientation.signs 19 0x21b6b175617576b3b7a3b2a3ba73b573b173b7637692967263526152b78192a032a0a940b3a9))).map Grid.toRows)
private def box27686_26_gram766_run32 : Option (Grid 12) := box27686_26_gram766_run32Rows.map Grid.ofRows
private theorem box27686_26_gram766_run32_eq : (box27686_26_gram766_run0.bind (run row27686Orientation.signs 19 0x21b6b175617576b3b7a3b2a3ba73b573b173b7637692967263526152b78192a032a0a940b3a9)) = box27686_26_gram766_run32 := by decide +kernel

private theorem box27686_26_gram766_run : box27686_26_gram765_left.bind (run row27686Orientation.signs 51 0x21b6b175617576b3b7a3b2a3ba73b573b173b7637692967263526152b78192a032a0a940b3a9b398b198b79497a392a38793a9839873a273527381732173a073907363725371a3413270a940974087a3b19376539143904375a1a471a3716371537143717031) = box27686_26_gram766_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b6b175617576b3b7a3b2a3ba73b573b173b7637692967263526152b78192a032a0a940b3a9b398b198b79497a392a38793a9839873a273527381732173a073907363725371a3413270a940974087a3b19376539143904375a1a471a3716371537143717031 box27686_26_gram766_run0_eq (box27686_26_gram766_run32_eq)

def box27686_26_gram766 : Tree 12 := .close 51 0x21b6b175617576b3b7a3b2a3ba73b573b173b7637692967263526152b78192a032a0a940b3a9b398b198b79497a392a38793a9839873a273527381732173a073907363725371a3413270a940974087a3b19376539143904375a1a471a3716371537143717031
private theorem box27686_26_gram766_checked : box27686_26_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram766_run (by decide +kernel)

private def box27686_26_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram765_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b5735273b792b3a9b398b79497a392a3a9839873a2735371a34192a03270a940974087a390a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_26_gram767_run0 : Option (Grid 12) := box27686_26_gram767_run0Rows.map Grid.ofRows
private theorem box27686_26_gram767_run0_eq : (box27686_26_gram765_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b5735273b792b3a9b398b79497a392a3a9839873a2735371a34192a03270a940974087a390a3a983a073a471a37143717031)) = box27686_26_gram767_run0 := by decide +kernel

private theorem box27686_26_gram767_run : box27686_26_gram765_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b5735273b792b3a9b398b79497a392a3a9839873a2735371a34192a03270a940974087a390a3a983a073a471a37143717031) = box27686_26_gram767_run0 :=
  box27686_26_gram767_run0_eq

def box27686_26_gram767 : Tree 12 := .close 27 0x52b6b2a3b5735273b792b3a9b398b79497a392a3a9839873a2735371a34192a03270a940974087a390a3a983a073a471a37143717031
private theorem box27686_26_gram767_checked : box27686_26_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram765_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram767_run (by decide +kernel)

def box27686_26_gram765 : Tree 12 := .split 12 0xb3989873a94097408793a0739073a3414031974043717031 1 7 (-101251313512863) box27686_26_gram766 box27686_26_gram767
private theorem box27686_26_gram765_checked : box27686_26_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram761_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram765_run box27686_26_gram765_left_eq box27686_26_gram765_right_eq box27686_26_gram766_checked box27686_26_gram767_checked

def box27686_26_gram761 : Tree 12 := .split 2 0x75a1a471 3 7 (14211201545229) box27686_26_gram762 box27686_26_gram765
private theorem box27686_26_gram761_checked : box27686_26_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram761_run box27686_26_gram761_left_eq box27686_26_gram761_right_eq box27686_26_gram762_checked box27686_26_gram765_checked

private def box27686_26_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram760_right.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_26_gram768_run0 : Option (Grid 12) := box27686_26_gram768_run0Rows.map Grid.ofRows
private theorem box27686_26_gram768_run0_eq : (box27686_26_gram760_right.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_26_gram768_run0 := by decide +kernel

private theorem box27686_26_gram768_run : box27686_26_gram760_right.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_26_gram768_run0 :=
  box27686_26_gram768_run0_eq

private def box27686_26_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram768_run0 0 0 3 7 (14211201545229) false).map Grid.toRows)
private def box27686_26_gram768_left : Option (Grid 12) := box27686_26_gram768_leftRows.map Grid.ofRows
private theorem box27686_26_gram768_left_eq : splitChild? row27686Orientation.signs box27686_26_gram768_run0 0 0 3 7 (14211201545229) false = box27686_26_gram768_left := by decide +kernel

private def box27686_26_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram768_run0 0 0 3 7 (14211201545229) true).map Grid.toRows)
private def box27686_26_gram768_right : Option (Grid 12) := box27686_26_gram768_rightRows.map Grid.ofRows
private theorem box27686_26_gram768_right_eq : splitChild? row27686Orientation.signs box27686_26_gram768_run0 0 0 3 7 (14211201545229) true = box27686_26_gram768_right := by decide +kernel

private def box27686_26_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram768_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b398b265ba939873b573b7a8b375ba92b792b265b57382735273b792537192a0a9409740b7a8b26592a390a3ba83b5735273b7a8b3988793ba83b7839873a9409740b3a8b39887a375a390a387939873a273a0735371a34140313270a940974087a375a3a073537143717031))).map Grid.toRows)
private def box27686_26_gram769_run0 : Option (Grid 12) := box27686_26_gram769_run0Rows.map Grid.ofRows
private theorem box27686_26_gram769_run0_eq : (box27686_26_gram768_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b398b265ba939873b573b7a8b375ba92b792b265b57382735273b792537192a0a9409740b7a8b26592a390a3ba83b5735273b7a8b3988793ba83b7839873a9409740b3a8b39887a375a390a387939873a273a0735371a34140313270a940974087a375a3a073537143717031)) = box27686_26_gram769_run0 := by decide +kernel

private def box27686_26_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram769_run0.bind (run row27686Orientation.signs 28 0x52b6b573b562b732b7a8b2a8b398b265ba939873b573b7a8b375ba92b792b265b57382735273b792537192a0a9409740b7a8b26592a390a3))).map Grid.toRows)
private def box27686_26_gram769_run32 : Option (Grid 12) := box27686_26_gram769_run32Rows.map Grid.ofRows
private theorem box27686_26_gram769_run32_eq : (box27686_26_gram769_run0.bind (run row27686Orientation.signs 28 0x52b6b573b562b732b7a8b2a8b398b265ba939873b573b7a8b375ba92b792b265b57382735273b792537192a0a9409740b7a8b26592a390a3)) = box27686_26_gram769_run32 := by decide +kernel

private theorem box27686_26_gram769_run : box27686_26_gram768_left.bind (run row27686Orientation.signs 60 0x52b6b573b562b732b7a8b2a8b398b265ba939873b573b7a8b375ba92b792b265b57382735273b792537192a0a9409740b7a8b26592a390a3ba83b5735273b7a8b3988793ba83b7839873a9409740b3a8b39887a375a390a387939873a273a0735371a34140313270a940974087a375a3a073537143717031) = box27686_26_gram769_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b573b562b732b7a8b2a8b398b265ba939873b573b7a8b375ba92b792b265b57382735273b792537192a0a9409740b7a8b26592a390a3ba83b5735273b7a8b3988793ba83b7839873a9409740b3a8b39887a375a390a387939873a273a0735371a34140313270a940974087a375a3a073537143717031 box27686_26_gram769_run0_eq (box27686_26_gram769_run32_eq)

def box27686_26_gram769 : Tree 12 := .close 60 0x52b6b573b562b732b7a8b2a8b398b265ba939873b573b7a8b375ba92b792b265b57382735273b792537192a0a9409740b7a8b26592a390a3ba83b5735273b7a8b3988793ba83b7839873a9409740b3a8b39887a375a390a387939873a273a0735371a34140313270a940974087a375a3a073537143717031
private theorem box27686_26_gram769_checked : box27686_26_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram769_run (by decide +kernel)

private def box27686_26_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram768_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a58193b573ba92b7929140b7a8b265b57382739173ba92b79292a0a940b26592a390a3b573a940b7a8ba83b783b398879398735273974087a375a390a3a2732173a073a34140313270a940a073537143717031))).map Grid.toRows)
private def box27686_26_gram770_run0 : Option (Grid 12) := box27686_26_gram770_run0Rows.map Grid.ofRows
private theorem box27686_26_gram770_run0_eq : (box27686_26_gram768_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a58193b573ba92b7929140b7a8b265b57382739173ba92b79292a0a940b26592a390a3b573a940b7a8ba83b783b398879398735273974087a375a390a3a2732173a073a34140313270a940a073537143717031)) = box27686_26_gram770_run0 := by decide +kernel

private def box27686_26_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram770_run0.bind (run row27686Orientation.signs 19 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a58193b573ba92b7929140b7a8b265b5738273))).map Grid.toRows)
private def box27686_26_gram770_run32 : Option (Grid 12) := box27686_26_gram770_run32Rows.map Grid.ofRows
private theorem box27686_26_gram770_run32_eq : (box27686_26_gram770_run0.bind (run row27686Orientation.signs 19 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a58193b573ba92b7929140b7a8b265b5738273)) = box27686_26_gram770_run32 := by decide +kernel

private theorem box27686_26_gram770_run : box27686_26_gram768_right.bind (run row27686Orientation.signs 51 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a58193b573ba92b7929140b7a8b265b57382739173ba92b79292a0a940b26592a390a3b573a940b7a8ba83b783b398879398735273974087a375a390a3a2732173a073a34140313270a940a073537143717031) = box27686_26_gram770_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a58193b573ba92b7929140b7a8b265b57382739173ba92b79292a0a940b26592a390a3b573a940b7a8ba83b783b398879398735273974087a375a390a3a2732173a073a34140313270a940a073537143717031 box27686_26_gram770_run0_eq (box27686_26_gram770_run32_eq)

def box27686_26_gram770 : Tree 12 := .close 51 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a58193b573ba92b7929140b7a8b265b57382739173ba92b79292a0a940b26592a390a3b573a940b7a8ba83b783b398879398735273974087a375a390a3a2732173a073a34140313270a940a073537143717031
private theorem box27686_26_gram770_checked : box27686_26_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram770_run (by decide +kernel)

def box27686_26_gram768 : Tree 12 := .split 3 0x75a1a471a341 3 7 (14211201545229) box27686_26_gram769 box27686_26_gram770
private theorem box27686_26_gram768_checked : box27686_26_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram760_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram768_run box27686_26_gram768_left_eq box27686_26_gram768_right_eq box27686_26_gram769_checked box27686_26_gram770_checked

def box27686_26_gram760 : Tree 12 := .split 14 0x984084938471981084a787a3a3419731403180739143a47143717031 1 10 (151863933498162) box27686_26_gram761 box27686_26_gram768
private theorem box27686_26_gram760_checked : box27686_26_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram752_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram760_run box27686_26_gram760_left_eq box27686_26_gram760_right_eq box27686_26_gram761_checked box27686_26_gram768_checked

def box27686_26_gram752 : Tree 12 := .split 2 0x87a3a341 1 7 (-106910469005981) box27686_26_gram753 box27686_26_gram760
theorem box27686_26_gram752_checked : box27686_26_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram752_run box27686_26_gram752_left_eq box27686_26_gram752_right_eq box27686_26_gram753_checked box27686_26_gram760_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
