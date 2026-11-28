module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram462_right.bind (run row27686Orientation.signs 2 0x954143a7))).map Grid.toRows)
private def box27686_16_gram470_run0 : Option (Grid 12) := box27686_16_gram470_run0Rows.map Grid.ofRows
private theorem box27686_16_gram470_run0_eq : (box27686_16_gram462_right.bind (run row27686Orientation.signs 2 0x954143a7)) = box27686_16_gram470_run0 := by decide +kernel

private theorem box27686_16_gram470_run : box27686_16_gram462_right.bind (run row27686Orientation.signs 2 0x954143a7) = box27686_16_gram470_run0 :=
  box27686_16_gram470_run0_eq

private def box27686_16_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram470_run0 0 0 1 7 (-91868952818804) false).map Grid.toRows)
private def box27686_16_gram470_left : Option (Grid 12) := box27686_16_gram470_leftRows.map Grid.ofRows
private theorem box27686_16_gram470_left_eq : splitChild? row27686Orientation.signs box27686_16_gram470_run0 0 0 1 7 (-91868952818804) false = box27686_16_gram470_left := by decide +kernel

private def box27686_16_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram470_run0 0 0 1 7 (-91868952818804) true).map Grid.toRows)
private def box27686_16_gram470_right : Option (Grid 12) := box27686_16_gram470_rightRows.map Grid.ofRows
private theorem box27686_16_gram470_right_eq : splitChild? row27686Orientation.signs box27686_16_gram470_run0 0 0 1 7 (-91868952818804) true = box27686_16_gram470_right := by decide +kernel

private def box27686_16_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram470_left.bind (run row27686Orientation.signs 7 0x9741914092304031327091434371))).map Grid.toRows)
private def box27686_16_gram471_run0 : Option (Grid 12) := box27686_16_gram471_run0Rows.map Grid.ofRows
private theorem box27686_16_gram471_run0_eq : (box27686_16_gram470_left.bind (run row27686Orientation.signs 7 0x9741914092304031327091434371)) = box27686_16_gram471_run0 := by decide +kernel

private theorem box27686_16_gram471_run : box27686_16_gram470_left.bind (run row27686Orientation.signs 7 0x9741914092304031327091434371) = box27686_16_gram471_run0 :=
  box27686_16_gram471_run0_eq

private def box27686_16_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram471_run0 0 0 1 10 (177128930547851) false).map Grid.toRows)
private def box27686_16_gram471_left : Option (Grid 12) := box27686_16_gram471_leftRows.map Grid.ofRows
private theorem box27686_16_gram471_left_eq : splitChild? row27686Orientation.signs box27686_16_gram471_run0 0 0 1 10 (177128930547851) false = box27686_16_gram471_left := by decide +kernel

private def box27686_16_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram471_run0 0 0 1 10 (177128930547851) true).map Grid.toRows)
private def box27686_16_gram471_right : Option (Grid 12) := box27686_16_gram471_rightRows.map Grid.ofRows
private theorem box27686_16_gram471_right_eq : splitChild? row27686Orientation.signs box27686_16_gram471_run0 0 0 1 10 (177128930547851) true = box27686_16_gram471_right := by decide +kernel

private def box27686_16_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram471_left.bind (run row27686Orientation.signs 6 0xa34184a787a387a175a1a471))).map Grid.toRows)
private def box27686_16_gram472_run0 : Option (Grid 12) := box27686_16_gram472_run0Rows.map Grid.ofRows
private theorem box27686_16_gram472_run0_eq : (box27686_16_gram471_left.bind (run row27686Orientation.signs 6 0xa34184a787a387a175a1a471)) = box27686_16_gram472_run0 := by decide +kernel

private theorem box27686_16_gram472_run : box27686_16_gram471_left.bind (run row27686Orientation.signs 6 0xa34184a787a387a175a1a471) = box27686_16_gram472_run0 :=
  box27686_16_gram472_run0_eq

private def box27686_16_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram472_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram472_left : Option (Grid 12) := box27686_16_gram472_leftRows.map Grid.ofRows
private theorem box27686_16_gram472_left_eq : splitChild? row27686Orientation.signs box27686_16_gram472_run0 0 0 3 7 (3991214769448) false = box27686_16_gram472_left := by decide +kernel

private def box27686_16_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram472_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram472_right : Option (Grid 12) := box27686_16_gram472_rightRows.map Grid.ofRows
private theorem box27686_16_gram472_right_eq : splitChild? row27686Orientation.signs box27686_16_gram472_run0 0 0 3 7 (3991214769448) true = box27686_16_gram472_right := by decide +kernel

private def box27686_16_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram472_left.bind (run row27686Orientation.signs 7 0x984080a38073a031327075a37031))).map Grid.toRows)
private def box27686_16_gram473_run0 : Option (Grid 12) := box27686_16_gram473_run0Rows.map Grid.ofRows
private theorem box27686_16_gram473_run0_eq : (box27686_16_gram472_left.bind (run row27686Orientation.signs 7 0x984080a38073a031327075a37031)) = box27686_16_gram473_run0 := by decide +kernel

private theorem box27686_16_gram473_run : box27686_16_gram472_left.bind (run row27686Orientation.signs 7 0x984080a38073a031327075a37031) = box27686_16_gram473_run0 :=
  box27686_16_gram473_run0_eq

private def box27686_16_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram473_run0 0 0 1 7 (-103224257095786) false).map Grid.toRows)
private def box27686_16_gram473_left : Option (Grid 12) := box27686_16_gram473_leftRows.map Grid.ofRows
private theorem box27686_16_gram473_left_eq : splitChild? row27686Orientation.signs box27686_16_gram473_run0 0 0 1 7 (-103224257095786) false = box27686_16_gram473_left := by decide +kernel

private def box27686_16_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram473_run0 0 0 1 7 (-103224257095786) true).map Grid.toRows)
private def box27686_16_gram473_right : Option (Grid 12) := box27686_16_gram473_rightRows.map Grid.ofRows
private theorem box27686_16_gram473_right_eq : splitChild? row27686Orientation.signs box27686_16_gram473_run0 0 0 1 7 (-103224257095786) true = box27686_16_gram473_right := by decide +kernel

private def box27686_16_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram473_left.bind (run row27686Orientation.signs 32 0x7052753252b6b573b732b7a8b2a8b265b573b792ba32b7a8b375b265b573b792ba3292a0a940b7a8b265ba83b5738273b7a8b3988793ba83b783978398735273a05150319740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a38493a983a073507375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_16_gram474_run0 : Option (Grid 12) := box27686_16_gram474_run0Rows.map Grid.ofRows
private theorem box27686_16_gram474_run0_eq : (box27686_16_gram473_left.bind (run row27686Orientation.signs 32 0x7052753252b6b573b732b7a8b2a8b265b573b792ba32b7a8b375b265b573b792ba3292a0a940b7a8b265ba83b5738273b7a8b3988793ba83b783978398735273a05150319740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a38493a983a073507375a1a4718471a37143717031)) = box27686_16_gram474_run0 := by decide +kernel

private def box27686_16_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram474_run0.bind (run row27686Orientation.signs 29 0x7052753252b6b573b732b7a8b2a8b265b573b792ba32b7a8b375b265b573b792ba3292a0a940b7a8b265ba83b5738273b7a8b3988793ba83b783))).map Grid.toRows)
private def box27686_16_gram474_run32 : Option (Grid 12) := box27686_16_gram474_run32Rows.map Grid.ofRows
private theorem box27686_16_gram474_run32_eq : (box27686_16_gram474_run0.bind (run row27686Orientation.signs 29 0x7052753252b6b573b732b7a8b2a8b265b573b792ba32b7a8b375b265b573b792ba3292a0a940b7a8b265ba83b5738273b7a8b3988793ba83b783)) = box27686_16_gram474_run32 := by decide +kernel

private theorem box27686_16_gram474_run : box27686_16_gram473_left.bind (run row27686Orientation.signs 61 0x7052753252b6b573b732b7a8b2a8b265b573b792ba32b7a8b375b265b573b792ba3292a0a940b7a8b265ba83b5738273b7a8b3988793ba83b783978398735273a05150319740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a38493a983a073507375a1a4718471a37143717031) = box27686_16_gram474_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x7052753252b6b573b732b7a8b2a8b265b573b792ba32b7a8b375b265b573b792ba3292a0a940b7a8b265ba83b5738273b7a8b3988793ba83b783978398735273a05150319740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a38493a983a073507375a1a4718471a37143717031 box27686_16_gram474_run0_eq (box27686_16_gram474_run32_eq)

def box27686_16_gram474 : Tree 12 := .close 61 0x7052753252b6b573b732b7a8b2a8b265b573b792ba32b7a8b375b265b573b792ba3292a0a940b7a8b265ba83b5738273b7a8b3988793ba83b783978398735273a05150319740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a38493a983a073507375a1a4718471a37143717031
private theorem box27686_16_gram474_checked : box27686_16_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram473_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram474_run (by decide +kernel)

private def box27686_16_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram473_right.bind (run row27686Orientation.signs 32 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a273527360525371a031503132a0a940974087a375a381a390a3a273527350735371a341a031403132a0a940984075a38493a273a073a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_16_gram475_run0 : Option (Grid 12) := box27686_16_gram475_run0Rows.map Grid.ofRows
private theorem box27686_16_gram475_run0_eq : (box27686_16_gram473_right.bind (run row27686Orientation.signs 32 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a273527360525371a031503132a0a940974087a375a381a390a3a273527350735371a341a031403132a0a940984075a38493a273a073a4718471a3716371537143717031)) = box27686_16_gram475_run0 := by decide +kernel

private def box27686_16_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram475_run0.bind (run row27686Orientation.signs 32 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a2735273))).map Grid.toRows)
private def box27686_16_gram475_run32 : Option (Grid 12) := box27686_16_gram475_run32Rows.map Grid.ofRows
private theorem box27686_16_gram475_run32_eq : (box27686_16_gram475_run0.bind (run row27686Orientation.signs 32 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a2735273)) = box27686_16_gram475_run32 := by decide +kernel

private def box27686_16_gram475_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram475_run32.bind (run row27686Orientation.signs 3 0x529696a5a693))).map Grid.toRows)
private def box27686_16_gram475_run64 : Option (Grid 12) := box27686_16_gram475_run64Rows.map Grid.ofRows
private theorem box27686_16_gram475_run64_eq : (box27686_16_gram475_run32.bind (run row27686Orientation.signs 3 0x529696a5a693)) = box27686_16_gram475_run64 := by decide +kernel

private theorem box27686_16_gram475_run : box27686_16_gram473_right.bind (run row27686Orientation.signs 67 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a273527360525371a031503132a0a940974087a375a381a390a3a273527350735371a341a031403132a0a940984075a38493a273a073a4718471a3716371537143717031) = box27686_16_gram475_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a273527360525371a031503132a0a940974087a375a381a390a3a273527350735371a341a031403132a0a940984075a38493a273a073a4718471a3716371537143717031 box27686_16_gram475_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a2735273 box27686_16_gram475_run32_eq (box27686_16_gram475_run64_eq))

def box27686_16_gram475 : Tree 12 := .close 67 0x529696a5a693956292a0a69096b892a390a360525031a621862196a0a94086b961a5a273827352732173a65363526052537196a032a06320a67575a390a398739573a273527360525371a031503132a0a940974087a375a381a390a3a273527350735371a341a031403132a0a940984075a38493a273a073a4718471a3716371537143717031
private theorem box27686_16_gram475_checked : box27686_16_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram473_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram475_run (by decide +kernel)

def box27686_16_gram473 : Tree 12 := .split 7 0x984080a38073a031327075a37031 1 7 (-103224257095786) box27686_16_gram474 box27686_16_gram475
private theorem box27686_16_gram473_checked : box27686_16_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram472_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram473_run box27686_16_gram473_left_eq box27686_16_gram473_right_eq box27686_16_gram474_checked box27686_16_gram475_checked

private def box27686_16_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram472_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_16_gram476_run0 : Option (Grid 12) := box27686_16_gram476_run0Rows.map Grid.ofRows
private theorem box27686_16_gram476_run0_eq : (box27686_16_gram472_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_16_gram476_run0 := by decide +kernel

private theorem box27686_16_gram476_run : box27686_16_gram472_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_16_gram476_run0 :=
  box27686_16_gram476_run0_eq

private def box27686_16_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram476_run0 0 0 1 7 (-103224257095786) false).map Grid.toRows)
private def box27686_16_gram476_left : Option (Grid 12) := box27686_16_gram476_leftRows.map Grid.ofRows
private theorem box27686_16_gram476_left_eq : splitChild? row27686Orientation.signs box27686_16_gram476_run0 0 0 1 7 (-103224257095786) false = box27686_16_gram476_left := by decide +kernel

private def box27686_16_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram476_run0 0 0 1 7 (-103224257095786) true).map Grid.toRows)
private def box27686_16_gram476_right : Option (Grid 12) := box27686_16_gram476_rightRows.map Grid.ofRows
private theorem box27686_16_gram476_right_eq : splitChild? row27686Orientation.signs box27686_16_gram476_run0 0 0 1 7 (-103224257095786) true = box27686_16_gram476_right := by decide +kernel

private def box27686_16_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram476_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b2a8b39852b6b2659873b5738273b792ba3292a0a940b26590a3b57352735371a0515031a9409740b7a8b39875a390a38793ba83b78398735371a0515031a9409740b39875a390a3879397839873a940974087a3a983a27390735371a051a341503140313270984097408073507375a1a4718471537143717031))).map Grid.toRows)
private def box27686_16_gram477_run0 : Option (Grid 12) := box27686_16_gram477_run0Rows.map Grid.ofRows
private theorem box27686_16_gram477_run0_eq : (box27686_16_gram476_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b2a8b39852b6b2659873b5738273b792ba3292a0a940b26590a3b57352735371a0515031a9409740b7a8b39875a390a38793ba83b78398735371a0515031a9409740b39875a390a3879397839873a940974087a3a983a27390735371a051a341503140313270984097408073507375a1a4718471537143717031)) = box27686_16_gram477_run0 := by decide +kernel

private def box27686_16_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram477_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b2a8b39852b6b2659873b5738273b792ba3292a0a940b26590a3b57352735371a0515031a9409740b7a8b39875a390a38793ba83b78398735371))).map Grid.toRows)
private def box27686_16_gram477_run32 : Option (Grid 12) := box27686_16_gram477_run32Rows.map Grid.ofRows
private theorem box27686_16_gram477_run32_eq : (box27686_16_gram477_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b2a8b39852b6b2659873b5738273b792ba3292a0a940b26590a3b57352735371a0515031a9409740b7a8b39875a390a38793ba83b78398735371)) = box27686_16_gram477_run32 := by decide +kernel

private theorem box27686_16_gram477_run : box27686_16_gram476_left.bind (run row27686Orientation.signs 64 0x52b6b573b562b2a8b39852b6b2659873b5738273b792ba3292a0a940b26590a3b57352735371a0515031a9409740b7a8b39875a390a38793ba83b78398735371a0515031a9409740b39875a390a3879397839873a940974087a3a983a27390735371a051a341503140313270984097408073507375a1a4718471537143717031) = box27686_16_gram477_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x52b6b573b562b2a8b39852b6b2659873b5738273b792ba3292a0a940b26590a3b57352735371a0515031a9409740b7a8b39875a390a38793ba83b78398735371a0515031a9409740b39875a390a3879397839873a940974087a3a983a27390735371a051a341503140313270984097408073507375a1a4718471537143717031 box27686_16_gram477_run0_eq (box27686_16_gram477_run32_eq)

def box27686_16_gram477 : Tree 12 := .close 64 0x52b6b573b562b2a8b39852b6b2659873b5738273b792ba3292a0a940b26590a3b57352735371a0515031a9409740b7a8b39875a390a38793ba83b78398735371a0515031a9409740b39875a390a3879397839873a940974087a3a983a27390735371a051a341503140313270984097408073507375a1a4718471537143717031
private theorem box27686_16_gram477_checked : box27686_16_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram477_run (by decide +kernel)

private def box27686_16_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram476_right.bind (run row27686Orientation.signs 30 0x75a332a0b398b1939873a27360525371974090a3527332a0a940b3a875a3a273a0735371a3414031327098408073914387a175a1a471847143717031))).map Grid.toRows)
private def box27686_16_gram478_run0 : Option (Grid 12) := box27686_16_gram478_run0Rows.map Grid.ofRows
private theorem box27686_16_gram478_run0_eq : (box27686_16_gram476_right.bind (run row27686Orientation.signs 30 0x75a332a0b398b1939873a27360525371974090a3527332a0a940b3a875a3a273a0735371a3414031327098408073914387a175a1a471847143717031)) = box27686_16_gram478_run0 := by decide +kernel

private theorem box27686_16_gram478_run : box27686_16_gram476_right.bind (run row27686Orientation.signs 30 0x75a332a0b398b1939873a27360525371974090a3527332a0a940b3a875a3a273a0735371a3414031327098408073914387a175a1a471847143717031) = box27686_16_gram478_run0 :=
  box27686_16_gram478_run0_eq

private def box27686_16_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram478_run0 0 0 1 10 (168941377703977) false).map Grid.toRows)
private def box27686_16_gram478_left : Option (Grid 12) := box27686_16_gram478_leftRows.map Grid.ofRows
private theorem box27686_16_gram478_left_eq : splitChild? row27686Orientation.signs box27686_16_gram478_run0 0 0 1 10 (168941377703977) false = box27686_16_gram478_left := by decide +kernel

private def box27686_16_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram478_run0 0 0 1 10 (168941377703977) true).map Grid.toRows)
private def box27686_16_gram478_right : Option (Grid 12) := box27686_16_gram478_rightRows.map Grid.ofRows
private theorem box27686_16_gram478_right_eq : splitChild? row27686Orientation.signs box27686_16_gram478_run0 0 0 1 10 (168941377703977) true = box27686_16_gram478_right := by decide +kernel

private def box27686_16_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram478_left.bind (run row27686Orientation.signs 32 0x769396737692637297627691914063b996b861a592a39671a651a621862161a590a39873a273827321737692a62196a092a032a0a9409740b3a861a5a67587a392a381a390a3a2732173a073a653635260525371a34132a0a273527375a1a471a3416320))).map Grid.toRows)
private def box27686_16_gram479_run0 : Option (Grid 12) := box27686_16_gram479_run0Rows.map Grid.ofRows
private theorem box27686_16_gram479_run0_eq : (box27686_16_gram478_left.bind (run row27686Orientation.signs 32 0x769396737692637297627691914063b996b861a592a39671a651a621862161a590a39873a273827321737692a62196a092a032a0a9409740b3a861a5a67587a392a381a390a3a2732173a073a653635260525371a34132a0a273527375a1a471a3416320)) = box27686_16_gram479_run0 := by decide +kernel

private def box27686_16_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram479_run0.bind (run row27686Orientation.signs 18 0x769396737692637297627691914063b996b861a592a39671a651a621862161a590a39873))).map Grid.toRows)
private def box27686_16_gram479_run32 : Option (Grid 12) := box27686_16_gram479_run32Rows.map Grid.ofRows
private theorem box27686_16_gram479_run32_eq : (box27686_16_gram479_run0.bind (run row27686Orientation.signs 18 0x769396737692637297627691914063b996b861a592a39671a651a621862161a590a39873)) = box27686_16_gram479_run32 := by decide +kernel

private theorem box27686_16_gram479_run : box27686_16_gram478_left.bind (run row27686Orientation.signs 50 0x769396737692637297627691914063b996b861a592a39671a651a621862161a590a39873a273827321737692a62196a092a032a0a9409740b3a861a5a67587a392a381a390a3a2732173a073a653635260525371a34132a0a273527375a1a471a3416320) = box27686_16_gram479_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x769396737692637297627691914063b996b861a592a39671a651a621862161a590a39873a273827321737692a62196a092a032a0a9409740b3a861a5a67587a392a381a390a3a2732173a073a653635260525371a34132a0a273527375a1a471a3416320 box27686_16_gram479_run0_eq (box27686_16_gram479_run32_eq)

def box27686_16_gram479 : Tree 12 := .close 50 0x769396737692637297627691914063b996b861a592a39671a651a621862161a590a39873a273827321737692a62196a092a032a0a9409740b3a861a5a67587a392a381a390a3a2732173a073a653635260525371a34132a0a273527375a1a471a3416320
private theorem box27686_16_gram479_checked : box27686_16_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram478_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram479_run (by decide +kernel)

private def box27686_16_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram478_right.bind (run row27686Orientation.signs 32 0xb162b261b2a8b1a8b19861a5a675b26581a321a3ba93b193ba83b57382732173a65391436352a34132a0a94098409140b7a8b3a884a743a787a380a3b783a273527387a175a153a182a180a1ba81a471a341a0316320))).map Grid.toRows)
private def box27686_16_gram480_run0 : Option (Grid 12) := box27686_16_gram480_run0Rows.map Grid.ofRows
private theorem box27686_16_gram480_run0_eq : (box27686_16_gram478_right.bind (run row27686Orientation.signs 32 0xb162b261b2a8b1a8b19861a5a675b26581a321a3ba93b193ba83b57382732173a65391436352a34132a0a94098409140b7a8b3a884a743a787a380a3b783a273527387a175a153a182a180a1ba81a471a341a0316320)) = box27686_16_gram480_run0 := by decide +kernel

private def box27686_16_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram480_run0.bind (run row27686Orientation.signs 11 0xb162b261b2a8b1a8b19861a5a675b26581a321a3ba93))).map Grid.toRows)
private def box27686_16_gram480_run32 : Option (Grid 12) := box27686_16_gram480_run32Rows.map Grid.ofRows
private theorem box27686_16_gram480_run32_eq : (box27686_16_gram480_run0.bind (run row27686Orientation.signs 11 0xb162b261b2a8b1a8b19861a5a675b26581a321a3ba93)) = box27686_16_gram480_run32 := by decide +kernel

private theorem box27686_16_gram480_run : box27686_16_gram478_right.bind (run row27686Orientation.signs 43 0xb162b261b2a8b1a8b19861a5a675b26581a321a3ba93b193ba83b57382732173a65391436352a34132a0a94098409140b7a8b3a884a743a787a380a3b783a273527387a175a153a182a180a1ba81a471a341a0316320) = box27686_16_gram480_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb162b261b2a8b1a8b19861a5a675b26581a321a3ba93b193ba83b57382732173a65391436352a34132a0a94098409140b7a8b3a884a743a787a380a3b783a273527387a175a153a182a180a1ba81a471a341a0316320 box27686_16_gram480_run0_eq (box27686_16_gram480_run32_eq)

def box27686_16_gram480 : Tree 12 := .close 43 0xb162b261b2a8b1a8b19861a5a675b26581a321a3ba93b193ba83b57382732173a65391436352a34132a0a94098409140b7a8b3a884a743a787a380a3b783a273527387a175a153a182a180a1ba81a471a341a0316320
private theorem box27686_16_gram480_checked : box27686_16_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram478_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram480_run (by decide +kernel)

def box27686_16_gram478 : Tree 12 := .split 30 0x75a332a0b398b1939873a27360525371974090a3527332a0a940b3a875a3a273a0735371a3414031327098408073914387a175a1a471847143717031 1 10 (168941377703977) box27686_16_gram479 box27686_16_gram480
private theorem box27686_16_gram478_checked : box27686_16_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram478_run box27686_16_gram478_left_eq box27686_16_gram478_right_eq box27686_16_gram479_checked box27686_16_gram480_checked

def box27686_16_gram476 : Tree 12 := .split 1 0x87a3 1 7 (-103224257095786) box27686_16_gram477 box27686_16_gram478
private theorem box27686_16_gram476_checked : box27686_16_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram476_run box27686_16_gram476_left_eq box27686_16_gram476_right_eq box27686_16_gram477_checked box27686_16_gram478_checked

def box27686_16_gram472 : Tree 12 := .split 6 0xa34184a787a387a175a1a471 3 7 (3991214769448) box27686_16_gram473 box27686_16_gram476
private theorem box27686_16_gram472_checked : box27686_16_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram471_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram472_run box27686_16_gram472_left_eq box27686_16_gram472_right_eq box27686_16_gram473_checked box27686_16_gram476_checked

private def box27686_16_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram471_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram481_run0 : Option (Grid 12) := box27686_16_gram481_run0Rows.map Grid.ofRows
private theorem box27686_16_gram481_run0_eq : (box27686_16_gram471_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram481_run0 := by decide +kernel

private theorem box27686_16_gram481_run : box27686_16_gram471_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram481_run0 :=
  box27686_16_gram481_run0_eq

def box27686_16_gram481 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram481_checked : box27686_16_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram471_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram481_run (by decide +kernel)

def box27686_16_gram471 : Tree 12 := .split 7 0x9741914092304031327091434371 1 10 (177128930547851) box27686_16_gram472 box27686_16_gram481
private theorem box27686_16_gram471_checked : box27686_16_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram470_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram471_run box27686_16_gram471_left_eq box27686_16_gram471_right_eq box27686_16_gram472_checked box27686_16_gram481_checked

private def box27686_16_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram470_right.bind (run row27686Orientation.signs 32 0x50a3a273527332a0a94075a371a3a273a341a0315031403132a09283a2738273a17387a1a47153714371a341a9318431a031327087a375a371a3a173a073a471a37143717031))).map Grid.toRows)
private def box27686_16_gram482_run0 : Option (Grid 12) := box27686_16_gram482_run0Rows.map Grid.ofRows
private theorem box27686_16_gram482_run0_eq : (box27686_16_gram470_right.bind (run row27686Orientation.signs 32 0x50a3a273527332a0a94075a371a3a273a341a0315031403132a09283a2738273a17387a1a47153714371a341a9318431a031327087a375a371a3a173a073a471a37143717031)) = box27686_16_gram482_run0 := by decide +kernel

private def box27686_16_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram482_run0.bind (run row27686Orientation.signs 3 0x50a3a2735273))).map Grid.toRows)
private def box27686_16_gram482_run32 : Option (Grid 12) := box27686_16_gram482_run32Rows.map Grid.ofRows
private theorem box27686_16_gram482_run32_eq : (box27686_16_gram482_run0.bind (run row27686Orientation.signs 3 0x50a3a2735273)) = box27686_16_gram482_run32 := by decide +kernel

private theorem box27686_16_gram482_run : box27686_16_gram470_right.bind (run row27686Orientation.signs 35 0x50a3a273527332a0a94075a371a3a273a341a0315031403132a09283a2738273a17387a1a47153714371a341a9318431a031327087a375a371a3a173a073a471a37143717031) = box27686_16_gram482_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x50a3a273527332a0a94075a371a3a273a341a0315031403132a09283a2738273a17387a1a47153714371a341a9318431a031327087a375a371a3a173a073a471a37143717031 box27686_16_gram482_run0_eq (box27686_16_gram482_run32_eq)

private def box27686_16_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram482_run32 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram482_left : Option (Grid 12) := box27686_16_gram482_leftRows.map Grid.ofRows
private theorem box27686_16_gram482_left_eq : splitChild? row27686Orientation.signs box27686_16_gram482_run32 0 0 3 7 (3991214769448) false = box27686_16_gram482_left := by decide +kernel

private def box27686_16_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram482_run32 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram482_right : Option (Grid 12) := box27686_16_gram482_rightRows.map Grid.ofRows
private theorem box27686_16_gram482_right_eq : splitChild? row27686Orientation.signs box27686_16_gram482_run32 0 0 3 7 (3991214769448) true = box27686_16_gram482_right := by decide +kernel

private def box27686_16_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram482_left.bind (run row27686Orientation.signs 32 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a65391436352605287a1a47184715471a37153714371a03170315031403132a0a9406320321081a787a375a371a321a390a3a2735273a1732173a0736052a37153714371703132a0))).map Grid.toRows)
private def box27686_16_gram483_run0 : Option (Grid 12) := box27686_16_gram483_run0Rows.map Grid.ofRows
private theorem box27686_16_gram483_run0_eq : (box27686_16_gram482_left.bind (run row27686Orientation.signs 32 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a65391436352605287a1a47184715471a37153714371a03170315031403132a0a9406320321081a787a375a371a321a390a3a2735273a1732173a0736052a37153714371703132a0)) = box27686_16_gram483_run0 := by decide +kernel

private def box27686_16_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram483_run0.bind (run row27686Orientation.signs 32 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a653914363526052))).map Grid.toRows)
private def box27686_16_gram483_run32 : Option (Grid 12) := box27686_16_gram483_run32Rows.map Grid.ofRows
private theorem box27686_16_gram483_run32_eq : (box27686_16_gram483_run0.bind (run row27686Orientation.signs 32 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a653914363526052)) = box27686_16_gram483_run32 := by decide +kernel

private def box27686_16_gram483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram483_run32.bind (run row27686Orientation.signs 18 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341))).map Grid.toRows)
private def box27686_16_gram483_run64 : Option (Grid 12) := box27686_16_gram483_run64Rows.map Grid.ofRows
private theorem box27686_16_gram483_run64_eq : (box27686_16_gram483_run32.bind (run row27686Orientation.signs 18 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341)) = box27686_16_gram483_run64 := by decide +kernel

private theorem box27686_16_gram483_run : box27686_16_gram482_left.bind (run row27686Orientation.signs 82 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a65391436352605287a1a47184715471a37153714371a03170315031403132a0a9406320321081a787a375a371a321a390a3a2735273a1732173a0736052a37153714371703132a0) = box27686_16_gram483_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a65391436352605287a1a47184715471a37153714371a03170315031403132a0a9406320321081a787a375a371a321a390a3a2735273a1732173a0736052a37153714371703132a0 box27686_16_gram483_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a653914363526052 box27686_16_gram483_run32_eq (box27686_16_gram483_run64_eq))

def box27686_16_gram483 : Tree 12 := .close 82 0x6190914060a996b898b696a561a5a67595a375a390a3a69395626352605276325371a341a031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a321a390a380a3a27382735273a1732173a0738073a65391436352605287a1a47184715471a37153714371a03170315031403132a0a9406320321081a787a375a371a321a390a3a2735273a1732173a0736052a37153714371703132a0
private theorem box27686_16_gram483_checked : box27686_16_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram483_run (by decide +kernel)

private def box27686_16_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram482_right.bind (run row27686Orientation.signs 32 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273a1732173a073a65391436352a47153714371a341a031703132a0a94043a771a3a2735273a471a341a031403132a0632043a775a3a273a173a0736052703132a0))).map Grid.toRows)
private def box27686_16_gram484_run0 : Option (Grid 12) := box27686_16_gram484_run0Rows.map Grid.ofRows
private theorem box27686_16_gram484_run0_eq : (box27686_16_gram482_right.bind (run row27686Orientation.signs 32 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273a1732173a073a65391436352a47153714371a341a031703132a0a94043a771a3a2735273a471a341a031403132a0632043a775a3a273a173a0736052703132a0)) = box27686_16_gram484_run0 := by decide +kernel

private def box27686_16_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram484_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273))).map Grid.toRows)
private def box27686_16_gram484_run32 : Option (Grid 12) := box27686_16_gram484_run32Rows.map Grid.ofRows
private theorem box27686_16_gram484_run32_eq : (box27686_16_gram484_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273)) = box27686_16_gram484_run32 := by decide +kernel

private def box27686_16_gram484_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram484_run32.bind (run row27686Orientation.signs 32 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341))).map Grid.toRows)
private def box27686_16_gram484_run64 : Option (Grid 12) := box27686_16_gram484_run64Rows.map Grid.ofRows
private theorem box27686_16_gram484_run64_eq : (box27686_16_gram484_run32.bind (run row27686Orientation.signs 32 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341)) = box27686_16_gram484_run64 := by decide +kernel

private def box27686_16_gram484_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram484_run64.bind (run row27686Orientation.signs 4 0x61a5a62161a59562))).map Grid.toRows)
private def box27686_16_gram484_run96 : Option (Grid 12) := box27686_16_gram484_run96Rows.map Grid.ofRows
private theorem box27686_16_gram484_run96_eq : (box27686_16_gram484_run64.bind (run row27686Orientation.signs 4 0x61a5a62161a59562)) = box27686_16_gram484_run96 := by decide +kernel

private theorem box27686_16_gram484_run : box27686_16_gram482_right.bind (run row27686Orientation.signs 100 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273a1732173a073a65391436352a47153714371a341a031703132a0a94043a771a3a2735273a471a341a031403132a0632043a775a3a273a173a0736052703132a0) = box27686_16_gram484_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273a1732173a073a65391436352a47153714371a341a031703132a0a94043a771a3a2735273a471a341a031403132a0632043a775a3a273a173a0736052703132a0 box27686_16_gram484_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273 box27686_16_gram484_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341 box27686_16_gram484_run64_eq (box27686_16_gram484_run96_eq)))

private def box27686_16_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram484_run96 0 0 1 7 (-80938144597646) false).map Grid.toRows)
private def box27686_16_gram484_left : Option (Grid 12) := box27686_16_gram484_leftRows.map Grid.ofRows
private theorem box27686_16_gram484_left_eq : splitChild? row27686Orientation.signs box27686_16_gram484_run96 0 0 1 7 (-80938144597646) false = box27686_16_gram484_left := by decide +kernel

private def box27686_16_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram484_run96 0 0 1 7 (-80938144597646) true).map Grid.toRows)
private def box27686_16_gram484_right : Option (Grid 12) := box27686_16_gram484_rightRows.map Grid.ofRows
private theorem box27686_16_gram484_right_eq : splitChild? row27686Orientation.signs box27686_16_gram484_run96 0 0 1 7 (-80938144597646) true = box27686_16_gram484_right := by decide +kernel

private def box27686_16_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram484_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296715471537176219540914096b861a575a392a390a39873a27352737692956250314031a621862192a032a0a940984097402173a0738073a471847154715371437197417031))).map Grid.toRows)
private def box27686_16_gram485_run0 : Option (Grid 12) := box27686_16_gram485_run0Rows.map Grid.ofRows
private theorem box27686_16_gram485_run0_eq : (box27686_16_gram484_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296715471537176219540914096b861a575a392a390a39873a27352737692956250314031a621862192a032a0a940984097402173a0738073a471847154715371437197417031)) = box27686_16_gram485_run0 := by decide +kernel

private def box27686_16_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram485_run0.bind (run row27686Orientation.signs 8 0x92659574975395629652967154715371))).map Grid.toRows)
private def box27686_16_gram485_run32 : Option (Grid 12) := box27686_16_gram485_run32Rows.map Grid.ofRows
private theorem box27686_16_gram485_run32_eq : (box27686_16_gram485_run0.bind (run row27686Orientation.signs 8 0x92659574975395629652967154715371)) = box27686_16_gram485_run32 := by decide +kernel

private theorem box27686_16_gram485_run : box27686_16_gram484_left.bind (run row27686Orientation.signs 40 0x9265957497539562965296715471537176219540914096b861a575a392a390a39873a27352737692956250314031a621862192a032a0a940984097402173a0738073a471847154715371437197417031) = box27686_16_gram485_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x9265957497539562965296715471537176219540914096b861a575a392a390a39873a27352737692956250314031a621862192a032a0a940984097402173a0738073a471847154715371437197417031 box27686_16_gram485_run0_eq (box27686_16_gram485_run32_eq)

def box27686_16_gram485 : Tree 12 := .close 40 0x9265957497539562965296715471537176219540914096b861a575a392a390a39873a27352737692956250314031a621862192a032a0a940984097402173a0738073a471847154715371437197417031
private theorem box27686_16_gram485_checked : box27686_16_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram485_run (by decide +kernel)

private def box27686_16_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram484_right.bind (run row27686Orientation.signs 32 0x96b898b696a5a675957475a3a693a953975395629652635276329671547153719741a34186217621632192a032a0a940984097409540914084a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a07380735073914376a287a1a47184715471a371537143717031a621))).map Grid.toRows)
private def box27686_16_gram486_run0 : Option (Grid 12) := box27686_16_gram486_run0Rows.map Grid.ofRows
private theorem box27686_16_gram486_run0_eq : (box27686_16_gram484_right.bind (run row27686Orientation.signs 32 0x96b898b696a5a675957475a3a693a953975395629652635276329671547153719741a34186217621632192a032a0a940984097409540914084a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a07380735073914376a287a1a47184715471a371537143717031a621)) = box27686_16_gram486_run0 := by decide +kernel

private def box27686_16_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram486_run0.bind (run row27686Orientation.signs 26 0x96b898b696a5a675957475a3a693a953975395629652635276329671547153719741a34186217621632192a032a0a94098409740))).map Grid.toRows)
private def box27686_16_gram486_run32 : Option (Grid 12) := box27686_16_gram486_run32Rows.map Grid.ofRows
private theorem box27686_16_gram486_run32_eq : (box27686_16_gram486_run0.bind (run row27686Orientation.signs 26 0x96b898b696a5a675957475a3a693a953975395629652635276329671547153719741a34186217621632192a032a0a94098409740)) = box27686_16_gram486_run32 := by decide +kernel

private theorem box27686_16_gram486_run : box27686_16_gram484_right.bind (run row27686Orientation.signs 58 0x96b898b696a5a675957475a3a693a953975395629652635276329671547153719741a34186217621632192a032a0a940984097409540914084a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a07380735073914376a287a1a47184715471a371537143717031a621) = box27686_16_gram486_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x96b898b696a5a675957475a3a693a953975395629652635276329671547153719741a34186217621632192a032a0a940984097409540914084a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a07380735073914376a287a1a47184715471a371537143717031a621 box27686_16_gram486_run0_eq (box27686_16_gram486_run32_eq)

def box27686_16_gram486 : Tree 12 := .close 58 0x96b898b696a5a675957475a3a693a953975395629652635276329671547153719741a34186217621632192a032a0a940984097409540914084a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a07380735073914376a287a1a47184715471a371537143717031a621
private theorem box27686_16_gram486_checked : box27686_16_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram484_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram486_run (by decide +kernel)

def box27686_16_gram484 : Tree 12 := .split 100 0x61a5a62161a59562a62132a061a592a321a3a273827352732173a62192a032a0a940914061a521a390a3a273a031a62132a0a94061a5a67575a381a321a390a3a273a4715371a341a0314031a62132a0a94043a761a587a375a321a390a3a273a1732173a073a4714371a341a03170314031a62132a0a94043a761a5a67575a371a321a390a3a273a1732173a073a65391436352a47153714371a341a031703132a0a94043a771a3a2735273a471a341a031403132a0632043a775a3a273a173a0736052703132a0 1 7 (-80938144597646) box27686_16_gram485 box27686_16_gram486
private theorem box27686_16_gram484_checked : box27686_16_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram482_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram484_run box27686_16_gram484_left_eq box27686_16_gram484_right_eq box27686_16_gram485_checked box27686_16_gram486_checked

def box27686_16_gram482 : Tree 12 := .split 35 0x50a3a273527332a0a94075a371a3a273a341a0315031403132a09283a2738273a17387a1a47153714371a341a9318431a031327087a375a371a3a173a073a471a37143717031 3 7 (3991214769448) box27686_16_gram483 box27686_16_gram484
private theorem box27686_16_gram482_checked : box27686_16_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram482_run box27686_16_gram482_left_eq box27686_16_gram482_right_eq box27686_16_gram483_checked box27686_16_gram484_checked

def box27686_16_gram470 : Tree 12 := .split 2 0x954143a7 1 7 (-91868952818804) box27686_16_gram471 box27686_16_gram482
theorem box27686_16_gram470_checked : box27686_16_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram462_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram470_run box27686_16_gram470_left_eq box27686_16_gram470_right_eq box27686_16_gram471_checked box27686_16_gram482_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
