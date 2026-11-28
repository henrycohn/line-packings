module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00.Bounds

/-! # Gram checks for row 22706 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram0_left.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box22706_0_gram1_run0 : Option (Grid 12) := box22706_0_gram1_run0Rows.map Grid.ofRows
private theorem box22706_0_gram1_run0_eq : (box22706_0_gram0_left.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153435121303210)) = box22706_0_gram1_run0 := by decide +kernel

private theorem box22706_0_gram1_run : box22706_0_gram0_left.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153435121303210) = box22706_0_gram1_run0 :=
  box22706_0_gram1_run0_eq

private def box22706_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram1_run0 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box22706_0_gram1_left : Option (Grid 12) := box22706_0_gram1_leftRows.map Grid.ofRows
private theorem box22706_0_gram1_left_eq : splitChild? row22706Orientation.signs box22706_0_gram1_run0 0 0 4 5 (64902393225976) false = box22706_0_gram1_left := by decide +kernel

private def box22706_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram1_run0 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box22706_0_gram1_right : Option (Grid 12) := box22706_0_gram1_rightRows.map Grid.ofRows
private theorem box22706_0_gram1_right_eq : splitChild? row22706Orientation.signs box22706_0_gram1_run0 0 0 4 5 (64902393225976) true = box22706_0_gram1_right := by decide +kernel

private def box22706_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram1_left.bind (run row22706Orientation.signs 28 0x4096647575647654605490a37642753254a1a051a34132a064904260a940654042a550647354a154605490a3a25354a1a051a341a1544351))).map Grid.toRows)
private def box22706_0_gram2_run0 : Option (Grid 12) := box22706_0_gram2_run0Rows.map Grid.ofRows
private theorem box22706_0_gram2_run0_eq : (box22706_0_gram1_left.bind (run row22706Orientation.signs 28 0x4096647575647654605490a37642753254a1a051a34132a064904260a940654042a550647354a154605490a3a25354a1a051a341a1544351)) = box22706_0_gram2_run0 := by decide +kernel

private theorem box22706_0_gram2_run : box22706_0_gram1_left.bind (run row22706Orientation.signs 28 0x4096647575647654605490a37642753254a1a051a34132a064904260a940654042a550647354a154605490a3a25354a1a051a341a1544351) = box22706_0_gram2_run0 :=
  box22706_0_gram2_run0_eq

def box22706_0_gram2 : Tree 12 := .close 28 0x4096647575647654605490a37642753254a1a051a34132a064904260a940654042a550647354a154605490a3a25354a1a051a341a1544351
private theorem box22706_0_gram2_checked : box22706_0_gram2.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram2_run (by decide +kernel)

private def box22706_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154))).map Grid.toRows)
private def box22706_0_gram3_run0 : Option (Grid 12) := box22706_0_gram3_run0Rows.map Grid.ofRows
private theorem box22706_0_gram3_run0_eq : (box22706_0_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154)) = box22706_0_gram3_run0 := by decide +kernel

private theorem box22706_0_gram3_run : box22706_0_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154) = box22706_0_gram3_run0 :=
  box22706_0_gram3_run0_eq

private def box22706_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram3_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box22706_0_gram3_left : Option (Grid 12) := box22706_0_gram3_leftRows.map Grid.ofRows
private theorem box22706_0_gram3_left_eq : splitChild? row22706Orientation.signs box22706_0_gram3_run0 0 0 0 5 (160921300411226) false = box22706_0_gram3_left := by decide +kernel

private def box22706_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram3_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box22706_0_gram3_right : Option (Grid 12) := box22706_0_gram3_rightRows.map Grid.ofRows
private theorem box22706_0_gram3_right_eq : splitChild? row22706Orientation.signs box22706_0_gram3_run0 0 0 0 5 (160921300411226) true = box22706_0_gram3_right := by decide +kernel

private def box22706_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram3_left.bind (run row22706Orientation.signs 32 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a2536152605276427532735142514051a34185317621502164909560546064502150a64095406540213061205310321095626052a051405150216490546021506540213032106052502121506540))).map Grid.toRows)
private def box22706_0_gram4_run0 : Option (Grid 12) := box22706_0_gram4_run0Rows.map Grid.ofRows
private theorem box22706_0_gram4_run0_eq : (box22706_0_gram3_left.bind (run row22706Orientation.signs 32 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a2536152605276427532735142514051a34185317621502164909560546064502150a64095406540213061205310321095626052a051405150216490546021506540213032106052502121506540)) = box22706_0_gram4_run0 := by decide +kernel

private def box22706_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram4_run0.bind (run row22706Orientation.signs 32 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a253615260527642753273514251))).map Grid.toRows)
private def box22706_0_gram4_run32 : Option (Grid 12) := box22706_0_gram4_run32Rows.map Grid.ofRows
private theorem box22706_0_gram4_run32_eq : (box22706_0_gram4_run0.bind (run row22706Orientation.signs 32 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a253615260527642753273514251)) = box22706_0_gram4_run32 := by decide +kernel

private def box22706_0_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram4_run32.bind (run row22706Orientation.signs 20 0xb186b1a561a5a674a7547654a154b583b3a254628532753286718271735142515341762143216490))).map Grid.toRows)
private def box22706_0_gram4_run64 : Option (Grid 12) := box22706_0_gram4_run64Rows.map Grid.ofRows
private theorem box22706_0_gram4_run64_eq : (box22706_0_gram4_run32.bind (run row22706Orientation.signs 20 0xb186b1a561a5a674a7547654a154b583b3a254628532753286718271735142515341762143216490)) = box22706_0_gram4_run64 := by decide +kernel

private theorem box22706_0_gram4_run : box22706_0_gram3_left.bind (run row22706Orientation.signs 84 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a2536152605276427532735142514051a34185317621502164909560546064502150a64095406540213061205310321095626052a051405150216490546021506540213032106052502121506540) = box22706_0_gram4_run64 :=
  run_from_eq row22706Orientation.signs 32 52 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a2536152605276427532735142514051a34185317621502164909560546064502150a64095406540213061205310321095626052a051405150216490546021506540213032106052502121506540 box22706_0_gram4_run0_eq (run_from_eq row22706Orientation.signs 32 20 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a253615260527642753273514251 box22706_0_gram4_run32_eq (box22706_0_gram4_run64_eq))

def box22706_0_gram4 : Tree 12 := .close 84 0xb186b1a561a5a674a7547654a154b583b3a25462853275328671827173514251534176214321649054604260645021506540213053206120321086baa8b6b2a6a895a3958675a974a6747164a7549754765460549853a7539753a2536152605276427532735142514051a34185317621502164909560546064502150a64095406540213061205310321095626052a051405150216490546021506540213032106052502121506540
private theorem box22706_0_gram4_checked : box22706_0_gram4.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram4_run (by decide +kernel)

private theorem box22706_0_gram5_run : box22706_0_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_0_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_0_gram3_right

private def box22706_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram3_right 0 0 4 5 (88111547529221) false).map Grid.toRows)
private def box22706_0_gram5_left : Option (Grid 12) := box22706_0_gram5_leftRows.map Grid.ofRows
private theorem box22706_0_gram5_left_eq : splitChild? row22706Orientation.signs box22706_0_gram3_right 0 0 4 5 (88111547529221) false = box22706_0_gram5_left := by decide +kernel

private def box22706_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram3_right 0 0 4 5 (88111547529221) true).map Grid.toRows)
private def box22706_0_gram5_right : Option (Grid 12) := box22706_0_gram5_rightRows.map Grid.ofRows
private theorem box22706_0_gram5_right_eq : splitChild? row22706Orientation.signs box22706_0_gram3_right 0 0 4 5 (88111547529221) true = box22706_0_gram5_right := by decide +kernel

private def box22706_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram5_left.bind (run row22706Orientation.signs 6 0xa640a751a051a341a1544351))).map Grid.toRows)
private def box22706_0_gram6_run0 : Option (Grid 12) := box22706_0_gram6_run0Rows.map Grid.ofRows
private theorem box22706_0_gram6_run0_eq : (box22706_0_gram5_left.bind (run row22706Orientation.signs 6 0xa640a751a051a341a1544351)) = box22706_0_gram6_run0 := by decide +kernel

private theorem box22706_0_gram6_run : box22706_0_gram5_left.bind (run row22706Orientation.signs 6 0xa640a751a051a341a1544351) = box22706_0_gram6_run0 :=
  box22706_0_gram6_run0_eq

private def box22706_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram6_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22706_0_gram6_left : Option (Grid 12) := box22706_0_gram6_leftRows.map Grid.ofRows
private theorem box22706_0_gram6_left_eq : splitChild? row22706Orientation.signs box22706_0_gram6_run0 0 0 0 5 (182539309728336) false = box22706_0_gram6_left := by decide +kernel

private def box22706_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram6_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22706_0_gram6_right : Option (Grid 12) := box22706_0_gram6_rightRows.map Grid.ofRows
private theorem box22706_0_gram6_right_eq : splitChild? row22706Orientation.signs box22706_0_gram6_run0 0 0 0 5 (182539309728336) true = box22706_0_gram6_right := by decide +kernel

private def box22706_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram6_left.bind (run row22706Orientation.signs 31 0x625442535462645265425341423164904260213032104395605421539562605292a06490a940654021303210a2536052a3514351a0514051215065405310))).map Grid.toRows)
private def box22706_0_gram7_run0 : Option (Grid 12) := box22706_0_gram7_run0Rows.map Grid.ofRows
private theorem box22706_0_gram7_run0_eq : (box22706_0_gram6_left.bind (run row22706Orientation.signs 31 0x625442535462645265425341423164904260213032104395605421539562605292a06490a940654021303210a2536052a3514351a0514051215065405310)) = box22706_0_gram7_run0 := by decide +kernel

private theorem box22706_0_gram7_run : box22706_0_gram6_left.bind (run row22706Orientation.signs 31 0x625442535462645265425341423164904260213032104395605421539562605292a06490a940654021303210a2536052a3514351a0514051215065405310) = box22706_0_gram7_run0 :=
  box22706_0_gram7_run0_eq

def box22706_0_gram7 : Tree 12 := .close 31 0x625442535462645265425341423164904260213032104395605421539562605292a06490a940654021303210a2536052a3514351a0514051215065405310
private theorem box22706_0_gram7_checked : box22706_0_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram7_run (by decide +kernel)

private def box22706_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram6_right.bind (run row22706Orientation.signs 32 0xb296b9a260526490b29661a5b9a2b296b9a2b296b9a2b296a253b9a280328271a82192a03210b1a592a3a2532153b5a2a9403210b2a6a25321538271a351a0514051215065405310))).map Grid.toRows)
private def box22706_0_gram8_run0 : Option (Grid 12) := box22706_0_gram8_run0Rows.map Grid.ofRows
private theorem box22706_0_gram8_run0_eq : (box22706_0_gram6_right.bind (run row22706Orientation.signs 32 0xb296b9a260526490b29661a5b9a2b296b9a2b296b9a2b296a253b9a280328271a82192a03210b1a592a3a2532153b5a2a9403210b2a6a25321538271a351a0514051215065405310)) = box22706_0_gram8_run0 := by decide +kernel

private def box22706_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram8_run0.bind (run row22706Orientation.signs 4 0xb296b9a260526490))).map Grid.toRows)
private def box22706_0_gram8_run32 : Option (Grid 12) := box22706_0_gram8_run32Rows.map Grid.ofRows
private theorem box22706_0_gram8_run32_eq : (box22706_0_gram8_run0.bind (run row22706Orientation.signs 4 0xb296b9a260526490)) = box22706_0_gram8_run32 := by decide +kernel

private theorem box22706_0_gram8_run : box22706_0_gram6_right.bind (run row22706Orientation.signs 36 0xb296b9a260526490b29661a5b9a2b296b9a2b296b9a2b296a253b9a280328271a82192a03210b1a592a3a2532153b5a2a9403210b2a6a25321538271a351a0514051215065405310) = box22706_0_gram8_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0xb296b9a260526490b29661a5b9a2b296b9a2b296b9a2b296a253b9a280328271a82192a03210b1a592a3a2532153b5a2a9403210b2a6a25321538271a351a0514051215065405310 box22706_0_gram8_run0_eq (box22706_0_gram8_run32_eq)

private def box22706_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram8_run32 0 0 4 5 (76506970377598) false).map Grid.toRows)
private def box22706_0_gram8_left : Option (Grid 12) := box22706_0_gram8_leftRows.map Grid.ofRows
private theorem box22706_0_gram8_left_eq : splitChild? row22706Orientation.signs box22706_0_gram8_run32 0 0 4 5 (76506970377598) false = box22706_0_gram8_left := by decide +kernel

private def box22706_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram8_run32 0 0 4 5 (76506970377598) true).map Grid.toRows)
private def box22706_0_gram8_right : Option (Grid 12) := box22706_0_gram8_rightRows.map Grid.ofRows
private theorem box22706_0_gram8_right_eq : splitChild? row22706Orientation.signs box22706_0_gram8_run32 0 0 4 5 (76506970377598) true = box22706_0_gram8_right := by decide +kernel

private def box22706_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram8_left.bind (run row22706Orientation.signs 23 0xa8b6a674a754a83286b186718271a34186ba64756175a67475647164a75476546154b1a276424351426042506540))).map Grid.toRows)
private def box22706_0_gram9_run0 : Option (Grid 12) := box22706_0_gram9_run0Rows.map Grid.ofRows
private theorem box22706_0_gram9_run0_eq : (box22706_0_gram8_left.bind (run row22706Orientation.signs 23 0xa8b6a674a754a83286b186718271a34186ba64756175a67475647164a75476546154b1a276424351426042506540)) = box22706_0_gram9_run0 := by decide +kernel

private theorem box22706_0_gram9_run : box22706_0_gram8_left.bind (run row22706Orientation.signs 23 0xa8b6a674a754a83286b186718271a34186ba64756175a67475647164a75476546154b1a276424351426042506540) = box22706_0_gram9_run0 :=
  box22706_0_gram9_run0_eq

def box22706_0_gram9 : Tree 12 := .close 23 0xa8b6a674a754a83286b186718271a34186ba64756175a67475647164a75476546154b1a276424351426042506540
private theorem box22706_0_gram9_checked : box22706_0_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram9_run (by decide +kernel)

private def box22706_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram8_right.bind (run row22706Orientation.signs 28 0x7654756276b1b7816540b18761a56175b7a47654b1a260527642b781b460a6406540b29671a4a754a154b0834253b9a2b3a2b1a243514051))).map Grid.toRows)
private def box22706_0_gram10_run0 : Option (Grid 12) := box22706_0_gram10_run0Rows.map Grid.ofRows
private theorem box22706_0_gram10_run0_eq : (box22706_0_gram8_right.bind (run row22706Orientation.signs 28 0x7654756276b1b7816540b18761a56175b7a47654b1a260527642b781b460a6406540b29671a4a754a154b0834253b9a2b3a2b1a243514051)) = box22706_0_gram10_run0 := by decide +kernel

private theorem box22706_0_gram10_run : box22706_0_gram8_right.bind (run row22706Orientation.signs 28 0x7654756276b1b7816540b18761a56175b7a47654b1a260527642b781b460a6406540b29671a4a754a154b0834253b9a2b3a2b1a243514051) = box22706_0_gram10_run0 :=
  box22706_0_gram10_run0_eq

def box22706_0_gram10 : Tree 12 := .close 28 0x7654756276b1b7816540b18761a56175b7a47654b1a260527642b781b460a6406540b29671a4a754a154b0834253b9a2b3a2b1a243514051
private theorem box22706_0_gram10_checked : box22706_0_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box22706_0_gram10_run (by decide +kernel)

def box22706_0_gram8 : Tree 12 := .split 36 0xb296b9a260526490b29661a5b9a2b296b9a2b296b9a2b296a253b9a280328271a82192a03210b1a592a3a2532153b5a2a9403210b2a6a25321538271a351a0514051215065405310 4 5 (76506970377598) box22706_0_gram9 box22706_0_gram10
private theorem box22706_0_gram8_checked : box22706_0_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram8_run box22706_0_gram8_left_eq box22706_0_gram8_right_eq box22706_0_gram9_checked box22706_0_gram10_checked

def box22706_0_gram6 : Tree 12 := .split 6 0xa640a751a051a341a1544351 0 5 (182539309728336) box22706_0_gram7 box22706_0_gram8
private theorem box22706_0_gram6_checked : box22706_0_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_0_gram6_run box22706_0_gram6_left_eq box22706_0_gram6_right_eq box22706_0_gram7_checked box22706_0_gram8_checked

private def box22706_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram5_right.bind (run row22706Orientation.signs 10 0x8571a64071a4a754a253a751a051a341a1544051))).map Grid.toRows)
private def box22706_0_gram11_run0 : Option (Grid 12) := box22706_0_gram11_run0Rows.map Grid.ofRows
private theorem box22706_0_gram11_run0_eq : (box22706_0_gram5_right.bind (run row22706Orientation.signs 10 0x8571a64071a4a754a253a751a051a341a1544051)) = box22706_0_gram11_run0 := by decide +kernel

private theorem box22706_0_gram11_run : box22706_0_gram5_right.bind (run row22706Orientation.signs 10 0x8571a64071a4a754a253a751a051a341a1544051) = box22706_0_gram11_run0 :=
  box22706_0_gram11_run0_eq

private def box22706_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram11_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22706_0_gram11_left : Option (Grid 12) := box22706_0_gram11_leftRows.map Grid.ofRows
private theorem box22706_0_gram11_left_eq : splitChild? row22706Orientation.signs box22706_0_gram11_run0 0 0 0 5 (182539309728336) false = box22706_0_gram11_left := by decide +kernel

private def box22706_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram11_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22706_0_gram11_right : Option (Grid 12) := box22706_0_gram11_rightRows.map Grid.ofRows
private theorem box22706_0_gram11_right_eq : splitChild? row22706Orientation.signs box22706_0_gram11_run0 0 0 0 5 (182539309728336) true = box22706_0_gram11_right := by decide +kernel

private def box22706_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram11_left.bind (run row22706Orientation.signs 29 0xb38585b4b5a4b4a0b4608475b083b3a2b062a341a3216490843021303210b2a6a2536052a3514351a051805140518531a3213250215065405310))).map Grid.toRows)
private def box22706_0_gram12_run0 : Option (Grid 12) := box22706_0_gram12_run0Rows.map Grid.ofRows
private theorem box22706_0_gram12_run0_eq : (box22706_0_gram11_left.bind (run row22706Orientation.signs 29 0xb38585b4b5a4b4a0b4608475b083b3a2b062a341a3216490843021303210b2a6a2536052a3514351a051805140518531a3213250215065405310)) = box22706_0_gram12_run0 := by decide +kernel

private theorem box22706_0_gram12_run : box22706_0_gram11_left.bind (run row22706Orientation.signs 29 0xb38585b4b5a4b4a0b4608475b083b3a2b062a341a3216490843021303210b2a6a2536052a3514351a051805140518531a3213250215065405310) = box22706_0_gram12_run0 :=
  box22706_0_gram12_run0_eq

def box22706_0_gram12 : Tree 12 := .close 29 0xb38585b4b5a4b4a0b4608475b083b3a2b062a341a3216490843021303210b2a6a2536052a3514351a051805140518531a3213250215065405310
private theorem box22706_0_gram12_checked : box22706_0_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram12_run (by decide +kernel)

private def box22706_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram11_right.bind (run row22706Orientation.signs 32 0xa82164908430321086ba8064a2532153b3a2b062615260528271a64065408430321086bab2a621536052a82165403210a25321536490a640321021538271a351a051405121505310))).map Grid.toRows)
private def box22706_0_gram13_run0 : Option (Grid 12) := box22706_0_gram13_run0Rows.map Grid.ofRows
private theorem box22706_0_gram13_run0_eq : (box22706_0_gram11_right.bind (run row22706Orientation.signs 32 0xa82164908430321086ba8064a2532153b3a2b062615260528271a64065408430321086bab2a621536052a82165403210a25321536490a640321021538271a351a051405121505310)) = box22706_0_gram13_run0 := by decide +kernel

private def box22706_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram13_run0.bind (run row22706Orientation.signs 4 0xa821649084303210))).map Grid.toRows)
private def box22706_0_gram13_run32 : Option (Grid 12) := box22706_0_gram13_run32Rows.map Grid.ofRows
private theorem box22706_0_gram13_run32_eq : (box22706_0_gram13_run0.bind (run row22706Orientation.signs 4 0xa821649084303210)) = box22706_0_gram13_run32 := by decide +kernel

private theorem box22706_0_gram13_run : box22706_0_gram11_right.bind (run row22706Orientation.signs 36 0xa82164908430321086ba8064a2532153b3a2b062615260528271a64065408430321086bab2a621536052a82165403210a25321536490a640321021538271a351a051405121505310) = box22706_0_gram13_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0xa82164908430321086ba8064a2532153b3a2b062615260528271a64065408430321086bab2a621536052a82165403210a25321536490a640321021538271a351a051405121505310 box22706_0_gram13_run0_eq (box22706_0_gram13_run32_eq)

private def box22706_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram13_run32 0 0 4 5 (99716124680843) false).map Grid.toRows)
private def box22706_0_gram13_left : Option (Grid 12) := box22706_0_gram13_leftRows.map Grid.ofRows
private theorem box22706_0_gram13_left_eq : splitChild? row22706Orientation.signs box22706_0_gram13_run32 0 0 4 5 (99716124680843) false = box22706_0_gram13_left := by decide +kernel

private def box22706_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_0_gram13_run32 0 0 4 5 (99716124680843) true).map Grid.toRows)
private def box22706_0_gram13_right : Option (Grid 12) := box22706_0_gram13_rightRows.map Grid.ofRows
private theorem box22706_0_gram13_right_eq : splitChild? row22706Orientation.signs box22706_0_gram13_run32 0 0 4 5 (99716124680843) true = box22706_0_gram13_right := by decide +kernel

private def box22706_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram13_left.bind (run row22706Orientation.signs 29 0xb485847585b4b5a48532b4a0b4608430b4a9b083b3a282718061a051a341b9a0a940b2a661a5847571a4a754a1546154a054b083435140516540))).map Grid.toRows)
private def box22706_0_gram14_run0 : Option (Grid 12) := box22706_0_gram14_run0Rows.map Grid.ofRows
private theorem box22706_0_gram14_run0_eq : (box22706_0_gram13_left.bind (run row22706Orientation.signs 29 0xb485847585b4b5a48532b4a0b4608430b4a9b083b3a282718061a051a341b9a0a940b2a661a5847571a4a754a1546154a054b083435140516540)) = box22706_0_gram14_run0 := by decide +kernel

private theorem box22706_0_gram14_run : box22706_0_gram13_left.bind (run row22706Orientation.signs 29 0xb485847585b4b5a48532b4a0b4608430b4a9b083b3a282718061a051a341b9a0a940b2a661a5847571a4a754a1546154a054b083435140516540) = box22706_0_gram14_run0 :=
  box22706_0_gram14_run0_eq

def box22706_0_gram14 : Tree 12 := .close 29 0xb485847585b4b5a48532b4a0b4608430b4a9b083b3a282718061a051a341b9a0a940b2a661a5847571a4a754a1546154a054b083435140516540
private theorem box22706_0_gram14_checked : box22706_0_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_0_gram14_run (by decide +kernel)

private def box22706_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_0_gram13_right.bind (run row22706Orientation.signs 27 0xa53232a0a3b8a8b6a2b6b283a253b3a28642a83284718271a351a051a640843086bab2a671a48064a754a154a054425343514051a640))).map Grid.toRows)
private def box22706_0_gram15_run0 : Option (Grid 12) := box22706_0_gram15_run0Rows.map Grid.ofRows
private theorem box22706_0_gram15_run0_eq : (box22706_0_gram13_right.bind (run row22706Orientation.signs 27 0xa53232a0a3b8a8b6a2b6b283a253b3a28642a83284718271a351a051a640843086bab2a671a48064a754a154a054425343514051a640)) = box22706_0_gram15_run0 := by decide +kernel

private theorem box22706_0_gram15_run : box22706_0_gram13_right.bind (run row22706Orientation.signs 27 0xa53232a0a3b8a8b6a2b6b283a253b3a28642a83284718271a351a051a640843086bab2a671a48064a754a154a054425343514051a640) = box22706_0_gram15_run0 :=
  box22706_0_gram15_run0_eq

def box22706_0_gram15 : Tree 12 := .close 27 0xa53232a0a3b8a8b6a2b6b283a253b3a28642a83284718271a351a051a640843086bab2a671a48064a754a154a054425343514051a640
private theorem box22706_0_gram15_checked : box22706_0_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_0_gram15_run (by decide +kernel)

def box22706_0_gram13 : Tree 12 := .split 36 0xa82164908430321086ba8064a2532153b3a2b062615260528271a64065408430321086bab2a621536052a82165403210a25321536490a640321021538271a351a051405121505310 4 5 (99716124680843) box22706_0_gram14 box22706_0_gram15
private theorem box22706_0_gram13_checked : box22706_0_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram13_run box22706_0_gram13_left_eq box22706_0_gram13_right_eq box22706_0_gram14_checked box22706_0_gram15_checked

def box22706_0_gram11 : Tree 12 := .split 10 0x8571a64071a4a754a253a751a051a341a1544051 0 5 (182539309728336) box22706_0_gram12 box22706_0_gram13
private theorem box22706_0_gram11_checked : box22706_0_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram11_run box22706_0_gram11_left_eq box22706_0_gram11_right_eq box22706_0_gram12_checked box22706_0_gram13_checked

def box22706_0_gram5 : Tree 12 := .split 0 0x0 4 5 (88111547529221) box22706_0_gram6 box22706_0_gram11
private theorem box22706_0_gram5_checked : box22706_0_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram5_run box22706_0_gram5_left_eq box22706_0_gram5_right_eq box22706_0_gram6_checked box22706_0_gram11_checked

def box22706_0_gram3 : Tree 12 := .split 2 0xa251a154 0 5 (160921300411226) box22706_0_gram4 box22706_0_gram5
private theorem box22706_0_gram3_checked : box22706_0_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_0_gram3_run box22706_0_gram3_left_eq box22706_0_gram3_right_eq box22706_0_gram4_checked box22706_0_gram5_checked

def box22706_0_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153435121303210 4 5 (64902393225976) box22706_0_gram2 box22706_0_gram3
theorem box22706_0_gram1_checked : box22706_0_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_0_gram1_run box22706_0_gram1_left_eq box22706_0_gram1_right_eq box22706_0_gram2_checked box22706_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
