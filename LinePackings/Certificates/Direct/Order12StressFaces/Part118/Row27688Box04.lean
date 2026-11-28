module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27688_4_start : Option (Grid 12) := box27688_4_startRows.map Grid.ofRows
private theorem box27688_4_start_eq : (some (angleStart row27688Pattern row27688Cuts (205265626766245, 205635062673177))) = box27688_4_start := by decide +kernel

private def box27688_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_start.bind (run row27688Orientation.signs 10 0x8051b276508376b2805173a8438597b450845481))).map Grid.toRows)
private def box27688_4_gram0_run0 : Option (Grid 12) := box27688_4_gram0_run0Rows.map Grid.ofRows
private theorem box27688_4_gram0_run0_eq : (box27688_4_start.bind (run row27688Orientation.signs 10 0x8051b276508376b2805173a8438597b450845481)) = box27688_4_gram0_run0 := by decide +kernel

private theorem box27688_4_gram0_run : box27688_4_start.bind (run row27688Orientation.signs 10 0x8051b276508376b2805173a8438597b450845481) = box27688_4_gram0_run0 :=
  box27688_4_gram0_run0_eq

private def box27688_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram0_run0 0 0 1 7 (-111770001300544) false).map Grid.toRows)
private def box27688_4_gram0_left : Option (Grid 12) := box27688_4_gram0_leftRows.map Grid.ofRows
private theorem box27688_4_gram0_left_eq : splitChild? row27688Orientation.signs box27688_4_gram0_run0 0 0 1 7 (-111770001300544) false = box27688_4_gram0_left := by decide +kernel

private def box27688_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram0_run0 0 0 1 7 (-111770001300544) true).map Grid.toRows)
private def box27688_4_gram0_right : Option (Grid 12) := box27688_4_gram0_rightRows.map Grid.ofRows
private theorem box27688_4_gram0_right_eq : splitChild? row27688Orientation.signs box27688_4_gram0_run0 0 0 1 7 (-111770001300544) true = box27688_4_gram0_right := by decide +kernel

private def box27688_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram0_left.bind (run row27688Orientation.signs 2 0x73417041))).map Grid.toRows)
private def box27688_4_gram1_run0 : Option (Grid 12) := box27688_4_gram1_run0Rows.map Grid.ofRows
private theorem box27688_4_gram1_run0_eq : (box27688_4_gram0_left.bind (run row27688Orientation.signs 2 0x73417041)) = box27688_4_gram1_run0 := by decide +kernel

private theorem box27688_4_gram1_run : box27688_4_gram0_left.bind (run row27688Orientation.signs 2 0x73417041) = box27688_4_gram1_run0 :=
  box27688_4_gram1_run0_eq

private def box27688_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram1_run0 0 0 3 7 (68700865590451) false).map Grid.toRows)
private def box27688_4_gram1_left : Option (Grid 12) := box27688_4_gram1_leftRows.map Grid.ofRows
private theorem box27688_4_gram1_left_eq : splitChild? row27688Orientation.signs box27688_4_gram1_run0 0 0 3 7 (68700865590451) false = box27688_4_gram1_left := by decide +kernel

private def box27688_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram1_run0 0 0 3 7 (68700865590451) true).map Grid.toRows)
private def box27688_4_gram1_right : Option (Grid 12) := box27688_4_gram1_rightRows.map Grid.ofRows
private theorem box27688_4_gram1_right_eq : splitChild? row27688Orientation.signs box27688_4_gram1_run0 0 0 3 7 (68700865590451) true = box27688_4_gram1_right := by decide +kernel

private theorem box27688_4_gram2_run : box27688_4_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_4_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_4_gram1_left

private def box27688_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram1_left 0 0 1 7 (-155514762197621) false).map Grid.toRows)
private def box27688_4_gram2_left : Option (Grid 12) := box27688_4_gram2_leftRows.map Grid.ofRows
private theorem box27688_4_gram2_left_eq : splitChild? row27688Orientation.signs box27688_4_gram1_left 0 0 1 7 (-155514762197621) false = box27688_4_gram2_left := by decide +kernel

private def box27688_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram1_left 0 0 1 7 (-155514762197621) true).map Grid.toRows)
private def box27688_4_gram2_right : Option (Grid 12) := box27688_4_gram2_rightRows.map Grid.ofRows
private theorem box27688_4_gram2_right_eq : splitChild? row27688Orientation.signs box27688_4_gram1_left 0 0 1 7 (-155514762197621) true = box27688_4_gram2_right := by decide +kernel

private def box27688_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271))).map Grid.toRows)
private def box27688_4_gram3_run0 : Option (Grid 12) := box27688_4_gram3_run0Rows.map Grid.ofRows
private theorem box27688_4_gram3_run0_eq : (box27688_4_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271)) = box27688_4_gram3_run0 := by decide +kernel

private theorem box27688_4_gram3_run : box27688_4_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271) = box27688_4_gram3_run0 :=
  box27688_4_gram3_run0_eq

def box27688_4_gram3 : Tree 12 := .close 6 0x321021a7a287a18782713271
private theorem box27688_4_gram3_checked : box27688_4_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram3_run (by decide +kernel)

private theorem box27688_4_gram4_run : box27688_4_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_4_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_4_gram2_right

private def box27688_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram2_right 0 0 3 7 (43302902759180) false).map Grid.toRows)
private def box27688_4_gram4_left : Option (Grid 12) := box27688_4_gram4_leftRows.map Grid.ofRows
private theorem box27688_4_gram4_left_eq : splitChild? row27688Orientation.signs box27688_4_gram2_right 0 0 3 7 (43302902759180) false = box27688_4_gram4_left := by decide +kernel

private def box27688_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram2_right 0 0 3 7 (43302902759180) true).map Grid.toRows)
private def box27688_4_gram4_right : Option (Grid 12) := box27688_4_gram4_rightRows.map Grid.ofRows
private theorem box27688_4_gram4_right_eq : splitChild? row27688Orientation.signs box27688_4_gram2_right 0 0 3 7 (43302902759180) true = box27688_4_gram4_right := by decide +kernel

private def box27688_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram4_left.bind (run row27688Orientation.signs 5 0x2173321021733210a387))).map Grid.toRows)
private def box27688_4_gram5_run0 : Option (Grid 12) := box27688_4_gram5_run0Rows.map Grid.ofRows
private theorem box27688_4_gram5_run0_eq : (box27688_4_gram4_left.bind (run row27688Orientation.signs 5 0x2173321021733210a387)) = box27688_4_gram5_run0 := by decide +kernel

private theorem box27688_4_gram5_run : box27688_4_gram4_left.bind (run row27688Orientation.signs 5 0x2173321021733210a387) = box27688_4_gram5_run0 :=
  box27688_4_gram5_run0_eq

private def box27688_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram5_run0 0 0 1 7 (-133642381749083) false).map Grid.toRows)
private def box27688_4_gram5_left : Option (Grid 12) := box27688_4_gram5_leftRows.map Grid.ofRows
private theorem box27688_4_gram5_left_eq : splitChild? row27688Orientation.signs box27688_4_gram5_run0 0 0 1 7 (-133642381749083) false = box27688_4_gram5_left := by decide +kernel

private def box27688_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram5_run0 0 0 1 7 (-133642381749083) true).map Grid.toRows)
private def box27688_4_gram5_right : Option (Grid 12) := box27688_4_gram5_rightRows.map Grid.ofRows
private theorem box27688_4_gram5_right_eq : splitChild? row27688Orientation.signs box27688_4_gram5_run0 0 0 1 7 (-133642381749083) true = box27688_4_gram5_right := by decide +kernel

private def box27688_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram5_left.bind (run row27688Orientation.signs 32 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152b132602121303210b497b39752b6b193b573b27361739740213063203210b39760979073974021303210a287a187917491732173b072a0728271327170313210))).map Grid.toRows)
private def box27688_4_gram6_run0 : Option (Grid 12) := box27688_4_gram6_run0Rows.map Grid.ofRows
private theorem box27688_4_gram6_run0_eq : (box27688_4_gram5_left.bind (run row27688Orientation.signs 32 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152b132602121303210b497b39752b6b193b573b27361739740213063203210b39760979073974021303210a287a187917491732173b072a0728271327170313210)) = box27688_4_gram6_run0 := by decide +kernel

private def box27688_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram6_run0.bind (run row27688Orientation.signs 32 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152))).map Grid.toRows)
private def box27688_4_gram6_run32 : Option (Grid 12) := box27688_4_gram6_run32Rows.map Grid.ofRows
private theorem box27688_4_gram6_run32_eq : (box27688_4_gram6_run0.bind (run row27688Orientation.signs 32 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152)) = box27688_4_gram6_run32 := by decide +kernel

private def box27688_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram6_run32.bind (run row27688Orientation.signs 16 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940))).map Grid.toRows)
private def box27688_4_gram6_run64 : Option (Grid 12) := box27688_4_gram6_run64Rows.map Grid.ofRows
private theorem box27688_4_gram6_run64_eq : (box27688_4_gram6_run32.bind (run row27688Orientation.signs 16 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940)) = box27688_4_gram6_run64 := by decide +kernel

private theorem box27688_4_gram6_run : box27688_4_gram5_left.bind (run row27688Orientation.signs 80 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152b132602121303210b497b39752b6b193b573b27361739740213063203210b39760979073974021303210a287a187917491732173b072a0728271327170313210) = box27688_4_gram6_run64 :=
  run_from_eq row27688Orientation.signs 32 48 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152b132602121303210b497b39752b6b193b573b27361739740213063203210b39760979073974021303210a287a187917491732173b072a0728271327170313210 box27688_4_gram6_run0_eq (run_from_eq row27688Orientation.signs 32 16 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152 box27688_4_gram6_run32_eq (box27688_4_gram6_run64_eq))

def box27688_4_gram6 : Tree 12 := .close 80 0xb4a0b490a470a0b940b9b073a0739073b062a352605270b1b2a1b4715031a940974053ba21a752b6b276b3a5b1a5b174b573b273b073a073a352a15270b175a1a471a051b321b49052b6b1a552a3b573b273b073907376b2a172b062a352a152b132602121303210b497b39752b6b193b573b27361739740213063203210b39760979073974021303210a287a187917491732173b072a0728271327170313210
private theorem box27688_4_gram6_checked : box27688_4_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram6_run (by decide +kernel)

private def box27688_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437175417031))).map Grid.toRows)
private def box27688_4_gram7_run0 : Option (Grid 12) := box27688_4_gram7_run0Rows.map Grid.ofRows
private theorem box27688_4_gram7_run0_eq : (box27688_4_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437175417031)) = box27688_4_gram7_run0 := by decide +kernel

private theorem box27688_4_gram7_run : box27688_4_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437175417031) = box27688_4_gram7_run0 :=
  box27688_4_gram7_run0_eq

private def box27688_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram7_run0 0 0 3 7 (30603921343545) false).map Grid.toRows)
private def box27688_4_gram7_left : Option (Grid 12) := box27688_4_gram7_leftRows.map Grid.ofRows
private theorem box27688_4_gram7_left_eq : splitChild? row27688Orientation.signs box27688_4_gram7_run0 0 0 3 7 (30603921343545) false = box27688_4_gram7_left := by decide +kernel

private def box27688_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram7_run0 0 0 3 7 (30603921343545) true).map Grid.toRows)
private def box27688_4_gram7_right : Option (Grid 12) := box27688_4_gram7_rightRows.map Grid.ofRows
private theorem box27688_4_gram7_right_eq : splitChild? row27688Orientation.signs box27688_4_gram7_run0 0 0 3 7 (30603921343545) true = box27688_4_gram7_right := by decide +kernel

private def box27688_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram7_left.bind (run row27688Orientation.signs 25 0x52ba52b6b2a5b265b5735273b75353b7b39752b6b37575b3b573b2739740b397b37575a39073403132709740a38743717031))).map Grid.toRows)
private def box27688_4_gram8_run0 : Option (Grid 12) := box27688_4_gram8_run0Rows.map Grid.ofRows
private theorem box27688_4_gram8_run0_eq : (box27688_4_gram7_left.bind (run row27688Orientation.signs 25 0x52ba52b6b2a5b265b5735273b75353b7b39752b6b37575b3b573b2739740b397b37575a39073403132709740a38743717031)) = box27688_4_gram8_run0 := by decide +kernel

private theorem box27688_4_gram8_run : box27688_4_gram7_left.bind (run row27688Orientation.signs 25 0x52ba52b6b2a5b265b5735273b75353b7b39752b6b37575b3b573b2739740b397b37575a39073403132709740a38743717031) = box27688_4_gram8_run0 :=
  box27688_4_gram8_run0_eq

def box27688_4_gram8 : Tree 12 := .close 25 0x52ba52b6b2a5b265b5735273b75353b7b39752b6b37575b3b573b2739740b397b37575a39073403132709740a38743717031
private theorem box27688_4_gram8_checked : box27688_4_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram8_run (by decide +kernel)

private def box27688_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram7_right.bind (run row27688Orientation.signs 15 0xb973b75373a8b39773a5b375a37575a3b573974053a7b397a38775317031))).map Grid.toRows)
private def box27688_4_gram9_run0 : Option (Grid 12) := box27688_4_gram9_run0Rows.map Grid.ofRows
private theorem box27688_4_gram9_run0_eq : (box27688_4_gram7_right.bind (run row27688Orientation.signs 15 0xb973b75373a8b39773a5b375a37575a3b573974053a7b397a38775317031)) = box27688_4_gram9_run0 := by decide +kernel

private theorem box27688_4_gram9_run : box27688_4_gram7_right.bind (run row27688Orientation.signs 15 0xb973b75373a8b39773a5b375a37575a3b573974053a7b397a38775317031) = box27688_4_gram9_run0 :=
  box27688_4_gram9_run0_eq

def box27688_4_gram9 : Tree 12 := .close 15 0xb973b75373a8b39773a5b375a37575a3b573974053a7b397a38775317031
private theorem box27688_4_gram9_checked : box27688_4_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram9_run (by decide +kernel)

def box27688_4_gram7 : Tree 12 := .split 5 0x97404031437175417031 3 7 (30603921343545) box27688_4_gram8 box27688_4_gram9
private theorem box27688_4_gram7_checked : box27688_4_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_4_gram7_run box27688_4_gram7_left_eq box27688_4_gram7_right_eq box27688_4_gram8_checked box27688_4_gram9_checked

def box27688_4_gram5 : Tree 12 := .split 5 0x2173321021733210a387 1 7 (-133642381749083) box27688_4_gram6 box27688_4_gram7
private theorem box27688_4_gram5_checked : box27688_4_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram5_run box27688_4_gram5_left_eq box27688_4_gram5_right_eq box27688_4_gram6_checked box27688_4_gram7_checked

private def box27688_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531))).map Grid.toRows)
private def box27688_4_gram10_run0 : Option (Grid 12) := box27688_4_gram10_run0Rows.map Grid.ofRows
private theorem box27688_4_gram10_run0_eq : (box27688_4_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531)) = box27688_4_gram10_run0 := by decide +kernel

private theorem box27688_4_gram10_run : box27688_4_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531) = box27688_4_gram10_run0 :=
  box27688_4_gram10_run0_eq

def box27688_4_gram10 : Tree 12 := .close 4 0x53a7a38775837531
private theorem box27688_4_gram10_checked : box27688_4_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram10_run (by decide +kernel)

def box27688_4_gram4 : Tree 12 := .split 0 0x0 3 7 (43302902759180) box27688_4_gram5 box27688_4_gram10
private theorem box27688_4_gram4_checked : box27688_4_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_4_gram4_run box27688_4_gram4_left_eq box27688_4_gram4_right_eq box27688_4_gram5_checked box27688_4_gram10_checked

def box27688_4_gram2 : Tree 12 := .split 0 0x0 1 7 (-155514762197621) box27688_4_gram3 box27688_4_gram4
private theorem box27688_4_gram2_checked : box27688_4_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram2_run box27688_4_gram2_left_eq box27688_4_gram2_right_eq box27688_4_gram3_checked box27688_4_gram4_checked

private def box27688_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram1_right.bind (run row27688Orientation.signs 5 0x73107083807370317130))).map Grid.toRows)
private def box27688_4_gram11_run0 : Option (Grid 12) := box27688_4_gram11_run0Rows.map Grid.ofRows
private theorem box27688_4_gram11_run0_eq : (box27688_4_gram1_right.bind (run row27688Orientation.signs 5 0x73107083807370317130)) = box27688_4_gram11_run0 := by decide +kernel

private theorem box27688_4_gram11_run : box27688_4_gram1_right.bind (run row27688Orientation.signs 5 0x73107083807370317130) = box27688_4_gram11_run0 :=
  box27688_4_gram11_run0_eq

def box27688_4_gram11 : Tree 12 := .close 5 0x73107083807370317130
private theorem box27688_4_gram11_checked : box27688_4_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram11_run (by decide +kernel)

def box27688_4_gram1 : Tree 12 := .split 2 0x73417041 3 7 (68700865590451) box27688_4_gram2 box27688_4_gram11
private theorem box27688_4_gram1_checked : box27688_4_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram1_run box27688_4_gram1_left_eq box27688_4_gram1_right_eq box27688_4_gram2_checked box27688_4_gram11_checked

private def box27688_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_4_gram12_run0 : Option (Grid 12) := box27688_4_gram12_run0Rows.map Grid.ofRows
private theorem box27688_4_gram12_run0_eq : (box27688_4_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_4_gram12_run0 := by decide +kernel

private theorem box27688_4_gram12_run : box27688_4_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_4_gram12_run0 :=
  box27688_4_gram12_run0_eq

private def box27688_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram12_run0 0 0 3 7 (95990748326034) false).map Grid.toRows)
private def box27688_4_gram12_left : Option (Grid 12) := box27688_4_gram12_leftRows.map Grid.ofRows
private theorem box27688_4_gram12_left_eq : splitChild? row27688Orientation.signs box27688_4_gram12_run0 0 0 3 7 (95990748326034) false = box27688_4_gram12_left := by decide +kernel

private def box27688_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram12_run0 0 0 3 7 (95990748326034) true).map Grid.toRows)
private def box27688_4_gram12_right : Option (Grid 12) := box27688_4_gram12_rightRows.map Grid.ofRows
private theorem box27688_4_gram12_right_eq : splitChild? row27688Orientation.signs box27688_4_gram12_run0 0 0 3 7 (95990748326034) true = box27688_4_gram12_right := by decide +kernel

private theorem box27688_4_gram13_run : box27688_4_gram12_left.bind (run row27688Orientation.signs 0 0x0) = box27688_4_gram12_left :=
  run_from_zero row27688Orientation.signs 0 box27688_4_gram12_left

private def box27688_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram12_left 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27688_4_gram13_left : Option (Grid 12) := box27688_4_gram13_leftRows.map Grid.ofRows
private theorem box27688_4_gram13_left_eq : splitChild? row27688Orientation.signs box27688_4_gram12_left 0 0 1 7 (-64837470614227) false = box27688_4_gram13_left := by decide +kernel

private def box27688_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram12_left 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27688_4_gram13_right : Option (Grid 12) := box27688_4_gram13_rightRows.map Grid.ofRows
private theorem box27688_4_gram13_right_eq : splitChild? row27688Orientation.signs box27688_4_gram12_left 0 0 1 7 (-64837470614227) true = box27688_4_gram13_right := by decide +kernel

private theorem box27688_4_gram14_run : box27688_4_gram13_left.bind (run row27688Orientation.signs 0 0x0) = box27688_4_gram13_left :=
  run_from_zero row27688Orientation.signs 0 box27688_4_gram13_left

private def box27688_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram13_left 0 0 3 7 (56947844126972) false).map Grid.toRows)
private def box27688_4_gram14_left : Option (Grid 12) := box27688_4_gram14_leftRows.map Grid.ofRows
private theorem box27688_4_gram14_left_eq : splitChild? row27688Orientation.signs box27688_4_gram13_left 0 0 3 7 (56947844126972) false = box27688_4_gram14_left := by decide +kernel

private def box27688_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram13_left 0 0 3 7 (56947844126972) true).map Grid.toRows)
private def box27688_4_gram14_right : Option (Grid 12) := box27688_4_gram14_rightRows.map Grid.ofRows
private theorem box27688_4_gram14_right_eq : splitChild? row27688Orientation.signs box27688_4_gram13_left 0 0 3 7 (56947844126972) true = box27688_4_gram14_right := by decide +kernel

private theorem box27688_4_gram15_run : box27688_4_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_4_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_4_gram14_left

private def box27688_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram14_left 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27688_4_gram15_left : Option (Grid 12) := box27688_4_gram15_leftRows.map Grid.ofRows
private theorem box27688_4_gram15_left_eq : splitChild? row27688Orientation.signs box27688_4_gram14_left 0 0 1 7 (-88303735957386) false = box27688_4_gram15_left := by decide +kernel

private def box27688_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram14_left 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27688_4_gram15_right : Option (Grid 12) := box27688_4_gram15_rightRows.map Grid.ofRows
private theorem box27688_4_gram15_right_eq : splitChild? row27688Orientation.signs box27688_4_gram14_left 0 0 1 7 (-88303735957386) true = box27688_4_gram15_right := by decide +kernel

private theorem box27688_4_gram16_run : box27688_4_gram15_left.bind (run row27688Orientation.signs 0 0x0) = box27688_4_gram15_left :=
  run_from_zero row27688Orientation.signs 0 box27688_4_gram15_left

private def box27688_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram15_left 0 0 3 7 (37426392027441) false).map Grid.toRows)
private def box27688_4_gram16_left : Option (Grid 12) := box27688_4_gram16_leftRows.map Grid.ofRows
private theorem box27688_4_gram16_left_eq : splitChild? row27688Orientation.signs box27688_4_gram15_left 0 0 3 7 (37426392027441) false = box27688_4_gram16_left := by decide +kernel

private def box27688_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram15_left 0 0 3 7 (37426392027441) true).map Grid.toRows)
private def box27688_4_gram16_right : Option (Grid 12) := box27688_4_gram16_rightRows.map Grid.ofRows
private theorem box27688_4_gram16_right_eq : splitChild? row27688Orientation.signs box27688_4_gram15_left 0 0 3 7 (37426392027441) true = box27688_4_gram16_right := by decide +kernel

private def box27688_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram16_left.bind (run row27688Orientation.signs 3 0xb37575a3a387))).map Grid.toRows)
private def box27688_4_gram17_run0 : Option (Grid 12) := box27688_4_gram17_run0Rows.map Grid.ofRows
private theorem box27688_4_gram17_run0_eq : (box27688_4_gram16_left.bind (run row27688Orientation.signs 3 0xb37575a3a387)) = box27688_4_gram17_run0 := by decide +kernel

private theorem box27688_4_gram17_run : box27688_4_gram16_left.bind (run row27688Orientation.signs 3 0xb37575a3a387) = box27688_4_gram17_run0 :=
  box27688_4_gram17_run0_eq

private def box27688_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram17_run0 0 0 1 7 (-100036868628965) false).map Grid.toRows)
private def box27688_4_gram17_left : Option (Grid 12) := box27688_4_gram17_leftRows.map Grid.ofRows
private theorem box27688_4_gram17_left_eq : splitChild? row27688Orientation.signs box27688_4_gram17_run0 0 0 1 7 (-100036868628965) false = box27688_4_gram17_left := by decide +kernel

private def box27688_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram17_run0 0 0 1 7 (-100036868628965) true).map Grid.toRows)
private def box27688_4_gram17_right : Option (Grid 12) := box27688_4_gram17_rightRows.map Grid.ofRows
private theorem box27688_4_gram17_right_eq : splitChild? row27688Orientation.signs box27688_4_gram17_run0 0 0 1 7 (-100036868628965) true = box27688_4_gram17_right := by decide +kernel

private def box27688_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram17_left.bind (run row27688Orientation.signs 12 0xa15252b6b573b273b3979740217340313270a18743717031))).map Grid.toRows)
private def box27688_4_gram18_run0 : Option (Grid 12) := box27688_4_gram18_run0Rows.map Grid.ofRows
private theorem box27688_4_gram18_run0_eq : (box27688_4_gram17_left.bind (run row27688Orientation.signs 12 0xa15252b6b573b273b3979740217340313270a18743717031)) = box27688_4_gram18_run0 := by decide +kernel

private theorem box27688_4_gram18_run : box27688_4_gram17_left.bind (run row27688Orientation.signs 12 0xa15252b6b573b273b3979740217340313270a18743717031) = box27688_4_gram18_run0 :=
  box27688_4_gram18_run0_eq

def box27688_4_gram18 : Tree 12 := .close 12 0xa15252b6b573b273b3979740217340313270a18743717031
private theorem box27688_4_gram18_checked : box27688_4_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram18_run (by decide +kernel)

private def box27688_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram17_right.bind (run row27688Orientation.signs 5 0x91404031b19391434371))).map Grid.toRows)
private def box27688_4_gram19_run0 : Option (Grid 12) := box27688_4_gram19_run0Rows.map Grid.ofRows
private theorem box27688_4_gram19_run0_eq : (box27688_4_gram17_right.bind (run row27688Orientation.signs 5 0x91404031b19391434371)) = box27688_4_gram19_run0 := by decide +kernel

private theorem box27688_4_gram19_run : box27688_4_gram17_right.bind (run row27688Orientation.signs 5 0x91404031b19391434371) = box27688_4_gram19_run0 :=
  box27688_4_gram19_run0_eq

private def box27688_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram19_run0 0 0 3 7 (27665665977675) false).map Grid.toRows)
private def box27688_4_gram19_left : Option (Grid 12) := box27688_4_gram19_leftRows.map Grid.ofRows
private theorem box27688_4_gram19_left_eq : splitChild? row27688Orientation.signs box27688_4_gram19_run0 0 0 3 7 (27665665977675) false = box27688_4_gram19_left := by decide +kernel

private def box27688_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram19_run0 0 0 3 7 (27665665977675) true).map Grid.toRows)
private def box27688_4_gram19_right : Option (Grid 12) := box27688_4_gram19_rightRows.map Grid.ofRows
private theorem box27688_4_gram19_right_eq : splitChild? row27688Orientation.signs box27688_4_gram19_run0 0 0 3 7 (27665665977675) true = box27688_4_gram19_right := by decide +kernel

private def box27688_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram19_left.bind (run row27688Orientation.signs 14 0x43b9b394b471b371b197b1a59740a187b573b1738173914343717031))).map Grid.toRows)
private def box27688_4_gram20_run0 : Option (Grid 12) := box27688_4_gram20_run0Rows.map Grid.ofRows
private theorem box27688_4_gram20_run0_eq : (box27688_4_gram19_left.bind (run row27688Orientation.signs 14 0x43b9b394b471b371b197b1a59740a187b573b1738173914343717031)) = box27688_4_gram20_run0 := by decide +kernel

private theorem box27688_4_gram20_run : box27688_4_gram19_left.bind (run row27688Orientation.signs 14 0x43b9b394b471b371b197b1a59740a187b573b1738173914343717031) = box27688_4_gram20_run0 :=
  box27688_4_gram20_run0_eq

def box27688_4_gram20 : Tree 12 := .close 14 0x43b9b394b471b371b197b1a59740a187b573b1738173914343717031
private theorem box27688_4_gram20_checked : box27688_4_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram20_run (by decide +kernel)

private def box27688_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram19_right.bind (run row27688Orientation.signs 16 0x52b6b2735273b571b3a9b197b375b17575a3a973b57332709740a387b1737031))).map Grid.toRows)
private def box27688_4_gram21_run0 : Option (Grid 12) := box27688_4_gram21_run0Rows.map Grid.ofRows
private theorem box27688_4_gram21_run0_eq : (box27688_4_gram19_right.bind (run row27688Orientation.signs 16 0x52b6b2735273b571b3a9b197b375b17575a3a973b57332709740a387b1737031)) = box27688_4_gram21_run0 := by decide +kernel

private theorem box27688_4_gram21_run : box27688_4_gram19_right.bind (run row27688Orientation.signs 16 0x52b6b2735273b571b3a9b197b375b17575a3a973b57332709740a387b1737031) = box27688_4_gram21_run0 :=
  box27688_4_gram21_run0_eq

def box27688_4_gram21 : Tree 12 := .close 16 0x52b6b2735273b571b3a9b197b375b17575a3a973b57332709740a387b1737031
private theorem box27688_4_gram21_checked : box27688_4_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram21_run (by decide +kernel)

def box27688_4_gram19 : Tree 12 := .split 5 0x91404031b19391434371 3 7 (27665665977675) box27688_4_gram20 box27688_4_gram21
private theorem box27688_4_gram19_checked : box27688_4_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_4_gram19_run box27688_4_gram19_left_eq box27688_4_gram19_right_eq box27688_4_gram20_checked box27688_4_gram21_checked

def box27688_4_gram17 : Tree 12 := .split 3 0xb37575a3a387 1 7 (-100036868628965) box27688_4_gram18 box27688_4_gram19
private theorem box27688_4_gram17_checked : box27688_4_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram17_run box27688_4_gram17_left_eq box27688_4_gram17_right_eq box27688_4_gram18_checked box27688_4_gram19_checked

private def box27688_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram16_right.bind (run row27688Orientation.signs 32 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b5739740b3974031974043b9b475b375437575a3b5735471537170515031403143b9b475b375437575a3b57354715371b37575a35371b3a9b5a775a3a973a3877031))).map Grid.toRows)
private def box27688_4_gram22_run0 : Option (Grid 12) := box27688_4_gram22_run0Rows.map Grid.ofRows
private theorem box27688_4_gram22_run0_eq : (box27688_4_gram16_right.bind (run row27688Orientation.signs 32 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b5739740b3974031974043b9b475b375437575a3b5735471537170515031403143b9b475b375437575a3b57354715371b37575a35371b3a9b5a775a3a973a3877031)) = box27688_4_gram22_run0 := by decide +kernel

private def box27688_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram22_run0.bind (run row27688Orientation.signs 32 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b573))).map Grid.toRows)
private def box27688_4_gram22_run32 : Option (Grid 12) := box27688_4_gram22_run32Rows.map Grid.ofRows
private theorem box27688_4_gram22_run32_eq : (box27688_4_gram22_run0.bind (run row27688Orientation.signs 32 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b573)) = box27688_4_gram22_run32 := by decide +kernel

private def box27688_4_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram22_run32.bind (run row27688Orientation.signs 24 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6))).map Grid.toRows)
private def box27688_4_gram22_run64 : Option (Grid 12) := box27688_4_gram22_run64Rows.map Grid.ofRows
private theorem box27688_4_gram22_run64_eq : (box27688_4_gram22_run32.bind (run row27688Orientation.signs 24 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6)) = box27688_4_gram22_run64 := by decide +kernel

private theorem box27688_4_gram22_run : box27688_4_gram16_right.bind (run row27688Orientation.signs 88 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b5739740b3974031974043b9b475b375437575a3b5735471537170515031403143b9b475b375437575a3b57354715371b37575a35371b3a9b5a775a3a973a3877031) = box27688_4_gram22_run64 :=
  run_from_eq row27688Orientation.signs 32 56 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b5739740b3974031974043b9b475b375437575a3b5735471537170515031403143b9b475b375437575a3b57354715371b37575a35371b3a9b5a775a3a973a3877031 box27688_4_gram22_run0_eq (run_from_eq row27688Orientation.signs 32 24 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b573 box27688_4_gram22_run32_eq (box27688_4_gram22_run64_eq))

private def box27688_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram22_run64 0 0 1 7 (-100036868628965) false).map Grid.toRows)
private def box27688_4_gram22_left : Option (Grid 12) := box27688_4_gram22_leftRows.map Grid.ofRows
private theorem box27688_4_gram22_left_eq : splitChild? row27688Orientation.signs box27688_4_gram22_run64 0 0 1 7 (-100036868628965) false = box27688_4_gram22_left := by decide +kernel

private def box27688_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram22_run64 0 0 1 7 (-100036868628965) true).map Grid.toRows)
private def box27688_4_gram22_right : Option (Grid 12) := box27688_4_gram22_rightRows.map Grid.ofRows
private theorem box27688_4_gram22_right_eq : splitChild? row27688Orientation.signs box27688_4_gram22_run64 0 0 1 7 (-100036868628965) true = box27688_4_gram22_right := by decide +kernel

private def box27688_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram22_left.bind (run row27688Orientation.signs 7 0x43b9b475b37575a3547153714371))).map Grid.toRows)
private def box27688_4_gram23_run0 : Option (Grid 12) := box27688_4_gram23_run0Rows.map Grid.ofRows
private theorem box27688_4_gram23_run0_eq : (box27688_4_gram22_left.bind (run row27688Orientation.signs 7 0x43b9b475b37575a3547153714371)) = box27688_4_gram23_run0 := by decide +kernel

private theorem box27688_4_gram23_run : box27688_4_gram22_left.bind (run row27688Orientation.signs 7 0x43b9b475b37575a3547153714371) = box27688_4_gram23_run0 :=
  box27688_4_gram23_run0_eq

def box27688_4_gram23 : Tree 12 := .close 7 0x43b9b475b37575a3547153714371
private theorem box27688_4_gram23_checked : box27688_4_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram23_run (by decide +kernel)

private def box27688_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram22_right.bind (run row27688Orientation.signs 31 0xb1626152b271b261b741b4902130321032b721b752b6b1756175b265b394b17475a35273b07376b2b0726152b571b47153714371705170314031b4902150))).map Grid.toRows)
private def box27688_4_gram24_run0 : Option (Grid 12) := box27688_4_gram24_run0Rows.map Grid.ofRows
private theorem box27688_4_gram24_run0_eq : (box27688_4_gram22_right.bind (run row27688Orientation.signs 31 0xb1626152b271b261b741b4902130321032b721b752b6b1756175b265b394b17475a35273b07376b2b0726152b571b47153714371705170314031b4902150)) = box27688_4_gram24_run0 := by decide +kernel

private theorem box27688_4_gram24_run : box27688_4_gram22_right.bind (run row27688Orientation.signs 31 0xb1626152b271b261b741b4902130321032b721b752b6b1756175b265b394b17475a35273b07376b2b0726152b571b47153714371705170314031b4902150) = box27688_4_gram24_run0 :=
  box27688_4_gram24_run0_eq

def box27688_4_gram24 : Tree 12 := .close 31 0xb1626152b271b261b741b4902130321032b721b752b6b1756175b265b394b17475a35273b07376b2b0726152b571b47153714371705170314031b4902150
private theorem box27688_4_gram24_checked : box27688_4_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram24_run (by decide +kernel)

def box27688_4_gram22 : Tree 12 := .split 88 0x43b932b7b39752b6b475b175b265b174b573b073b072b4909740b39752b6b265b573b073b0724031974043b9b39752b6b475b265b57354314031974043b9b39752b6b4754375b57352735431503140313270974043b9b475b37575a3b5735471537170515031403143b9b397b475b5739740b3974031974043b9b475b375437575a3b5735471537170515031403143b9b475b375437575a3b57354715371b37575a35371b3a9b5a775a3a973a3877031 1 7 (-100036868628965) box27688_4_gram23 box27688_4_gram24
private theorem box27688_4_gram22_checked : box27688_4_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box27688_4_gram22_run box27688_4_gram22_left_eq box27688_4_gram22_right_eq box27688_4_gram23_checked box27688_4_gram24_checked

def box27688_4_gram16 : Tree 12 := .split 0 0x0 3 7 (37426392027441) box27688_4_gram17 box27688_4_gram22
private theorem box27688_4_gram16_checked : box27688_4_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram16_run box27688_4_gram16_left_eq box27688_4_gram16_right_eq box27688_4_gram17_checked box27688_4_gram22_checked

private theorem box27688_4_gram25_run : box27688_4_gram15_right.bind (run row27688Orientation.signs 0 0x0) = box27688_4_gram15_right :=
  run_from_zero row27688Orientation.signs 0 box27688_4_gram15_right

private def box27688_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram15_right 0 0 3 7 (37426392027441) false).map Grid.toRows)
private def box27688_4_gram25_left : Option (Grid 12) := box27688_4_gram25_leftRows.map Grid.ofRows
private theorem box27688_4_gram25_left_eq : splitChild? row27688Orientation.signs box27688_4_gram15_right 0 0 3 7 (37426392027441) false = box27688_4_gram25_left := by decide +kernel

private def box27688_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram15_right 0 0 3 7 (37426392027441) true).map Grid.toRows)
private def box27688_4_gram25_right : Option (Grid 12) := box27688_4_gram25_rightRows.map Grid.ofRows
private theorem box27688_4_gram25_right_eq : splitChild? row27688Orientation.signs box27688_4_gram15_right 0 0 3 7 (37426392027441) true = box27688_4_gram25_right := by decide +kernel

private def box27688_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram25_left.bind (run row27688Orientation.signs 3 0x758175a3a387))).map Grid.toRows)
private def box27688_4_gram26_run0 : Option (Grid 12) := box27688_4_gram26_run0Rows.map Grid.ofRows
private theorem box27688_4_gram26_run0_eq : (box27688_4_gram25_left.bind (run row27688Orientation.signs 3 0x758175a3a387)) = box27688_4_gram26_run0 := by decide +kernel

private theorem box27688_4_gram26_run : box27688_4_gram25_left.bind (run row27688Orientation.signs 3 0x758175a3a387) = box27688_4_gram26_run0 :=
  box27688_4_gram26_run0_eq

private def box27688_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram26_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27688_4_gram26_left : Option (Grid 12) := box27688_4_gram26_leftRows.map Grid.ofRows
private theorem box27688_4_gram26_left_eq : splitChild? row27688Orientation.signs box27688_4_gram26_run0 0 0 1 7 (-76570603285807) false = box27688_4_gram26_left := by decide +kernel

private def box27688_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram26_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27688_4_gram26_right : Option (Grid 12) := box27688_4_gram26_rightRows.map Grid.ofRows
private theorem box27688_4_gram26_right_eq : splitChild? row27688Orientation.signs box27688_4_gram26_run0 0 0 1 7 (-76570603285807) true = box27688_4_gram26_right := by decide +kernel

private def box27688_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram26_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031a187a087537143717031))).map Grid.toRows)
private def box27688_4_gram27_run0 : Option (Grid 12) := box27688_4_gram27_run0Rows.map Grid.ofRows
private theorem box27688_4_gram27_run0_eq : (box27688_4_gram26_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031a187a087537143717031)) = box27688_4_gram27_run0 := by decide +kernel

private theorem box27688_4_gram27_run : box27688_4_gram26_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031a187a087537143717031) = box27688_4_gram27_run0 :=
  box27688_4_gram27_run0_eq

private def box27688_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram27_run0 0 0 3 7 (27665665977675) false).map Grid.toRows)
private def box27688_4_gram27_left : Option (Grid 12) := box27688_4_gram27_leftRows.map Grid.ofRows
private theorem box27688_4_gram27_left_eq : splitChild? row27688Orientation.signs box27688_4_gram27_run0 0 0 3 7 (27665665977675) false = box27688_4_gram27_left := by decide +kernel

private def box27688_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram27_run0 0 0 3 7 (27665665977675) true).map Grid.toRows)
private def box27688_4_gram27_right : Option (Grid 12) := box27688_4_gram27_rightRows.map Grid.ofRows
private theorem box27688_4_gram27_right_eq : splitChild? row27688Orientation.signs box27688_4_gram27_run0 0 0 3 7 (27665665977675) true = box27688_4_gram27_right := by decide +kernel

private def box27688_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram27_left.bind (run row27688Orientation.signs 14 0xa152a28752b6b573b27382735273217382703270b375807353717031))).map Grid.toRows)
private def box27688_4_gram28_run0 : Option (Grid 12) := box27688_4_gram28_run0Rows.map Grid.ofRows
private theorem box27688_4_gram28_run0_eq : (box27688_4_gram27_left.bind (run row27688Orientation.signs 14 0xa152a28752b6b573b27382735273217382703270b375807353717031)) = box27688_4_gram28_run0 := by decide +kernel

private theorem box27688_4_gram28_run : box27688_4_gram27_left.bind (run row27688Orientation.signs 14 0xa152a28752b6b573b27382735273217382703270b375807353717031) = box27688_4_gram28_run0 :=
  box27688_4_gram28_run0_eq

def box27688_4_gram28 : Tree 12 := .close 14 0xa152a28752b6b573b27382735273217382703270b375807353717031
private theorem box27688_4_gram28_checked : box27688_4_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram28_run (by decide +kernel)

private def box27688_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram27_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a9a387b3757031))).map Grid.toRows)
private def box27688_4_gram29_run0 : Option (Grid 12) := box27688_4_gram29_run0Rows.map Grid.ofRows
private theorem box27688_4_gram29_run0_eq : (box27688_4_gram27_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a9a387b3757031)) = box27688_4_gram29_run0 := by decide +kernel

private theorem box27688_4_gram29_run : box27688_4_gram27_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a9a387b3757031) = box27688_4_gram29_run0 :=
  box27688_4_gram29_run0_eq

def box27688_4_gram29 : Tree 12 := .close 10 0x52b652a3b573b273a2733270b3a9a387b3757031
private theorem box27688_4_gram29_checked : box27688_4_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram29_run (by decide +kernel)

def box27688_4_gram27 : Tree 12 := .split 9 0xa940a073a4714031a187a087537143717031 3 7 (27665665977675) box27688_4_gram28 box27688_4_gram29
private theorem box27688_4_gram27_checked : box27688_4_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram27_run box27688_4_gram27_left_eq box27688_4_gram27_right_eq box27688_4_gram28_checked box27688_4_gram29_checked

private def box27688_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram26_right.bind (run row27688Orientation.signs 32 0x52b6b573b2735273b5625371327052b6b375b265b394b273753270515031b490327043b952b6b375b493b573b2735273b0735371705150314031327043b9b0a7a087b37550837581537143717031))).map Grid.toRows)
private def box27688_4_gram30_run0 : Option (Grid 12) := box27688_4_gram30_run0Rows.map Grid.ofRows
private theorem box27688_4_gram30_run0_eq : (box27688_4_gram26_right.bind (run row27688Orientation.signs 32 0x52b6b573b2735273b5625371327052b6b375b265b394b273753270515031b490327043b952b6b375b493b573b2735273b0735371705150314031327043b9b0a7a087b37550837581537143717031)) = box27688_4_gram30_run0 := by decide +kernel

private def box27688_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram30_run0.bind (run row27688Orientation.signs 7 0x52b6b573b2735273b56253713270))).map Grid.toRows)
private def box27688_4_gram30_run32 : Option (Grid 12) := box27688_4_gram30_run32Rows.map Grid.ofRows
private theorem box27688_4_gram30_run32_eq : (box27688_4_gram30_run0.bind (run row27688Orientation.signs 7 0x52b6b573b2735273b56253713270)) = box27688_4_gram30_run32 := by decide +kernel

private theorem box27688_4_gram30_run : box27688_4_gram26_right.bind (run row27688Orientation.signs 39 0x52b6b573b2735273b5625371327052b6b375b265b394b273753270515031b490327043b952b6b375b493b573b2735273b0735371705150314031327043b9b0a7a087b37550837581537143717031) = box27688_4_gram30_run32 :=
  run_from_eq row27688Orientation.signs 32 7 0x52b6b573b2735273b5625371327052b6b375b265b394b273753270515031b490327043b952b6b375b493b573b2735273b0735371705150314031327043b9b0a7a087b37550837581537143717031 box27688_4_gram30_run0_eq (box27688_4_gram30_run32_eq)

def box27688_4_gram30 : Tree 12 := .close 39 0x52b6b573b2735273b5625371327052b6b375b265b394b273753270515031b490327043b952b6b375b493b573b2735273b0735371705150314031327043b9b0a7a087b37550837581537143717031
private theorem box27688_4_gram30_checked : box27688_4_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram30_run (by decide +kernel)

def box27688_4_gram26 : Tree 12 := .split 3 0x758175a3a387 1 7 (-76570603285807) box27688_4_gram27 box27688_4_gram30
private theorem box27688_4_gram26_checked : box27688_4_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram26_run box27688_4_gram26_left_eq box27688_4_gram26_right_eq box27688_4_gram27_checked box27688_4_gram30_checked

private def box27688_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram25_right.bind (run row27688Orientation.signs 32 0x32a73275a253537252b6b273b571b3a9b174a9b0b490b375b073b072b175b2655273b173403143a752b675a3b573a4715371b3a9b0a7b37575a3a973b573a173a0733270a387a08743717031))).map Grid.toRows)
private def box27688_4_gram31_run0 : Option (Grid 12) := box27688_4_gram31_run0Rows.map Grid.ofRows
private theorem box27688_4_gram31_run0_eq : (box27688_4_gram25_right.bind (run row27688Orientation.signs 32 0x32a73275a253537252b6b273b571b3a9b174a9b0b490b375b073b072b175b2655273b173403143a752b675a3b573a4715371b3a9b0a7b37575a3a973b573a173a0733270a387a08743717031)) = box27688_4_gram31_run0 := by decide +kernel

private def box27688_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram31_run0.bind (run row27688Orientation.signs 6 0x32a73275a253537252b6b273))).map Grid.toRows)
private def box27688_4_gram31_run32 : Option (Grid 12) := box27688_4_gram31_run32Rows.map Grid.ofRows
private theorem box27688_4_gram31_run32_eq : (box27688_4_gram31_run0.bind (run row27688Orientation.signs 6 0x32a73275a253537252b6b273)) = box27688_4_gram31_run32 := by decide +kernel

private theorem box27688_4_gram31_run : box27688_4_gram25_right.bind (run row27688Orientation.signs 38 0x32a73275a253537252b6b273b571b3a9b174a9b0b490b375b073b072b175b2655273b173403143a752b675a3b573a4715371b3a9b0a7b37575a3a973b573a173a0733270a387a08743717031) = box27688_4_gram31_run32 :=
  run_from_eq row27688Orientation.signs 32 6 0x32a73275a253537252b6b273b571b3a9b174a9b0b490b375b073b072b175b2655273b173403143a752b675a3b573a4715371b3a9b0a7b37575a3a973b573a173a0733270a387a08743717031 box27688_4_gram31_run0_eq (box27688_4_gram31_run32_eq)

def box27688_4_gram31 : Tree 12 := .close 38 0x32a73275a253537252b6b273b571b3a9b174a9b0b490b375b073b072b175b2655273b173403143a752b675a3b573a4715371b3a9b0a7b37575a3a973b573a173a0733270a387a08743717031
private theorem box27688_4_gram31_checked : box27688_4_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram31_run (by decide +kernel)

def box27688_4_gram25 : Tree 12 := .split 0 0x0 3 7 (37426392027441) box27688_4_gram26 box27688_4_gram31
private theorem box27688_4_gram25_checked : box27688_4_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box27688_4_gram25_run box27688_4_gram25_left_eq box27688_4_gram25_right_eq box27688_4_gram26_checked box27688_4_gram31_checked

def box27688_4_gram15 : Tree 12 := .split 0 0x0 1 7 (-88303735957386) box27688_4_gram16 box27688_4_gram25
private theorem box27688_4_gram15_checked : box27688_4_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram15_run box27688_4_gram15_left_eq box27688_4_gram15_right_eq box27688_4_gram16_checked box27688_4_gram25_checked

private def box27688_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram14_right.bind (run row27688Orientation.signs 25 0x7532327032b7b3a7a38752b6b27676b5b7a57385b5a352a375837083b5738573807380537031b3a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_4_gram32_run0 : Option (Grid 12) := box27688_4_gram32_run0Rows.map Grid.ofRows
private theorem box27688_4_gram32_run0_eq : (box27688_4_gram14_right.bind (run row27688Orientation.signs 25 0x7532327032b7b3a7a38752b6b27676b5b7a57385b5a352a375837083b5738573807380537031b3a7a3875387738575a3a387)) = box27688_4_gram32_run0 := by decide +kernel

private theorem box27688_4_gram32_run : box27688_4_gram14_right.bind (run row27688Orientation.signs 25 0x7532327032b7b3a7a38752b6b27676b5b7a57385b5a352a375837083b5738573807380537031b3a7a3875387738575a3a387) = box27688_4_gram32_run0 :=
  box27688_4_gram32_run0_eq

def box27688_4_gram32 : Tree 12 := .close 25 0x7532327032b7b3a7a38752b6b27676b5b7a57385b5a352a375837083b5738573807380537031b3a7a3875387738575a3a387
private theorem box27688_4_gram32_checked : box27688_4_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram32_run (by decide +kernel)

def box27688_4_gram14 : Tree 12 := .split 0 0x0 3 7 (56947844126972) box27688_4_gram15 box27688_4_gram32
private theorem box27688_4_gram14_checked : box27688_4_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram14_run box27688_4_gram14_left_eq box27688_4_gram14_right_eq box27688_4_gram15_checked box27688_4_gram32_checked

private def box27688_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram13_right.bind (run row27688Orientation.signs 29 0x73855371705150313270a0877385508353717051503173855083537173855371738571858571a47153718031a187738571858175857175817541))).map Grid.toRows)
private def box27688_4_gram33_run0 : Option (Grid 12) := box27688_4_gram33_run0Rows.map Grid.ofRows
private theorem box27688_4_gram33_run0_eq : (box27688_4_gram13_right.bind (run row27688Orientation.signs 29 0x73855371705150313270a0877385508353717051503173855083537173855371738571858571a47153718031a187738571858175857175817541)) = box27688_4_gram33_run0 := by decide +kernel

private theorem box27688_4_gram33_run : box27688_4_gram13_right.bind (run row27688Orientation.signs 29 0x73855371705150313270a0877385508353717051503173855083537173855371738571858571a47153718031a187738571858175857175817541) = box27688_4_gram33_run0 :=
  box27688_4_gram33_run0_eq

private def box27688_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram33_run0 0 0 3 7 (39320845289908) false).map Grid.toRows)
private def box27688_4_gram33_left : Option (Grid 12) := box27688_4_gram33_leftRows.map Grid.ofRows
private theorem box27688_4_gram33_left_eq : splitChild? row27688Orientation.signs box27688_4_gram33_run0 0 0 3 7 (39320845289908) false = box27688_4_gram33_left := by decide +kernel

private def box27688_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_4_gram33_run0 0 0 3 7 (39320845289908) true).map Grid.toRows)
private def box27688_4_gram33_right : Option (Grid 12) := box27688_4_gram33_rightRows.map Grid.ofRows
private theorem box27688_4_gram33_right_eq : splitChild? row27688Orientation.signs box27688_4_gram33_run0 0 0 3 7 (39320845289908) true = box27688_4_gram33_right := by decide +kernel

private def box27688_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram33_left.bind (run row27688Orientation.signs 12 0x52b6b573b27352733210b375b57321732130321021732130))).map Grid.toRows)
private def box27688_4_gram34_run0 : Option (Grid 12) := box27688_4_gram34_run0Rows.map Grid.ofRows
private theorem box27688_4_gram34_run0_eq : (box27688_4_gram33_left.bind (run row27688Orientation.signs 12 0x52b6b573b27352733210b375b57321732130321021732130)) = box27688_4_gram34_run0 := by decide +kernel

private theorem box27688_4_gram34_run : box27688_4_gram33_left.bind (run row27688Orientation.signs 12 0x52b6b573b27352733210b375b57321732130321021732130) = box27688_4_gram34_run0 :=
  box27688_4_gram34_run0_eq

def box27688_4_gram34 : Tree 12 := .close 12 0x52b6b573b27352733210b375b57321732130321021732130
private theorem box27688_4_gram34_checked : box27688_4_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27688_4_gram34_run (by decide +kernel)

private def box27688_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram33_right.bind (run row27688Orientation.signs 32 0x71535372735275325371321021b752b67385b26575a3b5738573b2735273b173537121303210b3a9a387538752b673857185b375b17575a3a973b57321735371327021303210b3a9a38753877385b3752173537170313270a9402130))).map Grid.toRows)
private def box27688_4_gram35_run0 : Option (Grid 12) := box27688_4_gram35_run0Rows.map Grid.ofRows
private theorem box27688_4_gram35_run0_eq : (box27688_4_gram33_right.bind (run row27688Orientation.signs 32 0x71535372735275325371321021b752b67385b26575a3b5738573b2735273b173537121303210b3a9a387538752b673857185b375b17575a3a973b57321735371327021303210b3a9a38753877385b3752173537170313270a9402130)) = box27688_4_gram35_run0 := by decide +kernel

private def box27688_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram35_run0.bind (run row27688Orientation.signs 14 0x71535372735275325371321021b752b67385b26575a3b5738573b273))).map Grid.toRows)
private def box27688_4_gram35_run32 : Option (Grid 12) := box27688_4_gram35_run32Rows.map Grid.ofRows
private theorem box27688_4_gram35_run32_eq : (box27688_4_gram35_run0.bind (run row27688Orientation.signs 14 0x71535372735275325371321021b752b67385b26575a3b5738573b273)) = box27688_4_gram35_run32 := by decide +kernel

private theorem box27688_4_gram35_run : box27688_4_gram33_right.bind (run row27688Orientation.signs 46 0x71535372735275325371321021b752b67385b26575a3b5738573b2735273b173537121303210b3a9a387538752b673857185b375b17575a3a973b57321735371327021303210b3a9a38753877385b3752173537170313270a9402130) = box27688_4_gram35_run32 :=
  run_from_eq row27688Orientation.signs 32 14 0x71535372735275325371321021b752b67385b26575a3b5738573b2735273b173537121303210b3a9a387538752b673857185b375b17575a3a973b57321735371327021303210b3a9a38753877385b3752173537170313270a9402130 box27688_4_gram35_run0_eq (box27688_4_gram35_run32_eq)

def box27688_4_gram35 : Tree 12 := .close 46 0x71535372735275325371321021b752b67385b26575a3b5738573b2735273b173537121303210b3a9a387538752b673857185b375b17575a3a973b57321735371327021303210b3a9a38753877385b3752173537170313270a9402130
private theorem box27688_4_gram35_checked : box27688_4_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram35_run (by decide +kernel)

def box27688_4_gram33 : Tree 12 := .split 29 0x73855371705150313270a0877385508353717051503173855083537173855371738571858571a47153718031a187738571858175857175817541 3 7 (39320845289908) box27688_4_gram34 box27688_4_gram35
private theorem box27688_4_gram33_checked : box27688_4_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box27688_4_gram33_run box27688_4_gram33_left_eq box27688_4_gram33_right_eq box27688_4_gram34_checked box27688_4_gram35_checked

def box27688_4_gram13 : Tree 12 := .split 0 0x0 1 7 (-64837470614227) box27688_4_gram14 box27688_4_gram33
private theorem box27688_4_gram13_checked : box27688_4_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27688_4_gram13_run box27688_4_gram13_left_eq box27688_4_gram13_right_eq box27688_4_gram14_checked box27688_4_gram33_checked

private def box27688_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_4_gram12_right.bind (run row27688Orientation.signs 8 0x75818571754171307154705475837083))).map Grid.toRows)
private def box27688_4_gram36_run0 : Option (Grid 12) := box27688_4_gram36_run0Rows.map Grid.ofRows
private theorem box27688_4_gram36_run0_eq : (box27688_4_gram12_right.bind (run row27688Orientation.signs 8 0x75818571754171307154705475837083)) = box27688_4_gram36_run0 := by decide +kernel

private theorem box27688_4_gram36_run : box27688_4_gram12_right.bind (run row27688Orientation.signs 8 0x75818571754171307154705475837083) = box27688_4_gram36_run0 :=
  box27688_4_gram36_run0_eq

def box27688_4_gram36 : Tree 12 := .close 8 0x75818571754171307154705475837083
private theorem box27688_4_gram36_checked : box27688_4_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27688_4_gram36_run (by decide +kernel)

def box27688_4_gram12 : Tree 12 := .split 1 0x7541 3 7 (95990748326034) box27688_4_gram13 box27688_4_gram36
private theorem box27688_4_gram12_checked : box27688_4_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_4_gram12_run box27688_4_gram12_left_eq box27688_4_gram12_right_eq box27688_4_gram13_checked box27688_4_gram36_checked

def box27688_4_gram0 : Tree 12 := .split 10 0x8051b276508376b2805173a8438597b450845481 1 7 (-111770001300544) box27688_4_gram1 box27688_4_gram12
private theorem box27688_4_gram0_checked : box27688_4_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_4_start = true :=
  Tree.checkToFrom_split_eq box27688_4_gram0_run box27688_4_gram0_left_eq box27688_4_gram0_right_eq box27688_4_gram1_checked box27688_4_gram12_checked

def box27688_4 : CoherenceTree 12 := .box box27688_4_gram0

theorem box27688_4_checked : box27688_4.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27688_4_gram0)
    box27688_4_start_eq box27688_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
