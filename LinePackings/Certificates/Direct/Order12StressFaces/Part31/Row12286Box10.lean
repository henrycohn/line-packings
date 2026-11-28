module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12286_10_start : Option (Grid 12) := box12286_10_startRows.map Grid.ofRows
private theorem box12286_10_start_eq : (some (angleStart row12286Pattern row12286Cuts (207482242207841, 207851678114774))) = box12286_10_start := by decide +kernel

private def box12286_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_start.bind (run row12286Orientation.signs 7 0x213032103260213074b960824031))).map Grid.toRows)
private def box12286_10_gram0_run0 : Option (Grid 12) := box12286_10_gram0_run0Rows.map Grid.ofRows
private theorem box12286_10_gram0_run0_eq : (box12286_10_start.bind (run row12286Orientation.signs 7 0x213032103260213074b960824031)) = box12286_10_gram0_run0 := by decide +kernel

private theorem box12286_10_gram0_run : box12286_10_start.bind (run row12286Orientation.signs 7 0x213032103260213074b960824031) = box12286_10_gram0_run0 :=
  box12286_10_gram0_run0_eq

private def box12286_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram0_run0 0 0 6 11 (-113204660136294) false).map Grid.toRows)
private def box12286_10_gram0_left : Option (Grid 12) := box12286_10_gram0_leftRows.map Grid.ofRows
private theorem box12286_10_gram0_left_eq : splitChild? row12286Orientation.signs box12286_10_gram0_run0 0 0 6 11 (-113204660136294) false = box12286_10_gram0_left := by decide +kernel

private def box12286_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram0_run0 0 0 6 11 (-113204660136294) true).map Grid.toRows)
private def box12286_10_gram0_right : Option (Grid 12) := box12286_10_gram0_rightRows.map Grid.ofRows
private theorem box12286_10_gram0_right_eq : splitChild? row12286Orientation.signs box12286_10_gram0_run0 0 0 6 11 (-113204660136294) true = box12286_10_gram0_right := by decide +kernel

private def box12286_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram0_left.bind (run row12286Orientation.signs 1 0x64ba))).map Grid.toRows)
private def box12286_10_gram1_run0 : Option (Grid 12) := box12286_10_gram1_run0Rows.map Grid.ofRows
private theorem box12286_10_gram1_run0_eq : (box12286_10_gram0_left.bind (run row12286Orientation.signs 1 0x64ba)) = box12286_10_gram1_run0 := by decide +kernel

private theorem box12286_10_gram1_run : box12286_10_gram0_left.bind (run row12286Orientation.signs 1 0x64ba) = box12286_10_gram1_run0 :=
  box12286_10_gram1_run0_eq

private def box12286_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram1_run0 0 0 5 6 (94000080648617) false).map Grid.toRows)
private def box12286_10_gram1_left : Option (Grid 12) := box12286_10_gram1_leftRows.map Grid.ofRows
private theorem box12286_10_gram1_left_eq : splitChild? row12286Orientation.signs box12286_10_gram1_run0 0 0 5 6 (94000080648617) false = box12286_10_gram1_left := by decide +kernel

private def box12286_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram1_run0 0 0 5 6 (94000080648617) true).map Grid.toRows)
private def box12286_10_gram1_right : Option (Grid 12) := box12286_10_gram1_rightRows.map Grid.ofRows
private theorem box12286_10_gram1_right_eq : splitChild? row12286Orientation.signs box12286_10_gram1_run0 0 0 5 6 (94000080648617) true = box12286_10_gram1_right := by decide +kernel

private def box12286_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram1_left.bind (run row12286Orientation.signs 30 0x5142425132602130512032106082506251423260213032104296869565826082326021303210869564958295b685b865926565826082829592656582))).map Grid.toRows)
private def box12286_10_gram2_run0 : Option (Grid 12) := box12286_10_gram2_run0Rows.map Grid.ofRows
private theorem box12286_10_gram2_run0_eq : (box12286_10_gram1_left.bind (run row12286Orientation.signs 30 0x5142425132602130512032106082506251423260213032104296869565826082326021303210869564958295b685b865926565826082829592656582)) = box12286_10_gram2_run0 := by decide +kernel

private theorem box12286_10_gram2_run : box12286_10_gram1_left.bind (run row12286Orientation.signs 30 0x5142425132602130512032106082506251423260213032104296869565826082326021303210869564958295b685b865926565826082829592656582) = box12286_10_gram2_run0 :=
  box12286_10_gram2_run0_eq

private def box12286_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram2_run0 0 0 6 11 (-138757563376343) false).map Grid.toRows)
private def box12286_10_gram2_left : Option (Grid 12) := box12286_10_gram2_leftRows.map Grid.ofRows
private theorem box12286_10_gram2_left_eq : splitChild? row12286Orientation.signs box12286_10_gram2_run0 0 0 6 11 (-138757563376343) false = box12286_10_gram2_left := by decide +kernel

private def box12286_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram2_run0 0 0 6 11 (-138757563376343) true).map Grid.toRows)
private def box12286_10_gram2_right : Option (Grid 12) := box12286_10_gram2_rightRows.map Grid.ofRows
private theorem box12286_10_gram2_right_eq : splitChild? row12286Orientation.signs box12286_10_gram2_run0 0 0 6 11 (-138757563376343) true = box12286_10_gram2_right := by decide +kernel

private def box12286_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram2_left.bind (run row12286Orientation.signs 16 0xb1a6b176a176b16561a4a172a142425164ba64b9a7b672b66130213063203210))).map Grid.toRows)
private def box12286_10_gram3_run0 : Option (Grid 12) := box12286_10_gram3_run0Rows.map Grid.ofRows
private theorem box12286_10_gram3_run0_eq : (box12286_10_gram2_left.bind (run row12286Orientation.signs 16 0xb1a6b176a176b16561a4a172a142425164ba64b9a7b672b66130213063203210)) = box12286_10_gram3_run0 := by decide +kernel

private theorem box12286_10_gram3_run : box12286_10_gram2_left.bind (run row12286Orientation.signs 16 0xb1a6b176a176b16561a4a172a142425164ba64b9a7b672b66130213063203210) = box12286_10_gram3_run0 :=
  box12286_10_gram3_run0_eq

def box12286_10_gram3 : Tree 12 := .close 16 0xb1a6b176a176b16561a4a172a142425164ba64b9a7b672b66130213063203210
private theorem box12286_10_gram3_checked : box12286_10_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box12286_10_gram3_run (by decide +kernel)

private def box12286_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram2_right.bind (run row12286Orientation.signs 30 0x61ba61b7b1a6b176a176b16551746154a142514242717451645175a674a6a57661a4a172a1424251a7b675b672b65142726142516130213063203210))).map Grid.toRows)
private def box12286_10_gram4_run0 : Option (Grid 12) := box12286_10_gram4_run0Rows.map Grid.ofRows
private theorem box12286_10_gram4_run0_eq : (box12286_10_gram2_right.bind (run row12286Orientation.signs 30 0x61ba61b7b1a6b176a176b16551746154a142514242717451645175a674a6a57661a4a172a1424251a7b675b672b65142726142516130213063203210)) = box12286_10_gram4_run0 := by decide +kernel

private theorem box12286_10_gram4_run : box12286_10_gram2_right.bind (run row12286Orientation.signs 30 0x61ba61b7b1a6b176a176b16551746154a142514242717451645175a674a6a57661a4a172a1424251a7b675b672b65142726142516130213063203210) = box12286_10_gram4_run0 :=
  box12286_10_gram4_run0_eq

def box12286_10_gram4 : Tree 12 := .close 30 0x61ba61b7b1a6b176a176b16551746154a142514242717451645175a674a6a57661a4a172a1424251a7b675b672b65142726142516130213063203210
private theorem box12286_10_gram4_checked : box12286_10_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram4_run (by decide +kernel)

def box12286_10_gram2 : Tree 12 := .split 30 0x5142425132602130512032106082506251423260213032104296869565826082326021303210869564958295b685b865926565826082829592656582 6 11 (-138757563376343) box12286_10_gram3 box12286_10_gram4
private theorem box12286_10_gram2_checked : box12286_10_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12286_10_gram2_run box12286_10_gram2_left_eq box12286_10_gram2_right_eq box12286_10_gram3_checked box12286_10_gram4_checked

private def box12286_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_10_gram5_run0 : Option (Grid 12) := box12286_10_gram5_run0Rows.map Grid.ofRows
private theorem box12286_10_gram5_run0_eq : (box12286_10_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_10_gram5_run0 := by decide +kernel

private theorem box12286_10_gram5_run : box12286_10_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_10_gram5_run0 :=
  box12286_10_gram5_run0_eq

def box12286_10_gram5 : Tree 12 := .close 1 0xb065
private theorem box12286_10_gram5_checked : box12286_10_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram5_run (by decide +kernel)

def box12286_10_gram1 : Tree 12 := .split 1 0x64ba 5 6 (94000080648617) box12286_10_gram2 box12286_10_gram5
private theorem box12286_10_gram1_checked : box12286_10_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_10_gram1_run box12286_10_gram1_left_eq box12286_10_gram1_right_eq box12286_10_gram2_checked box12286_10_gram5_checked

private def box12286_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram0_right.bind (run row12286Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12286_10_gram6_run0 : Option (Grid 12) := box12286_10_gram6_run0Rows.map Grid.ofRows
private theorem box12286_10_gram6_run0_eq : (box12286_10_gram0_right.bind (run row12286Orientation.signs 1 0x3210)) = box12286_10_gram6_run0 := by decide +kernel

private theorem box12286_10_gram6_run : box12286_10_gram0_right.bind (run row12286Orientation.signs 1 0x3210) = box12286_10_gram6_run0 :=
  box12286_10_gram6_run0_eq

private def box12286_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram6_run0 0 0 5 6 (129477731668083) false).map Grid.toRows)
private def box12286_10_gram6_left : Option (Grid 12) := box12286_10_gram6_leftRows.map Grid.ofRows
private theorem box12286_10_gram6_left_eq : splitChild? row12286Orientation.signs box12286_10_gram6_run0 0 0 5 6 (129477731668083) false = box12286_10_gram6_left := by decide +kernel

private def box12286_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram6_run0 0 0 5 6 (129477731668083) true).map Grid.toRows)
private def box12286_10_gram6_right : Option (Grid 12) := box12286_10_gram6_rightRows.map Grid.ofRows
private theorem box12286_10_gram6_right_eq : splitChild? row12286Orientation.signs box12286_10_gram6_run0 0 0 5 6 (129477731668083) true = box12286_10_gram6_right := by decide +kernel

private theorem box12286_10_gram7_run : box12286_10_gram6_left.bind (run row12286Orientation.signs 0 0x0) = box12286_10_gram6_left :=
  run_from_zero row12286Orientation.signs 0 box12286_10_gram6_left

private def box12286_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram6_left 0 0 6 11 (-68805189500272) false).map Grid.toRows)
private def box12286_10_gram7_left : Option (Grid 12) := box12286_10_gram7_leftRows.map Grid.ofRows
private theorem box12286_10_gram7_left_eq : splitChild? row12286Orientation.signs box12286_10_gram6_left 0 0 6 11 (-68805189500272) false = box12286_10_gram7_left := by decide +kernel

private def box12286_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram6_left 0 0 6 11 (-68805189500272) true).map Grid.toRows)
private def box12286_10_gram7_right : Option (Grid 12) := box12286_10_gram7_rightRows.map Grid.ofRows
private theorem box12286_10_gram7_right_eq : splitChild? row12286Orientation.signs box12286_10_gram6_left 0 0 6 11 (-68805189500272) true = box12286_10_gram7_right := by decide +kernel

private def box12286_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram7_left.bind (run row12286Orientation.signs 1 0xb062))).map Grid.toRows)
private def box12286_10_gram8_run0 : Option (Grid 12) := box12286_10_gram8_run0Rows.map Grid.ofRows
private theorem box12286_10_gram8_run0_eq : (box12286_10_gram7_left.bind (run row12286Orientation.signs 1 0xb062)) = box12286_10_gram8_run0 := by decide +kernel

private theorem box12286_10_gram8_run : box12286_10_gram7_left.bind (run row12286Orientation.signs 1 0xb062) = box12286_10_gram8_run0 :=
  box12286_10_gram8_run0_eq

private def box12286_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram8_run0 0 0 5 6 (91454273992237) false).map Grid.toRows)
private def box12286_10_gram8_left : Option (Grid 12) := box12286_10_gram8_leftRows.map Grid.ofRows
private theorem box12286_10_gram8_left_eq : splitChild? row12286Orientation.signs box12286_10_gram8_run0 0 0 5 6 (91454273992237) false = box12286_10_gram8_left := by decide +kernel

private def box12286_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram8_run0 0 0 5 6 (91454273992237) true).map Grid.toRows)
private def box12286_10_gram8_right : Option (Grid 12) := box12286_10_gram8_rightRows.map Grid.ofRows
private theorem box12286_10_gram8_right_eq : splitChild? row12286Orientation.signs box12286_10_gram8_run0 0 0 5 6 (91454273992237) true = box12286_10_gram8_right := by decide +kernel

private def box12286_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram8_left.bind (run row12286Orientation.signs 28 0x5142213032103260213051203210658260825082506232602130321042968695649582959265658260825360213086958295926565825062))).map Grid.toRows)
private def box12286_10_gram9_run0 : Option (Grid 12) := box12286_10_gram9_run0Rows.map Grid.ofRows
private theorem box12286_10_gram9_run0_eq : (box12286_10_gram8_left.bind (run row12286Orientation.signs 28 0x5142213032103260213051203210658260825082506232602130321042968695649582959265658260825360213086958295926565825062)) = box12286_10_gram9_run0 := by decide +kernel

private theorem box12286_10_gram9_run : box12286_10_gram8_left.bind (run row12286Orientation.signs 28 0x5142213032103260213051203210658260825082506232602130321042968695649582959265658260825360213086958295926565825062) = box12286_10_gram9_run0 :=
  box12286_10_gram9_run0_eq

private def box12286_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram9_run0 0 0 6 11 (-91004924818283) false).map Grid.toRows)
private def box12286_10_gram9_left : Option (Grid 12) := box12286_10_gram9_leftRows.map Grid.ofRows
private theorem box12286_10_gram9_left_eq : splitChild? row12286Orientation.signs box12286_10_gram9_run0 0 0 6 11 (-91004924818283) false = box12286_10_gram9_left := by decide +kernel

private def box12286_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram9_run0 0 0 6 11 (-91004924818283) true).map Grid.toRows)
private def box12286_10_gram9_right : Option (Grid 12) := box12286_10_gram9_rightRows.map Grid.ofRows
private theorem box12286_10_gram9_right_eq : splitChild? row12286Orientation.signs box12286_10_gram9_run0 0 0 6 11 (-91004924818283) true = box12286_10_gram9_right := by decide +kernel

private def box12286_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram9_left.bind (run row12286Orientation.signs 9 0x40214251a7b672b651424251213063203210))).map Grid.toRows)
private def box12286_10_gram10_run0 : Option (Grid 12) := box12286_10_gram10_run0Rows.map Grid.ofRows
private theorem box12286_10_gram10_run0_eq : (box12286_10_gram9_left.bind (run row12286Orientation.signs 9 0x40214251a7b672b651424251213063203210)) = box12286_10_gram10_run0 := by decide +kernel

private theorem box12286_10_gram10_run : box12286_10_gram9_left.bind (run row12286Orientation.signs 9 0x40214251a7b672b651424251213063203210) = box12286_10_gram10_run0 :=
  box12286_10_gram10_run0_eq

private def box12286_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram10_run0 0 0 5 6 (74514273869720) false).map Grid.toRows)
private def box12286_10_gram10_left : Option (Grid 12) := box12286_10_gram10_leftRows.map Grid.ofRows
private theorem box12286_10_gram10_left_eq : splitChild? row12286Orientation.signs box12286_10_gram10_run0 0 0 5 6 (74514273869720) false = box12286_10_gram10_left := by decide +kernel

private def box12286_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram10_run0 0 0 5 6 (74514273869720) true).map Grid.toRows)
private def box12286_10_gram10_right : Option (Grid 12) := box12286_10_gram10_rightRows.map Grid.ofRows
private theorem box12286_10_gram10_right_eq : splitChild? row12286Orientation.signs box12286_10_gram10_run0 0 0 5 6 (74514273869720) true = box12286_10_gram10_right := by decide +kernel

private def box12286_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram10_left.bind (run row12286Orientation.signs 32 0x6094907470439052405250427451403175605120431042b970b6b4a674a6b296b09640966495b9654365b26565826082905251424031632043104296538650866495829592654065608250628652))).map Grid.toRows)
private def box12286_10_gram11_run0 : Option (Grid 12) := box12286_10_gram11_run0Rows.map Grid.ofRows
private theorem box12286_10_gram11_run0_eq : (box12286_10_gram10_left.bind (run row12286Orientation.signs 32 0x6094907470439052405250427451403175605120431042b970b6b4a674a6b296b09640966495b9654365b26565826082905251424031632043104296538650866495829592654065608250628652)) = box12286_10_gram11_run0 := by decide +kernel

private def box12286_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram11_run0.bind (run row12286Orientation.signs 7 0x6094907470439052405250427451))).map Grid.toRows)
private def box12286_10_gram11_run32 : Option (Grid 12) := box12286_10_gram11_run32Rows.map Grid.ofRows
private theorem box12286_10_gram11_run32_eq : (box12286_10_gram11_run0.bind (run row12286Orientation.signs 7 0x6094907470439052405250427451)) = box12286_10_gram11_run32 := by decide +kernel

private theorem box12286_10_gram11_run : box12286_10_gram10_left.bind (run row12286Orientation.signs 39 0x6094907470439052405250427451403175605120431042b970b6b4a674a6b296b09640966495b9654365b26565826082905251424031632043104296538650866495829592654065608250628652) = box12286_10_gram11_run32 :=
  run_from_eq row12286Orientation.signs 32 7 0x6094907470439052405250427451403175605120431042b970b6b4a674a6b296b09640966495b9654365b26565826082905251424031632043104296538650866495829592654065608250628652 box12286_10_gram11_run0_eq (box12286_10_gram11_run32_eq)

def box12286_10_gram11 : Tree 12 := .close 39 0x6094907470439052405250427451403175605120431042b970b6b4a674a6b296b09640966495b9654365b26565826082905251424031632043104296538650866495829592654065608250628652
private theorem box12286_10_gram11_checked : box12286_10_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box12286_10_gram11_run (by decide +kernel)

private def box12286_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram10_right.bind (run row12286Orientation.signs 32 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a14251424251431053864265645340525142425140316130213063204310321040525142425153864265645351422130632043103210429653864065645342514031213063204310321040312130431053864065403132606320b12051204310b08650864065608250825142425140315120431075b65086869564958295b26592654065))).map Grid.toRows)
private def box12286_10_gram12_run0 : Option (Grid 12) := box12286_10_gram12_run0Rows.map Grid.ofRows
private theorem box12286_10_gram12_run0_eq : (box12286_10_gram10_right.bind (run row12286Orientation.signs 32 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a14251424251431053864265645340525142425140316130213063204310321040525142425153864265645351422130632043103210429653864065645342514031213063204310321040312130431053864065403132606320b12051204310b08650864065608250825142425140315120431075b65086869564958295b26592654065)) = box12286_10_gram12_run0 := by decide +kernel

private def box12286_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram12_run0.bind (run row12286Orientation.signs 32 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a142514242514310538642656453405251424251403161302130632043103210405251424251538642656453514221306320431032104296538640656453425140312130))).map Grid.toRows)
private def box12286_10_gram12_run32 : Option (Grid 12) := box12286_10_gram12_run32Rows.map Grid.ofRows
private theorem box12286_10_gram12_run32_eq : (box12286_10_gram12_run0.bind (run row12286Orientation.signs 32 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a142514242514310538642656453405251424251403161302130632043103210405251424251538642656453514221306320431032104296538640656453425140312130)) = box12286_10_gram12_run32 := by decide +kernel

private def box12286_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram12_run32.bind (run row12286Orientation.signs 27 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a1425142))).map Grid.toRows)
private def box12286_10_gram12_run64 : Option (Grid 12) := box12286_10_gram12_run64Rows.map Grid.ofRows
private theorem box12286_10_gram12_run64_eq : (box12286_10_gram12_run32.bind (run row12286Orientation.signs 27 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a1425142)) = box12286_10_gram12_run64 := by decide +kernel

private theorem box12286_10_gram12_run : box12286_10_gram10_right.bind (run row12286Orientation.signs 91 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a14251424251431053864265645340525142425140316130213063204310321040525142425153864265645351422130632043103210429653864065645342514031213063204310321040312130431053864065403132606320b12051204310b08650864065608250825142425140315120431075b65086869564958295b26592654065) = box12286_10_gram12_run64 :=
  run_from_eq row12286Orientation.signs 32 59 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a14251424251431053864265645340525142425140316130213063204310321040525142425153864265645351422130632043103210429653864065645342514031213063204310321040312130431053864065403132606320b12051204310b08650864065608250825142425140315120431075b65086869564958295b26592654065 box12286_10_gram12_run0_eq (run_from_eq row12286Orientation.signs 32 27 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a142514242514310538642656453405251424251403161302130632043103210405251424251538642656453514221306320431032104296538640656453425140312130 box12286_10_gram12_run32_eq (box12286_10_gram12_run64_eq))

def box12286_10_gram12 : Tree 12 := .close 91 0x61ba61b7b1a6b176a1766154a142514242717451645174a64296619491525142645142966194915251426451429661a46453a14251424251431053864265645340525142425140316130213063204310321040525142425153864265645351422130632043103210429653864065645342514031213063204310321040312130431053864065403132606320b12051204310b08650864065608250825142425140315120431075b65086869564958295b26592654065
private theorem box12286_10_gram12_checked : box12286_10_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram12_run (by decide +kernel)

def box12286_10_gram10 : Tree 12 := .split 9 0x40214251a7b672b651424251213063203210 5 6 (74514273869720) box12286_10_gram11 box12286_10_gram12
private theorem box12286_10_gram10_checked : box12286_10_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box12286_10_gram10_run box12286_10_gram10_left_eq box12286_10_gram10_right_eq box12286_10_gram11_checked box12286_10_gram12_checked

private def box12286_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram9_right.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_10_gram13_run0 : Option (Grid 12) := box12286_10_gram13_run0Rows.map Grid.ofRows
private theorem box12286_10_gram13_run0_eq : (box12286_10_gram9_right.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_10_gram13_run0 := by decide +kernel

private theorem box12286_10_gram13_run : box12286_10_gram9_right.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_10_gram13_run0 :=
  box12286_10_gram13_run0_eq

private def box12286_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram13_run0 0 0 5 6 (74514273869720) false).map Grid.toRows)
private def box12286_10_gram13_left : Option (Grid 12) := box12286_10_gram13_leftRows.map Grid.ofRows
private theorem box12286_10_gram13_left_eq : splitChild? row12286Orientation.signs box12286_10_gram13_run0 0 0 5 6 (74514273869720) false = box12286_10_gram13_left := by decide +kernel

private def box12286_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram13_run0 0 0 5 6 (74514273869720) true).map Grid.toRows)
private def box12286_10_gram13_right : Option (Grid 12) := box12286_10_gram13_rightRows.map Grid.ofRows
private theorem box12286_10_gram13_right_eq : splitChild? row12286Orientation.signs box12286_10_gram13_run0 0 0 5 6 (74514273869720) true = box12286_10_gram13_right := by decide +kernel

private def box12286_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram13_left.bind (run row12286Orientation.signs 5 0xb830b397b086b8658652))).map Grid.toRows)
private def box12286_10_gram14_run0 : Option (Grid 12) := box12286_10_gram14_run0Rows.map Grid.ofRows
private theorem box12286_10_gram14_run0_eq : (box12286_10_gram13_left.bind (run row12286Orientation.signs 5 0xb830b397b086b8658652)) = box12286_10_gram14_run0 := by decide +kernel

private theorem box12286_10_gram14_run : box12286_10_gram13_left.bind (run row12286Orientation.signs 5 0xb830b397b086b8658652) = box12286_10_gram14_run0 :=
  box12286_10_gram14_run0_eq

def box12286_10_gram14 : Tree 12 := .close 5 0xb830b397b086b8658652
private theorem box12286_10_gram14_checked : box12286_10_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box12286_10_gram14_run (by decide +kernel)

private def box12286_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram13_right.bind (run row12286Orientation.signs 24 0x61a4a194917061306320a12064bab498a9b670b6b086a086a076a8b5b865a86584659052a9b7a5b670b6b0868695b965))).map Grid.toRows)
private def box12286_10_gram15_run0 : Option (Grid 12) := box12286_10_gram15_run0Rows.map Grid.ofRows
private theorem box12286_10_gram15_run0_eq : (box12286_10_gram13_right.bind (run row12286Orientation.signs 24 0x61a4a194917061306320a12064bab498a9b670b6b086a086a076a8b5b865a86584659052a9b7a5b670b6b0868695b965)) = box12286_10_gram15_run0 := by decide +kernel

private theorem box12286_10_gram15_run : box12286_10_gram13_right.bind (run row12286Orientation.signs 24 0x61a4a194917061306320a12064bab498a9b670b6b086a086a076a8b5b865a86584659052a9b7a5b670b6b0868695b965) = box12286_10_gram15_run0 :=
  box12286_10_gram15_run0_eq

def box12286_10_gram15 : Tree 12 := .close 24 0x61a4a194917061306320a12064bab498a9b670b6b086a086a076a8b5b865a86584659052a9b7a5b670b6b0868695b965
private theorem box12286_10_gram15_checked : box12286_10_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram15_run (by decide +kernel)

def box12286_10_gram13 : Tree 12 := .split 1 0xa7b6 5 6 (74514273869720) box12286_10_gram14 box12286_10_gram15
private theorem box12286_10_gram13_checked : box12286_10_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box12286_10_gram13_run box12286_10_gram13_left_eq box12286_10_gram13_right_eq box12286_10_gram14_checked box12286_10_gram15_checked

def box12286_10_gram9 : Tree 12 := .split 28 0x5142213032103260213051203210658260825082506232602130321042968695649582959265658260825360213086958295926565825062 6 11 (-91004924818283) box12286_10_gram10 box12286_10_gram13
private theorem box12286_10_gram9_checked : box12286_10_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box12286_10_gram9_run box12286_10_gram9_left_eq box12286_10_gram9_right_eq box12286_10_gram10_checked box12286_10_gram13_checked

private def box12286_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram8_right.bind (run row12286Orientation.signs 12 0x2130321021303210213032605086608264a5869582959265))).map Grid.toRows)
private def box12286_10_gram16_run0 : Option (Grid 12) := box12286_10_gram16_run0Rows.map Grid.ofRows
private theorem box12286_10_gram16_run0_eq : (box12286_10_gram8_right.bind (run row12286Orientation.signs 12 0x2130321021303210213032605086608264a5869582959265)) = box12286_10_gram16_run0 := by decide +kernel

private theorem box12286_10_gram16_run : box12286_10_gram8_right.bind (run row12286Orientation.signs 12 0x2130321021303210213032605086608264a5869582959265) = box12286_10_gram16_run0 :=
  box12286_10_gram16_run0_eq

private def box12286_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram16_run0 0 0 6 11 (-91004924818283) false).map Grid.toRows)
private def box12286_10_gram16_left : Option (Grid 12) := box12286_10_gram16_leftRows.map Grid.ofRows
private theorem box12286_10_gram16_left_eq : splitChild? row12286Orientation.signs box12286_10_gram16_run0 0 0 6 11 (-91004924818283) false = box12286_10_gram16_left := by decide +kernel

private def box12286_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram16_run0 0 0 6 11 (-91004924818283) true).map Grid.toRows)
private def box12286_10_gram16_right : Option (Grid 12) := box12286_10_gram16_rightRows.map Grid.ofRows
private theorem box12286_10_gram16_right_eq : splitChild? row12286Orientation.signs box12286_10_gram16_run0 0 0 6 11 (-91004924818283) true = box12286_10_gram16_right := by decide +kernel

private def box12286_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram16_left.bind (run row12286Orientation.signs 3 0xa7b661306320))).map Grid.toRows)
private def box12286_10_gram17_run0 : Option (Grid 12) := box12286_10_gram17_run0Rows.map Grid.ofRows
private theorem box12286_10_gram17_run0_eq : (box12286_10_gram16_left.bind (run row12286Orientation.signs 3 0xa7b661306320)) = box12286_10_gram17_run0 := by decide +kernel

private theorem box12286_10_gram17_run : box12286_10_gram16_left.bind (run row12286Orientation.signs 3 0xa7b661306320) = box12286_10_gram17_run0 :=
  box12286_10_gram17_run0_eq

private def box12286_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram17_run0 0 0 5 6 (110466002830160) false).map Grid.toRows)
private def box12286_10_gram17_left : Option (Grid 12) := box12286_10_gram17_leftRows.map Grid.ofRows
private theorem box12286_10_gram17_left_eq : splitChild? row12286Orientation.signs box12286_10_gram17_run0 0 0 5 6 (110466002830160) false = box12286_10_gram17_left := by decide +kernel

private def box12286_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram17_run0 0 0 5 6 (110466002830160) true).map Grid.toRows)
private def box12286_10_gram17_right : Option (Grid 12) := box12286_10_gram17_rightRows.map Grid.ofRows
private theorem box12286_10_gram17_right_eq : splitChild? row12286Orientation.signs box12286_10_gram17_run0 0 0 5 6 (110466002830160) true = box12286_10_gram17_right := by decide +kernel

private def box12286_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram17_left.bind (run row12286Orientation.signs 26 0x61545463645363825142425143213260613021306320512043103210508640656082213042965386328650868695829592655360))).map Grid.toRows)
private def box12286_10_gram18_run0 : Option (Grid 12) := box12286_10_gram18_run0Rows.map Grid.ofRows
private theorem box12286_10_gram18_run0_eq : (box12286_10_gram17_left.bind (run row12286Orientation.signs 26 0x61545463645363825142425143213260613021306320512043103210508640656082213042965386328650868695829592655360)) = box12286_10_gram18_run0 := by decide +kernel

private theorem box12286_10_gram18_run : box12286_10_gram17_left.bind (run row12286Orientation.signs 26 0x61545463645363825142425143213260613021306320512043103210508640656082213042965386328650868695829592655360) = box12286_10_gram18_run0 :=
  box12286_10_gram18_run0_eq

def box12286_10_gram18 : Tree 12 := .close 26 0x61545463645363825142425143213260613021306320512043103210508640656082213042965386328650868695829592655360
private theorem box12286_10_gram18_checked : box12286_10_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12286_10_gram18_run (by decide +kernel)

private def box12286_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram17_right.bind (run row12286Orientation.signs 23 0xa1755174a154715471535142425121305120a5b675b674a64296538632865086517664a586958295926553625360))).map Grid.toRows)
private def box12286_10_gram19_run0 : Option (Grid 12) := box12286_10_gram19_run0Rows.map Grid.ofRows
private theorem box12286_10_gram19_run0_eq : (box12286_10_gram17_right.bind (run row12286Orientation.signs 23 0xa1755174a154715471535142425121305120a5b675b674a64296538632865086517664a586958295926553625360)) = box12286_10_gram19_run0 := by decide +kernel

private theorem box12286_10_gram19_run : box12286_10_gram17_right.bind (run row12286Orientation.signs 23 0xa1755174a154715471535142425121305120a5b675b674a64296538632865086517664a586958295926553625360) = box12286_10_gram19_run0 :=
  box12286_10_gram19_run0_eq

def box12286_10_gram19 : Tree 12 := .close 23 0xa1755174a154715471535142425121305120a5b675b674a64296538632865086517664a586958295926553625360
private theorem box12286_10_gram19_checked : box12286_10_gram19.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram19_run (by decide +kernel)

def box12286_10_gram17 : Tree 12 := .split 3 0xa7b661306320 5 6 (110466002830160) box12286_10_gram18 box12286_10_gram19
private theorem box12286_10_gram17_checked : box12286_10_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box12286_10_gram17_run box12286_10_gram17_left_eq box12286_10_gram17_right_eq box12286_10_gram18_checked box12286_10_gram19_checked

private def box12286_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram16_right.bind (run row12286Orientation.signs 5 0xa9b7a7b6613063203210))).map Grid.toRows)
private def box12286_10_gram20_run0 : Option (Grid 12) := box12286_10_gram20_run0Rows.map Grid.ofRows
private theorem box12286_10_gram20_run0_eq : (box12286_10_gram16_right.bind (run row12286Orientation.signs 5 0xa9b7a7b6613063203210)) = box12286_10_gram20_run0 := by decide +kernel

private theorem box12286_10_gram20_run : box12286_10_gram16_right.bind (run row12286Orientation.signs 5 0xa9b7a7b6613063203210) = box12286_10_gram20_run0 :=
  box12286_10_gram20_run0_eq

private def box12286_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram20_run0 0 0 5 6 (110466002830160) false).map Grid.toRows)
private def box12286_10_gram20_left : Option (Grid 12) := box12286_10_gram20_leftRows.map Grid.ofRows
private theorem box12286_10_gram20_left_eq : splitChild? row12286Orientation.signs box12286_10_gram20_run0 0 0 5 6 (110466002830160) false = box12286_10_gram20_left := by decide +kernel

private def box12286_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram20_run0 0 0 5 6 (110466002830160) true).map Grid.toRows)
private def box12286_10_gram20_right : Option (Grid 12) := box12286_10_gram20_rightRows.map Grid.ofRows
private theorem box12286_10_gram20_right_eq : splitChild? row12286Orientation.signs box12286_10_gram20_run0 0 0 5 6 (110466002830160) true = box12286_10_gram20_right := by decide +kernel

private def box12286_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram20_left.bind (run row12286Orientation.signs 25 0x6154546364536382514243213260613021306320512043103210508640656082508221304296538632868695829592655360))).map Grid.toRows)
private def box12286_10_gram21_run0 : Option (Grid 12) := box12286_10_gram21_run0Rows.map Grid.ofRows
private theorem box12286_10_gram21_run0_eq : (box12286_10_gram20_left.bind (run row12286Orientation.signs 25 0x6154546364536382514243213260613021306320512043103210508640656082508221304296538632868695829592655360)) = box12286_10_gram21_run0 := by decide +kernel

private theorem box12286_10_gram21_run : box12286_10_gram20_left.bind (run row12286Orientation.signs 25 0x6154546364536382514243213260613021306320512043103210508640656082508221304296538632868695829592655360) = box12286_10_gram21_run0 :=
  box12286_10_gram21_run0_eq

def box12286_10_gram21 : Tree 12 := .close 25 0x6154546364536382514243213260613021306320512043103210508640656082508221304296538632868695829592655360
private theorem box12286_10_gram21_checked : box12286_10_gram21.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12286_10_gram21_run (by decide +kernel)

private def box12286_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram20_right.bind (run row12286Orientation.signs 28 0x63206310321061bab186b176b8658165a1946194618260829152514242512130b120512042963286b0865086517664a586958295b2659265))).map Grid.toRows)
private def box12286_10_gram22_run0 : Option (Grid 12) := box12286_10_gram22_run0Rows.map Grid.ofRows
private theorem box12286_10_gram22_run0_eq : (box12286_10_gram20_right.bind (run row12286Orientation.signs 28 0x63206310321061bab186b176b8658165a1946194618260829152514242512130b120512042963286b0865086517664a586958295b2659265)) = box12286_10_gram22_run0 := by decide +kernel

private theorem box12286_10_gram22_run : box12286_10_gram20_right.bind (run row12286Orientation.signs 28 0x63206310321061bab186b176b8658165a1946194618260829152514242512130b120512042963286b0865086517664a586958295b2659265) = box12286_10_gram22_run0 :=
  box12286_10_gram22_run0_eq

def box12286_10_gram22 : Tree 12 := .close 28 0x63206310321061bab186b176b8658165a1946194618260829152514242512130b120512042963286b0865086517664a586958295b2659265
private theorem box12286_10_gram22_checked : box12286_10_gram22.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram22_run (by decide +kernel)

def box12286_10_gram20 : Tree 12 := .split 5 0xa9b7a7b6613063203210 5 6 (110466002830160) box12286_10_gram21 box12286_10_gram22
private theorem box12286_10_gram20_checked : box12286_10_gram20.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box12286_10_gram20_run box12286_10_gram20_left_eq box12286_10_gram20_right_eq box12286_10_gram21_checked box12286_10_gram22_checked

def box12286_10_gram16 : Tree 12 := .split 12 0x2130321021303210213032605086608264a5869582959265 6 11 (-91004924818283) box12286_10_gram17 box12286_10_gram20
private theorem box12286_10_gram16_checked : box12286_10_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box12286_10_gram16_run box12286_10_gram16_left_eq box12286_10_gram16_right_eq box12286_10_gram17_checked box12286_10_gram20_checked

def box12286_10_gram8 : Tree 12 := .split 1 0xb062 5 6 (91454273992237) box12286_10_gram9 box12286_10_gram16
private theorem box12286_10_gram8_checked : box12286_10_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box12286_10_gram8_run box12286_10_gram8_left_eq box12286_10_gram8_right_eq box12286_10_gram9_checked box12286_10_gram16_checked

private def box12286_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram7_right.bind (run row12286Orientation.signs 4 0xa6b7a7b6b6a7a7b6))).map Grid.toRows)
private def box12286_10_gram23_run0 : Option (Grid 12) := box12286_10_gram23_run0Rows.map Grid.ofRows
private theorem box12286_10_gram23_run0_eq : (box12286_10_gram7_right.bind (run row12286Orientation.signs 4 0xa6b7a7b6b6a7a7b6)) = box12286_10_gram23_run0 := by decide +kernel

private theorem box12286_10_gram23_run : box12286_10_gram7_right.bind (run row12286Orientation.signs 4 0xa6b7a7b6b6a7a7b6) = box12286_10_gram23_run0 :=
  box12286_10_gram23_run0_eq

def box12286_10_gram23 : Tree 12 := .close 4 0xa6b7a7b6b6a7a7b6
private theorem box12286_10_gram23_checked : box12286_10_gram23.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram23_run (by decide +kernel)

def box12286_10_gram7 : Tree 12 := .split 0 0x0 6 11 (-68805189500272) box12286_10_gram8 box12286_10_gram23
private theorem box12286_10_gram7_checked : box12286_10_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box12286_10_gram7_run box12286_10_gram7_left_eq box12286_10_gram7_right_eq box12286_10_gram8_checked box12286_10_gram23_checked

private def box12286_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram6_right.bind (run row12286Orientation.signs 2 0x64a5a765))).map Grid.toRows)
private def box12286_10_gram24_run0 : Option (Grid 12) := box12286_10_gram24_run0Rows.map Grid.ofRows
private theorem box12286_10_gram24_run0_eq : (box12286_10_gram6_right.bind (run row12286Orientation.signs 2 0x64a5a765)) = box12286_10_gram24_run0 := by decide +kernel

private theorem box12286_10_gram24_run : box12286_10_gram6_right.bind (run row12286Orientation.signs 2 0x64a5a765) = box12286_10_gram24_run0 :=
  box12286_10_gram24_run0_eq

private def box12286_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram24_run0 0 0 6 11 (-68805189500272) false).map Grid.toRows)
private def box12286_10_gram24_left : Option (Grid 12) := box12286_10_gram24_leftRows.map Grid.ofRows
private theorem box12286_10_gram24_left_eq : splitChild? row12286Orientation.signs box12286_10_gram24_run0 0 0 6 11 (-68805189500272) false = box12286_10_gram24_left := by decide +kernel

private def box12286_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_10_gram24_run0 0 0 6 11 (-68805189500272) true).map Grid.toRows)
private def box12286_10_gram24_right : Option (Grid 12) := box12286_10_gram24_rightRows.map Grid.ofRows
private theorem box12286_10_gram24_right_eq : splitChild? row12286Orientation.signs box12286_10_gram24_run0 0 0 6 11 (-68805189500272) true = box12286_10_gram24_right := by decide +kernel

private def box12286_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram24_left.bind (run row12286Orientation.signs 32 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9a5b6429692b542a586958295b985b865b26592656082326065b9a5b692b5b69586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865))).map Grid.toRows)
private def box12286_10_gram25_run0 : Option (Grid 12) := box12286_10_gram25_run0Rows.map Grid.ofRows
private theorem box12286_10_gram25_run0_eq : (box12286_10_gram24_left.bind (run row12286Orientation.signs 32 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9a5b6429692b542a586958295b985b865b26592656082326065b9a5b692b5b69586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865)) = box12286_10_gram25_run0 := by decide +kernel

private def box12286_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram25_run0.bind (run row12286Orientation.signs 32 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9))).map Grid.toRows)
private def box12286_10_gram25_run32 : Option (Grid 12) := box12286_10_gram25_run32Rows.map Grid.ofRows
private theorem box12286_10_gram25_run32_eq : (box12286_10_gram25_run0.bind (run row12286Orientation.signs 32 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9)) = box12286_10_gram25_run32 := by decide +kernel

private def box12286_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram25_run32.bind (run row12286Orientation.signs 4 0xa241213032104296))).map Grid.toRows)
private def box12286_10_gram25_run64 : Option (Grid 12) := box12286_10_gram25_run64Rows.map Grid.ofRows
private theorem box12286_10_gram25_run64_eq : (box12286_10_gram25_run32.bind (run row12286Orientation.signs 4 0xa241213032104296)) = box12286_10_gram25_run64 := by decide +kernel

private theorem box12286_10_gram25_run : box12286_10_gram24_left.bind (run row12286Orientation.signs 68 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9a5b6429692b542a586958295b985b865b26592656082326065b9a5b692b5b69586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865) = box12286_10_gram25_run64 :=
  run_from_eq row12286Orientation.signs 32 36 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9a5b6429692b542a586958295b985b865b26592656082326065b9a5b692b5b69586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865 box12286_10_gram25_run0_eq (run_from_eq row12286Orientation.signs 32 4 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9 box12286_10_gram25_run32_eq (box12286_10_gram25_run64_eq))

def box12286_10_gram25 : Tree 12 := .close 68 0xa241213032104296a17692b5b265926561a4a142a132a3213260613021306320321065b9a3b742a5b985b385b86560825362a14232602130632032108695829560823260213065b9a5b6429692b542a586958295b985b865b26592656082326065b9a5b692b5b69586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865
private theorem box12286_10_gram25_checked : box12286_10_gram25.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12286_10_gram25_run (by decide +kernel)

private def box12286_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_10_gram24_right.bind (run row12286Orientation.signs 4 0xa6b7a7b6b6a7a7b6))).map Grid.toRows)
private def box12286_10_gram26_run0 : Option (Grid 12) := box12286_10_gram26_run0Rows.map Grid.ofRows
private theorem box12286_10_gram26_run0_eq : (box12286_10_gram24_right.bind (run row12286Orientation.signs 4 0xa6b7a7b6b6a7a7b6)) = box12286_10_gram26_run0 := by decide +kernel

private theorem box12286_10_gram26_run : box12286_10_gram24_right.bind (run row12286Orientation.signs 4 0xa6b7a7b6b6a7a7b6) = box12286_10_gram26_run0 :=
  box12286_10_gram26_run0_eq

def box12286_10_gram26 : Tree 12 := .close 4 0xa6b7a7b6b6a7a7b6
private theorem box12286_10_gram26_checked : box12286_10_gram26.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12286_10_gram26_run (by decide +kernel)

def box12286_10_gram24 : Tree 12 := .split 2 0x64a5a765 6 11 (-68805189500272) box12286_10_gram25 box12286_10_gram26
private theorem box12286_10_gram24_checked : box12286_10_gram24.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box12286_10_gram24_run box12286_10_gram24_left_eq box12286_10_gram24_right_eq box12286_10_gram25_checked box12286_10_gram26_checked

def box12286_10_gram6 : Tree 12 := .split 1 0x3210 5 6 (129477731668083) box12286_10_gram7 box12286_10_gram24
private theorem box12286_10_gram6_checked : box12286_10_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_10_gram6_run box12286_10_gram6_left_eq box12286_10_gram6_right_eq box12286_10_gram7_checked box12286_10_gram24_checked

def box12286_10_gram0 : Tree 12 := .split 7 0x213032103260213074b960824031 6 11 (-113204660136294) box12286_10_gram1 box12286_10_gram6
private theorem box12286_10_gram0_checked : box12286_10_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_10_start = true :=
  Tree.checkToFrom_split_eq box12286_10_gram0_run box12286_10_gram0_left_eq box12286_10_gram0_right_eq box12286_10_gram1_checked box12286_10_gram6_checked

def box12286_10 : CoherenceTree 12 := .box box12286_10_gram0

theorem box12286_10_checked : box12286_10.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12286_10_gram0)
    box12286_10_start_eq box12286_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
