module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.Bounds

/-! # Gram checks for row 23817 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_12_gram1_run0 : Option (Grid 12) := box23817_12_gram1_run0Rows.map Grid.ofRows
private theorem box23817_12_gram1_run0_eq : (box23817_12_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_12_gram1_run0 := by decide +kernel

private theorem box23817_12_gram1_run : box23817_12_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_12_gram1_run0 :=
  box23817_12_gram1_run0_eq

private def box23817_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram1_run0 0 0 0 7 (99371737787799) false).map Grid.toRows)
private def box23817_12_gram1_left : Option (Grid 12) := box23817_12_gram1_leftRows.map Grid.ofRows
private theorem box23817_12_gram1_left_eq : splitChild? row23817Orientation.signs box23817_12_gram1_run0 0 0 0 7 (99371737787799) false = box23817_12_gram1_left := by decide +kernel

private def box23817_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram1_run0 0 0 0 7 (99371737787799) true).map Grid.toRows)
private def box23817_12_gram1_right : Option (Grid 12) := box23817_12_gram1_rightRows.map Grid.ofRows
private theorem box23817_12_gram1_right_eq : splitChild? row23817Orientation.signs box23817_12_gram1_run0 0 0 0 7 (99371737787799) true = box23817_12_gram1_right := by decide +kernel

private def box23817_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_12_gram2_run0 : Option (Grid 12) := box23817_12_gram2_run0Rows.map Grid.ofRows
private theorem box23817_12_gram2_run0_eq : (box23817_12_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_12_gram2_run0 := by decide +kernel

private theorem box23817_12_gram2_run : box23817_12_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_12_gram2_run0 :=
  box23817_12_gram2_run0_eq

def box23817_12_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_12_gram2_checked : box23817_12_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_12_gram2_run (by decide +kernel)

private def box23817_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130))).map Grid.toRows)
private def box23817_12_gram3_run0 : Option (Grid 12) := box23817_12_gram3_run0Rows.map Grid.ofRows
private theorem box23817_12_gram3_run0_eq : (box23817_12_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130)) = box23817_12_gram3_run0 := by decide +kernel

private theorem box23817_12_gram3_run : box23817_12_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130) = box23817_12_gram3_run0 :=
  box23817_12_gram3_run0_eq

private def box23817_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram3_run0 0 0 1 2 (87081405796769) false).map Grid.toRows)
private def box23817_12_gram3_left : Option (Grid 12) := box23817_12_gram3_leftRows.map Grid.ofRows
private theorem box23817_12_gram3_left_eq : splitChild? row23817Orientation.signs box23817_12_gram3_run0 0 0 1 2 (87081405796769) false = box23817_12_gram3_left := by decide +kernel

private def box23817_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram3_run0 0 0 1 2 (87081405796769) true).map Grid.toRows)
private def box23817_12_gram3_right : Option (Grid 12) := box23817_12_gram3_rightRows.map Grid.ofRows
private theorem box23817_12_gram3_right_eq : splitChild? row23817Orientation.signs box23817_12_gram3_run0 0 0 1 2 (87081405796769) true = box23817_12_gram3_right := by decide +kernel

private def box23817_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021))).map Grid.toRows)
private def box23817_12_gram4_run0 : Option (Grid 12) := box23817_12_gram4_run0Rows.map Grid.ofRows
private theorem box23817_12_gram4_run0_eq : (box23817_12_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021)) = box23817_12_gram4_run0 := by decide +kernel

private theorem box23817_12_gram4_run : box23817_12_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021) = box23817_12_gram4_run0 :=
  box23817_12_gram4_run0_eq

private def box23817_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram4_run0 0 0 0 7 (117574833499777) false).map Grid.toRows)
private def box23817_12_gram4_left : Option (Grid 12) := box23817_12_gram4_leftRows.map Grid.ofRows
private theorem box23817_12_gram4_left_eq : splitChild? row23817Orientation.signs box23817_12_gram4_run0 0 0 0 7 (117574833499777) false = box23817_12_gram4_left := by decide +kernel

private def box23817_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram4_run0 0 0 0 7 (117574833499777) true).map Grid.toRows)
private def box23817_12_gram4_right : Option (Grid 12) := box23817_12_gram4_rightRows.map Grid.ofRows
private theorem box23817_12_gram4_right_eq : splitChild? row23817Orientation.signs box23817_12_gram4_run0 0 0 0 7 (117574833499777) true = box23817_12_gram4_right := by decide +kernel

private def box23817_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_12_gram5_run0 : Option (Grid 12) := box23817_12_gram5_run0Rows.map Grid.ofRows
private theorem box23817_12_gram5_run0_eq : (box23817_12_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_12_gram5_run0 := by decide +kernel

private theorem box23817_12_gram5_run : box23817_12_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_12_gram5_run0 :=
  box23817_12_gram5_run0_eq

def box23817_12_gram5 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_12_gram5_checked : box23817_12_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_12_gram5_run (by decide +kernel)

private def box23817_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram4_right.bind (run row23817Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23817_12_gram6_run0 : Option (Grid 12) := box23817_12_gram6_run0Rows.map Grid.ofRows
private theorem box23817_12_gram6_run0_eq : (box23817_12_gram4_right.bind (run row23817Orientation.signs 1 0x7620)) = box23817_12_gram6_run0 := by decide +kernel

private theorem box23817_12_gram6_run : box23817_12_gram4_right.bind (run row23817Orientation.signs 1 0x7620) = box23817_12_gram6_run0 :=
  box23817_12_gram6_run0_eq

private def box23817_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram6_run0 0 0 1 2 (74073552168113) false).map Grid.toRows)
private def box23817_12_gram6_left : Option (Grid 12) := box23817_12_gram6_leftRows.map Grid.ofRows
private theorem box23817_12_gram6_left_eq : splitChild? row23817Orientation.signs box23817_12_gram6_run0 0 0 1 2 (74073552168113) false = box23817_12_gram6_left := by decide +kernel

private def box23817_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram6_run0 0 0 1 2 (74073552168113) true).map Grid.toRows)
private def box23817_12_gram6_right : Option (Grid 12) := box23817_12_gram6_rightRows.map Grid.ofRows
private theorem box23817_12_gram6_right_eq : splitChild? row23817Orientation.signs box23817_12_gram6_run0 0 0 1 2 (74073552168113) true = box23817_12_gram6_right := by decide +kernel

private def box23817_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram6_left.bind (run row23817Orientation.signs 32 0x90a7a096a076a69397539053a3729562605276327532a671a071a24192315321502142607160216076207320a17691639153715363526052763275327032406173513251a64163215321602150219160712061204210))).map Grid.toRows)
private def box23817_12_gram7_run0 : Option (Grid 12) := box23817_12_gram7_run0Rows.map Grid.ofRows
private theorem box23817_12_gram7_run0_eq : (box23817_12_gram6_left.bind (run row23817Orientation.signs 32 0x90a7a096a076a69397539053a3729562605276327532a671a071a24192315321502142607160216076207320a17691639153715363526052763275327032406173513251a64163215321602150219160712061204210)) = box23817_12_gram7_run0 := by decide +kernel

private def box23817_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram7_run0.bind (run row23817Orientation.signs 11 0x90a7a096a076a69397539053a3729562605276327532))).map Grid.toRows)
private def box23817_12_gram7_run32 : Option (Grid 12) := box23817_12_gram7_run32Rows.map Grid.ofRows
private theorem box23817_12_gram7_run32_eq : (box23817_12_gram7_run0.bind (run row23817Orientation.signs 11 0x90a7a096a076a69397539053a3729562605276327532)) = box23817_12_gram7_run32 := by decide +kernel

private theorem box23817_12_gram7_run : box23817_12_gram6_left.bind (run row23817Orientation.signs 43 0x90a7a096a076a69397539053a3729562605276327532a671a071a24192315321502142607160216076207320a17691639153715363526052763275327032406173513251a64163215321602150219160712061204210) = box23817_12_gram7_run32 :=
  run_from_eq row23817Orientation.signs 32 11 0x90a7a096a076a69397539053a3729562605276327532a671a071a24192315321502142607160216076207320a17691639153715363526052763275327032406173513251a64163215321602150219160712061204210 box23817_12_gram7_run0_eq (box23817_12_gram7_run32_eq)

def box23817_12_gram7 : Tree 12 := .close 43 0x90a7a096a076a69397539053a3729562605276327532a671a071a24192315321502142607160216076207320a17691639153715363526052763275327032406173513251a64163215321602150219160712061204210
private theorem box23817_12_gram7_checked : box23817_12_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_12_gram7_run (by decide +kernel)

private def box23817_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram6_right.bind (run row23817Orientation.signs 32 0xa670762060a7a096a076904394a043a0a690a340a396a096a076a031a690a396a176a076a693a372a072a396a296a693a37292314321a296915391626352a6715371923176214260916076209153615260527132425153215021732071203210))).map Grid.toRows)
private def box23817_12_gram8_run0 : Option (Grid 12) := box23817_12_gram8_run0Rows.map Grid.ofRows
private theorem box23817_12_gram8_run0_eq : (box23817_12_gram6_right.bind (run row23817Orientation.signs 32 0xa670762060a7a096a076904394a043a0a690a340a396a096a076a031a690a396a176a076a693a372a072a396a296a693a37292314321a296915391626352a6715371923176214260916076209153615260527132425153215021732071203210)) = box23817_12_gram8_run0 := by decide +kernel

private def box23817_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram8_run0.bind (run row23817Orientation.signs 16 0xa670762060a7a096a076904394a043a0a690a340a396a096a076a031a690a396))).map Grid.toRows)
private def box23817_12_gram8_run32 : Option (Grid 12) := box23817_12_gram8_run32Rows.map Grid.ofRows
private theorem box23817_12_gram8_run32_eq : (box23817_12_gram8_run0.bind (run row23817Orientation.signs 16 0xa670762060a7a096a076904394a043a0a690a340a396a096a076a031a690a396)) = box23817_12_gram8_run32 := by decide +kernel

private theorem box23817_12_gram8_run : box23817_12_gram6_right.bind (run row23817Orientation.signs 48 0xa670762060a7a096a076904394a043a0a690a340a396a096a076a031a690a396a176a076a693a372a072a396a296a693a37292314321a296915391626352a6715371923176214260916076209153615260527132425153215021732071203210) = box23817_12_gram8_run32 :=
  run_from_eq row23817Orientation.signs 32 16 0xa670762060a7a096a076904394a043a0a690a340a396a096a076a031a690a396a176a076a693a372a072a396a296a693a37292314321a296915391626352a6715371923176214260916076209153615260527132425153215021732071203210 box23817_12_gram8_run0_eq (box23817_12_gram8_run32_eq)

def box23817_12_gram8 : Tree 12 := .close 48 0xa670762060a7a096a076904394a043a0a690a340a396a096a076a031a690a396a176a076a693a372a072a396a296a693a37292314321a296915391626352a6715371923176214260916076209153615260527132425153215021732071203210
private theorem box23817_12_gram8_checked : box23817_12_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box23817_12_gram8_run (by decide +kernel)

def box23817_12_gram6 : Tree 12 := .split 1 0x7620 1 2 (74073552168113) box23817_12_gram7 box23817_12_gram8
private theorem box23817_12_gram6_checked : box23817_12_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_12_gram6_run box23817_12_gram6_left_eq box23817_12_gram6_right_eq box23817_12_gram7_checked box23817_12_gram8_checked

def box23817_12_gram4 : Tree 12 := .split 4 0x3210216060525021 0 7 (117574833499777) box23817_12_gram5 box23817_12_gram6
private theorem box23817_12_gram4_checked : box23817_12_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_12_gram4_run box23817_12_gram4_left_eq box23817_12_gram4_right_eq box23817_12_gram5_checked box23817_12_gram6_checked

private def box23817_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram3_right.bind (run row23817Orientation.signs 11 0x73107132703173217130732032107132703221303210))).map Grid.toRows)
private def box23817_12_gram9_run0 : Option (Grid 12) := box23817_12_gram9_run0Rows.map Grid.ofRows
private theorem box23817_12_gram9_run0_eq : (box23817_12_gram3_right.bind (run row23817Orientation.signs 11 0x73107132703173217130732032107132703221303210)) = box23817_12_gram9_run0 := by decide +kernel

private theorem box23817_12_gram9_run : box23817_12_gram3_right.bind (run row23817Orientation.signs 11 0x73107132703173217130732032107132703221303210) = box23817_12_gram9_run0 :=
  box23817_12_gram9_run0_eq

def box23817_12_gram9 : Tree 12 := .close 11 0x73107132703173217130732032107132703221303210
private theorem box23817_12_gram9_checked : box23817_12_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_12_gram9_run (by decide +kernel)

def box23817_12_gram3 : Tree 12 := .split 3 0x213032102130 1 2 (87081405796769) box23817_12_gram4 box23817_12_gram9
private theorem box23817_12_gram3_checked : box23817_12_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_12_gram3_run box23817_12_gram3_left_eq box23817_12_gram3_right_eq box23817_12_gram4_checked box23817_12_gram9_checked

def box23817_12_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (99371737787799) box23817_12_gram2 box23817_12_gram3
theorem box23817_12_gram1_checked : box23817_12_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_12_gram1_run box23817_12_gram1_left_eq box23817_12_gram1_right_eq box23817_12_gram2_checked box23817_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
