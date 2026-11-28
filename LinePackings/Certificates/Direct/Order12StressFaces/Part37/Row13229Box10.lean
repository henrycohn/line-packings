module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13229_10_start : Option (Grid 12) := box13229_10_startRows.map Grid.ofRows
private theorem box13229_10_start_eq : (some (angleStart row13229Pattern row13229Cuts (207482242207841, 207851678114774))) = box13229_10_start := by decide +kernel

private def box13229_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_start.bind (run row13229Orientation.signs 11 0x42962130321092a6a29692a6a29661a4b694a0832130))).map Grid.toRows)
private def box13229_10_gram0_run0 : Option (Grid 12) := box13229_10_gram0_run0Rows.map Grid.ofRows
private theorem box13229_10_gram0_run0_eq : (box13229_10_start.bind (run row13229Orientation.signs 11 0x42962130321092a6a29692a6a29661a4b694a0832130)) = box13229_10_gram0_run0 := by decide +kernel

private theorem box13229_10_gram0_run : box13229_10_start.bind (run row13229Orientation.signs 11 0x42962130321092a6a29692a6a29661a4b694a0832130) = box13229_10_gram0_run0 :=
  box13229_10_gram0_run0_eq

private def box13229_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram0_run0 0 0 3 10 (-114179307592387) false).map Grid.toRows)
private def box13229_10_gram0_left : Option (Grid 12) := box13229_10_gram0_leftRows.map Grid.ofRows
private theorem box13229_10_gram0_left_eq : splitChild? row13229Orientation.signs box13229_10_gram0_run0 0 0 3 10 (-114179307592387) false = box13229_10_gram0_left := by decide +kernel

private def box13229_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram0_run0 0 0 3 10 (-114179307592387) true).map Grid.toRows)
private def box13229_10_gram0_right : Option (Grid 12) := box13229_10_gram0_rightRows.map Grid.ofRows
private theorem box13229_10_gram0_right_eq : splitChild? row13229Orientation.signs box13229_10_gram0_run0 0 0 3 10 (-114179307592387) true = box13229_10_gram0_right := by decide +kernel

private def box13229_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1))).map Grid.toRows)
private def box13229_10_gram1_run0 : Option (Grid 12) := box13229_10_gram1_run0Rows.map Grid.ofRows
private theorem box13229_10_gram1_run0_eq : (box13229_10_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1)) = box13229_10_gram1_run0 := by decide +kernel

private theorem box13229_10_gram1_run : box13229_10_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1) = box13229_10_gram1_run0 :=
  box13229_10_gram1_run0_eq

private def box13229_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram1_run0 0 0 3 4 (79033089006351) false).map Grid.toRows)
private def box13229_10_gram1_left : Option (Grid 12) := box13229_10_gram1_leftRows.map Grid.ofRows
private theorem box13229_10_gram1_left_eq : splitChild? row13229Orientation.signs box13229_10_gram1_run0 0 0 3 4 (79033089006351) false = box13229_10_gram1_left := by decide +kernel

private def box13229_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram1_run0 0 0 3 4 (79033089006351) true).map Grid.toRows)
private def box13229_10_gram1_right : Option (Grid 12) := box13229_10_gram1_rightRows.map Grid.ofRows
private theorem box13229_10_gram1_right_eq : splitChild? row13229Orientation.signs box13229_10_gram1_run0 0 0 3 4 (79033089006351) true = box13229_10_gram1_right := by decide +kernel

private def box13229_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram1_left.bind (run row13229Orientation.signs 3 0x63a4a3946394))).map Grid.toRows)
private def box13229_10_gram2_run0 : Option (Grid 12) := box13229_10_gram2_run0Rows.map Grid.ofRows
private theorem box13229_10_gram2_run0_eq : (box13229_10_gram1_left.bind (run row13229Orientation.signs 3 0x63a4a3946394)) = box13229_10_gram2_run0 := by decide +kernel

private theorem box13229_10_gram2_run : box13229_10_gram1_left.bind (run row13229Orientation.signs 3 0x63a4a3946394) = box13229_10_gram2_run0 :=
  box13229_10_gram2_run0_eq

private def box13229_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram2_run0 0 0 3 10 (-141724926794713) false).map Grid.toRows)
private def box13229_10_gram2_left : Option (Grid 12) := box13229_10_gram2_leftRows.map Grid.ofRows
private theorem box13229_10_gram2_left_eq : splitChild? row13229Orientation.signs box13229_10_gram2_run0 0 0 3 10 (-141724926794713) false = box13229_10_gram2_left := by decide +kernel

private def box13229_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram2_run0 0 0 3 10 (-141724926794713) true).map Grid.toRows)
private def box13229_10_gram2_right : Option (Grid 12) := box13229_10_gram2_rightRows.map Grid.ofRows
private theorem box13229_10_gram2_right_eq : splitChild? row13229Orientation.signs box13229_10_gram2_run0 0 0 3 10 (-141724926794713) true = box13229_10_gram2_right := by decide +kernel

private def box13229_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram2_left.bind (run row13229Orientation.signs 22 0x53a89164a8b36130b3a760a3ba73a0318031a13063a990a8b3a793a463a484a391a381a3a083ba43a543a031))).map Grid.toRows)
private def box13229_10_gram3_run0 : Option (Grid 12) := box13229_10_gram3_run0Rows.map Grid.ofRows
private theorem box13229_10_gram3_run0_eq : (box13229_10_gram2_left.bind (run row13229Orientation.signs 22 0x53a89164a8b36130b3a760a3ba73a0318031a13063a990a8b3a793a463a484a391a381a3a083ba43a543a031)) = box13229_10_gram3_run0 := by decide +kernel

private theorem box13229_10_gram3_run : box13229_10_gram2_left.bind (run row13229Orientation.signs 22 0x53a89164a8b36130b3a760a3ba73a0318031a13063a990a8b3a793a463a484a391a381a3a083ba43a543a031) = box13229_10_gram3_run0 :=
  box13229_10_gram3_run0_eq

private def box13229_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram3_run0 0 0 3 4 (51719403935300) false).map Grid.toRows)
private def box13229_10_gram3_left : Option (Grid 12) := box13229_10_gram3_leftRows.map Grid.ofRows
private theorem box13229_10_gram3_left_eq : splitChild? row13229Orientation.signs box13229_10_gram3_run0 0 0 3 4 (51719403935300) false = box13229_10_gram3_left := by decide +kernel

private def box13229_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram3_run0 0 0 3 4 (51719403935300) true).map Grid.toRows)
private def box13229_10_gram3_right : Option (Grid 12) := box13229_10_gram3_rightRows.map Grid.ofRows
private theorem box13229_10_gram3_right_eq : splitChild? row13229Orientation.signs box13229_10_gram3_run0 0 0 3 4 (51719403935300) true = box13229_10_gram3_right := by decide +kernel

private def box13229_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram3_left.bind (run row13229Orientation.signs 32 0x312032b921a892a6a29682a5a8b392b33290a5b792a690a6a296a194ba6475b392b360a3b943b64391439043a03132a0a26053a860a853b7b3a793a463a48694a394639484b3a5434031))).map Grid.toRows)
private def box13229_10_gram4_run0 : Option (Grid 12) := box13229_10_gram4_run0Rows.map Grid.ofRows
private theorem box13229_10_gram4_run0_eq : (box13229_10_gram3_left.bind (run row13229Orientation.signs 32 0x312032b921a892a6a29682a5a8b392b33290a5b792a690a6a296a194ba6475b392b360a3b943b64391439043a03132a0a26053a860a853b7b3a793a463a48694a394639484b3a5434031)) = box13229_10_gram4_run0 := by decide +kernel

private def box13229_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram4_run0.bind (run row13229Orientation.signs 5 0x312032b921a892a6a296))).map Grid.toRows)
private def box13229_10_gram4_run32 : Option (Grid 12) := box13229_10_gram4_run32Rows.map Grid.ofRows
private theorem box13229_10_gram4_run32_eq : (box13229_10_gram4_run0.bind (run row13229Orientation.signs 5 0x312032b921a892a6a296)) = box13229_10_gram4_run32 := by decide +kernel

private theorem box13229_10_gram4_run : box13229_10_gram3_left.bind (run row13229Orientation.signs 37 0x312032b921a892a6a29682a5a8b392b33290a5b792a690a6a296a194ba6475b392b360a3b943b64391439043a03132a0a26053a860a853b7b3a793a463a48694a394639484b3a5434031) = box13229_10_gram4_run32 :=
  run_from_eq row13229Orientation.signs 32 5 0x312032b921a892a6a29682a5a8b392b33290a5b792a690a6a296a194ba6475b392b360a3b943b64391439043a03132a0a26053a860a853b7b3a793a463a48694a394639484b3a5434031 box13229_10_gram4_run0_eq (box13229_10_gram4_run32_eq)

def box13229_10_gram4 : Tree 12 := .close 37 0x312032b921a892a6a29682a5a8b392b33290a5b792a690a6a296a194ba6475b392b360a3b943b64391439043a03132a0a26053a860a853b7b3a793a463a48694a394639484b3a5434031
private theorem box13229_10_gram4_checked : box13229_10_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box13229_10_gram4_run (by decide +kernel)

private def box13229_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341))).map Grid.toRows)
private def box13229_10_gram5_run0 : Option (Grid 12) := box13229_10_gram5_run0Rows.map Grid.ofRows
private theorem box13229_10_gram5_run0_eq : (box13229_10_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341)) = box13229_10_gram5_run0 := by decide +kernel

private theorem box13229_10_gram5_run : box13229_10_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341) = box13229_10_gram5_run0 :=
  box13229_10_gram5_run0_eq

def box13229_10_gram5 : Tree 12 := .close 2 0xa9439341
private theorem box13229_10_gram5_checked : box13229_10_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram5_run (by decide +kernel)

def box13229_10_gram3 : Tree 12 := .split 22 0x53a89164a8b36130b3a760a3ba73a0318031a13063a990a8b3a793a463a484a391a381a3a083ba43a543a031 3 4 (51719403935300) box13229_10_gram4 box13229_10_gram5
private theorem box13229_10_gram3_checked : box13229_10_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram3_run box13229_10_gram3_left_eq box13229_10_gram3_right_eq box13229_10_gram4_checked box13229_10_gram5_checked

private def box13229_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram2_right.bind (run row13229Orientation.signs 2 0x60a3a031))).map Grid.toRows)
private def box13229_10_gram6_run0 : Option (Grid 12) := box13229_10_gram6_run0Rows.map Grid.ofRows
private theorem box13229_10_gram6_run0_eq : (box13229_10_gram2_right.bind (run row13229Orientation.signs 2 0x60a3a031)) = box13229_10_gram6_run0 := by decide +kernel

private theorem box13229_10_gram6_run : box13229_10_gram2_right.bind (run row13229Orientation.signs 2 0x60a3a031) = box13229_10_gram6_run0 :=
  box13229_10_gram6_run0_eq

private def box13229_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram6_run0 0 0 3 4 (51719403935300) false).map Grid.toRows)
private def box13229_10_gram6_left : Option (Grid 12) := box13229_10_gram6_leftRows.map Grid.ofRows
private theorem box13229_10_gram6_left_eq : splitChild? row13229Orientation.signs box13229_10_gram6_run0 0 0 3 4 (51719403935300) false = box13229_10_gram6_left := by decide +kernel

private def box13229_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram6_run0 0 0 3 4 (51719403935300) true).map Grid.toRows)
private def box13229_10_gram6_right : Option (Grid 12) := box13229_10_gram6_rightRows.map Grid.ofRows
private theorem box13229_10_gram6_right_eq : splitChild? row13229Orientation.signs box13229_10_gram6_run0 0 0 3 4 (51719403935300) true = box13229_10_gram6_right := by decide +kernel

private def box13229_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram6_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_10_gram7_run0 : Option (Grid 12) := box13229_10_gram7_run0Rows.map Grid.ofRows
private theorem box13229_10_gram7_run0_eq : (box13229_10_gram6_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_10_gram7_run0 := by decide +kernel

private theorem box13229_10_gram7_run : box13229_10_gram6_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_10_gram7_run0 :=
  box13229_10_gram7_run0_eq

private def box13229_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram7_run0 0 0 3 10 (-127952117193550) false).map Grid.toRows)
private def box13229_10_gram7_left : Option (Grid 12) := box13229_10_gram7_leftRows.map Grid.ofRows
private theorem box13229_10_gram7_left_eq : splitChild? row13229Orientation.signs box13229_10_gram7_run0 0 0 3 10 (-127952117193550) false = box13229_10_gram7_left := by decide +kernel

private def box13229_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram7_run0 0 0 3 10 (-127952117193550) true).map Grid.toRows)
private def box13229_10_gram7_right : Option (Grid 12) := box13229_10_gram7_rightRows.map Grid.ofRows
private theorem box13229_10_gram7_right_eq : splitChild? row13229Orientation.signs box13229_10_gram7_run0 0 0 3 10 (-127952117193550) true = box13229_10_gram7_right := by decide +kernel

private def box13229_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram7_left.bind (run row13229Orientation.signs 13 0x42b5b2632130b293b943b64332a0b3a793a463a4a083ba43a031))).map Grid.toRows)
private def box13229_10_gram8_run0 : Option (Grid 12) := box13229_10_gram8_run0Rows.map Grid.ofRows
private theorem box13229_10_gram8_run0_eq : (box13229_10_gram7_left.bind (run row13229Orientation.signs 13 0x42b5b2632130b293b943b64332a0b3a793a463a4a083ba43a031)) = box13229_10_gram8_run0 := by decide +kernel

private theorem box13229_10_gram8_run : box13229_10_gram7_left.bind (run row13229Orientation.signs 13 0x42b5b2632130b293b943b64332a0b3a793a463a4a083ba43a031) = box13229_10_gram8_run0 :=
  box13229_10_gram8_run0_eq

private def box13229_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram8_run0 0 0 3 4 (38062561399775) false).map Grid.toRows)
private def box13229_10_gram8_left : Option (Grid 12) := box13229_10_gram8_leftRows.map Grid.ofRows
private theorem box13229_10_gram8_left_eq : splitChild? row13229Orientation.signs box13229_10_gram8_run0 0 0 3 4 (38062561399775) false = box13229_10_gram8_left := by decide +kernel

private def box13229_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram8_run0 0 0 3 4 (38062561399775) true).map Grid.toRows)
private def box13229_10_gram8_right : Option (Grid 12) := box13229_10_gram8_rightRows.map Grid.ofRows
private theorem box13229_10_gram8_right_eq : splitChild? row13229Orientation.signs box13229_10_gram8_run0 0 0 3 4 (38062561399775) true = box13229_10_gram8_right := by decide +kernel

private def box13229_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram8_left.bind (run row13229Orientation.signs 14 0x324142302130432032b4b2634263b643634032404210426360434031))).map Grid.toRows)
private def box13229_10_gram9_run0 : Option (Grid 12) := box13229_10_gram9_run0Rows.map Grid.ofRows
private theorem box13229_10_gram9_run0_eq : (box13229_10_gram8_left.bind (run row13229Orientation.signs 14 0x324142302130432032b4b2634263b643634032404210426360434031)) = box13229_10_gram9_run0 := by decide +kernel

private theorem box13229_10_gram9_run : box13229_10_gram8_left.bind (run row13229Orientation.signs 14 0x324142302130432032b4b2634263b643634032404210426360434031) = box13229_10_gram9_run0 :=
  box13229_10_gram9_run0_eq

def box13229_10_gram9 : Tree 12 := .close 14 0x324142302130432032b4b2634263b643634032404210426360434031
private theorem box13229_10_gram9_checked : box13229_10_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_10_gram9_run (by decide +kernel)

private def box13229_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031))).map Grid.toRows)
private def box13229_10_gram10_run0 : Option (Grid 12) := box13229_10_gram10_run0Rows.map Grid.ofRows
private theorem box13229_10_gram10_run0_eq : (box13229_10_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031)) = box13229_10_gram10_run0 := by decide +kernel

private theorem box13229_10_gram10_run : box13229_10_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031) = box13229_10_gram10_run0 :=
  box13229_10_gram10_run0_eq

def box13229_10_gram10 : Tree 12 := .close 3 0x643060434031
private theorem box13229_10_gram10_checked : box13229_10_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram10_run (by decide +kernel)

def box13229_10_gram8 : Tree 12 := .split 13 0x42b5b2632130b293b943b64332a0b3a793a463a4a083ba43a031 3 4 (38062561399775) box13229_10_gram9 box13229_10_gram10
private theorem box13229_10_gram8_checked : box13229_10_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram8_run box13229_10_gram8_left_eq box13229_10_gram8_right_eq box13229_10_gram9_checked box13229_10_gram10_checked

private theorem box13229_10_gram11_run : box13229_10_gram7_right.bind (run row13229Orientation.signs 0 0x0) = box13229_10_gram7_right :=
  run_from_zero row13229Orientation.signs 0 box13229_10_gram7_right

private def box13229_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram7_right 0 0 3 4 (38062561399775) false).map Grid.toRows)
private def box13229_10_gram11_left : Option (Grid 12) := box13229_10_gram11_leftRows.map Grid.ofRows
private theorem box13229_10_gram11_left_eq : splitChild? row13229Orientation.signs box13229_10_gram7_right 0 0 3 4 (38062561399775) false = box13229_10_gram11_left := by decide +kernel

private def box13229_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram7_right 0 0 3 4 (38062561399775) true).map Grid.toRows)
private def box13229_10_gram11_right : Option (Grid 12) := box13229_10_gram11_rightRows.map Grid.ofRows
private theorem box13229_10_gram11_right_eq : splitChild? row13229Orientation.signs box13229_10_gram7_right 0 0 3 4 (38062561399775) true = box13229_10_gram11_right := by decide +kernel

private def box13229_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram11_left.bind (run row13229Orientation.signs 25 0x206442b36043324140314021214021306320432032b442b34263b2433240b3a74263ba43604332a0b3a763a4ba43a0434031))).map Grid.toRows)
private def box13229_10_gram12_run0 : Option (Grid 12) := box13229_10_gram12_run0Rows.map Grid.ofRows
private theorem box13229_10_gram12_run0_eq : (box13229_10_gram11_left.bind (run row13229Orientation.signs 25 0x206442b36043324140314021214021306320432032b442b34263b2433240b3a74263ba43604332a0b3a763a4ba43a0434031)) = box13229_10_gram12_run0 := by decide +kernel

private theorem box13229_10_gram12_run : box13229_10_gram11_left.bind (run row13229Orientation.signs 25 0x206442b36043324140314021214021306320432032b442b34263b2433240b3a74263ba43604332a0b3a763a4ba43a0434031) = box13229_10_gram12_run0 :=
  box13229_10_gram12_run0_eq

def box13229_10_gram12 : Tree 12 := .close 25 0x206442b36043324140314021214021306320432032b442b34263b2433240b3a74263ba43604332a0b3a763a4ba43a0434031
private theorem box13229_10_gram12_checked : box13229_10_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box13229_10_gram12_run (by decide +kernel)

private def box13229_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box13229_10_gram13_run0 : Option (Grid 12) := box13229_10_gram13_run0Rows.map Grid.ofRows
private theorem box13229_10_gram13_run0_eq : (box13229_10_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031)) = box13229_10_gram13_run0 := by decide +kernel

private theorem box13229_10_gram13_run : box13229_10_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031) = box13229_10_gram13_run0 :=
  box13229_10_gram13_run0_eq

def box13229_10_gram13 : Tree 12 := .close 4 0x643063a460434031
private theorem box13229_10_gram13_checked : box13229_10_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram13_run (by decide +kernel)

def box13229_10_gram11 : Tree 12 := .split 0 0x0 3 4 (38062561399775) box13229_10_gram12 box13229_10_gram13
private theorem box13229_10_gram11_checked : box13229_10_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box13229_10_gram11_run box13229_10_gram11_left_eq box13229_10_gram11_right_eq box13229_10_gram12_checked box13229_10_gram13_checked

def box13229_10_gram7 : Tree 12 := .split 1 0x6394 3 10 (-127952117193550) box13229_10_gram8 box13229_10_gram11
private theorem box13229_10_gram7_checked : box13229_10_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram7_run box13229_10_gram7_left_eq box13229_10_gram7_right_eq box13229_10_gram8_checked box13229_10_gram11_checked

private def box13229_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram6_right.bind (run row13229Orientation.signs 5 0x6043634063a460434031))).map Grid.toRows)
private def box13229_10_gram14_run0 : Option (Grid 12) := box13229_10_gram14_run0Rows.map Grid.ofRows
private theorem box13229_10_gram14_run0_eq : (box13229_10_gram6_right.bind (run row13229Orientation.signs 5 0x6043634063a460434031)) = box13229_10_gram14_run0 := by decide +kernel

private theorem box13229_10_gram14_run : box13229_10_gram6_right.bind (run row13229Orientation.signs 5 0x6043634063a460434031) = box13229_10_gram14_run0 :=
  box13229_10_gram14_run0_eq

def box13229_10_gram14 : Tree 12 := .close 5 0x6043634063a460434031
private theorem box13229_10_gram14_checked : box13229_10_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram14_run (by decide +kernel)

def box13229_10_gram6 : Tree 12 := .split 2 0x60a3a031 3 4 (51719403935300) box13229_10_gram7 box13229_10_gram14
private theorem box13229_10_gram6_checked : box13229_10_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box13229_10_gram6_run box13229_10_gram6_left_eq box13229_10_gram6_right_eq box13229_10_gram7_checked box13229_10_gram14_checked

def box13229_10_gram2 : Tree 12 := .split 3 0x63a4a3946394 3 10 (-141724926794713) box13229_10_gram3 box13229_10_gram6
private theorem box13229_10_gram2_checked : box13229_10_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram2_run box13229_10_gram2_left_eq box13229_10_gram2_right_eq box13229_10_gram3_checked box13229_10_gram6_checked

private def box13229_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031))).map Grid.toRows)
private def box13229_10_gram15_run0 : Option (Grid 12) := box13229_10_gram15_run0Rows.map Grid.ofRows
private theorem box13229_10_gram15_run0_eq : (box13229_10_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031)) = box13229_10_gram15_run0 := by decide +kernel

private theorem box13229_10_gram15_run : box13229_10_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031) = box13229_10_gram15_run0 :=
  box13229_10_gram15_run0_eq

def box13229_10_gram15 : Tree 12 := .close 8 0x8063864084b9b9a463a484a3ba434031
private theorem box13229_10_gram15_checked : box13229_10_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram15_run (by decide +kernel)

def box13229_10_gram1 : Tree 12 := .split 5 0xb3a7a394a083ba4343a1 3 4 (79033089006351) box13229_10_gram2 box13229_10_gram15
private theorem box13229_10_gram1_checked : box13229_10_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram1_run box13229_10_gram1_left_eq box13229_10_gram1_right_eq box13229_10_gram2_checked box13229_10_gram15_checked

private theorem box13229_10_gram16_run : box13229_10_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_10_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_10_gram0_right

private def box13229_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram0_right 0 0 3 4 (106455922269873) false).map Grid.toRows)
private def box13229_10_gram16_left : Option (Grid 12) := box13229_10_gram16_leftRows.map Grid.ofRows
private theorem box13229_10_gram16_left_eq : splitChild? row13229Orientation.signs box13229_10_gram0_right 0 0 3 4 (106455922269873) false = box13229_10_gram16_left := by decide +kernel

private def box13229_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram0_right 0 0 3 4 (106455922269873) true).map Grid.toRows)
private def box13229_10_gram16_right : Option (Grid 12) := box13229_10_gram16_rightRows.map Grid.ofRows
private theorem box13229_10_gram16_right_eq : splitChild? row13229Orientation.signs box13229_10_gram0_right 0 0 3 4 (106455922269873) true = box13229_10_gram16_right := by decide +kernel

private def box13229_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram16_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_10_gram17_run0 : Option (Grid 12) := box13229_10_gram17_run0Rows.map Grid.ofRows
private theorem box13229_10_gram17_run0_eq : (box13229_10_gram16_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_10_gram17_run0 := by decide +kernel

private theorem box13229_10_gram17_run : box13229_10_gram16_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_10_gram17_run0 :=
  box13229_10_gram17_run0_eq

private def box13229_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram17_run0 0 0 3 10 (-69292513228319) false).map Grid.toRows)
private def box13229_10_gram17_left : Option (Grid 12) := box13229_10_gram17_leftRows.map Grid.ofRows
private theorem box13229_10_gram17_left_eq : splitChild? row13229Orientation.signs box13229_10_gram17_run0 0 0 3 10 (-69292513228319) false = box13229_10_gram17_left := by decide +kernel

private def box13229_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram17_run0 0 0 3 10 (-69292513228319) true).map Grid.toRows)
private def box13229_10_gram17_right : Option (Grid 12) := box13229_10_gram17_rightRows.map Grid.ofRows
private theorem box13229_10_gram17_right_eq : splitChild? row13229Orientation.signs box13229_10_gram17_run0 0 0 3 10 (-69292513228319) true = box13229_10_gram17_right := by decide +kernel

private def box13229_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram17_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_10_gram18_run0 : Option (Grid 12) := box13229_10_gram18_run0Rows.map Grid.ofRows
private theorem box13229_10_gram18_run0_eq : (box13229_10_gram17_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_10_gram18_run0 := by decide +kernel

private theorem box13229_10_gram18_run : box13229_10_gram17_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_10_gram18_run0 :=
  box13229_10_gram18_run0_eq

private def box13229_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram18_run0 0 0 3 4 (65430820567061) false).map Grid.toRows)
private def box13229_10_gram18_left : Option (Grid 12) := box13229_10_gram18_leftRows.map Grid.ofRows
private theorem box13229_10_gram18_left_eq : splitChild? row13229Orientation.signs box13229_10_gram18_run0 0 0 3 4 (65430820567061) false = box13229_10_gram18_left := by decide +kernel

private def box13229_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram18_run0 0 0 3 4 (65430820567061) true).map Grid.toRows)
private def box13229_10_gram18_right : Option (Grid 12) := box13229_10_gram18_rightRows.map Grid.ofRows
private theorem box13229_10_gram18_right_eq : splitChild? row13229Orientation.signs box13229_10_gram18_run0 0 0 3 4 (65430820567061) true = box13229_10_gram18_right := by decide +kernel

private def box13229_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram18_left.bind (run row13229Orientation.signs 2 0x63944031))).map Grid.toRows)
private def box13229_10_gram19_run0 : Option (Grid 12) := box13229_10_gram19_run0Rows.map Grid.ofRows
private theorem box13229_10_gram19_run0_eq : (box13229_10_gram18_left.bind (run row13229Orientation.signs 2 0x63944031)) = box13229_10_gram19_run0 := by decide +kernel

private theorem box13229_10_gram19_run : box13229_10_gram18_left.bind (run row13229Orientation.signs 2 0x63944031) = box13229_10_gram19_run0 :=
  box13229_10_gram19_run0_eq

private def box13229_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram19_run0 0 0 3 10 (-91735910410353) false).map Grid.toRows)
private def box13229_10_gram19_left : Option (Grid 12) := box13229_10_gram19_leftRows.map Grid.ofRows
private theorem box13229_10_gram19_left_eq : splitChild? row13229Orientation.signs box13229_10_gram19_run0 0 0 3 10 (-91735910410353) false = box13229_10_gram19_left := by decide +kernel

private def box13229_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram19_run0 0 0 3 10 (-91735910410353) true).map Grid.toRows)
private def box13229_10_gram19_right : Option (Grid 12) := box13229_10_gram19_rightRows.map Grid.ofRows
private theorem box13229_10_gram19_right_eq : splitChild? row13229Orientation.signs box13229_10_gram19_run0 0 0 3 10 (-91735910410353) true = box13229_10_gram19_right := by decide +kernel

private def box13229_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram19_left.bind (run row13229Orientation.signs 5 0x213032a0a03163a4a083))).map Grid.toRows)
private def box13229_10_gram20_run0 : Option (Grid 12) := box13229_10_gram20_run0Rows.map Grid.ofRows
private theorem box13229_10_gram20_run0_eq : (box13229_10_gram19_left.bind (run row13229Orientation.signs 5 0x213032a0a03163a4a083)) = box13229_10_gram20_run0 := by decide +kernel

private theorem box13229_10_gram20_run : box13229_10_gram19_left.bind (run row13229Orientation.signs 5 0x213032a0a03163a4a083) = box13229_10_gram20_run0 :=
  box13229_10_gram20_run0_eq

private def box13229_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram20_run0 0 0 3 4 (44918269715655) false).map Grid.toRows)
private def box13229_10_gram20_left : Option (Grid 12) := box13229_10_gram20_leftRows.map Grid.ofRows
private theorem box13229_10_gram20_left_eq : splitChild? row13229Orientation.signs box13229_10_gram20_run0 0 0 3 4 (44918269715655) false = box13229_10_gram20_left := by decide +kernel

private def box13229_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram20_run0 0 0 3 4 (44918269715655) true).map Grid.toRows)
private def box13229_10_gram20_right : Option (Grid 12) := box13229_10_gram20_rightRows.map Grid.ofRows
private theorem box13229_10_gram20_right_eq : splitChild? row13229Orientation.signs box13229_10_gram20_run0 0 0 3 4 (44918269715655) true = box13229_10_gram20_right := by decide +kernel

private def box13229_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram20_left.bind (run row13229Orientation.signs 4 0x76a363a4a0434031))).map Grid.toRows)
private def box13229_10_gram21_run0 : Option (Grid 12) := box13229_10_gram21_run0Rows.map Grid.ofRows
private theorem box13229_10_gram21_run0_eq : (box13229_10_gram20_left.bind (run row13229Orientation.signs 4 0x76a363a4a0434031)) = box13229_10_gram21_run0 := by decide +kernel

private theorem box13229_10_gram21_run : box13229_10_gram20_left.bind (run row13229Orientation.signs 4 0x76a363a4a0434031) = box13229_10_gram21_run0 :=
  box13229_10_gram21_run0_eq

private def box13229_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram21_run0 0 0 3 10 (-102957609001370) false).map Grid.toRows)
private def box13229_10_gram21_left : Option (Grid 12) := box13229_10_gram21_leftRows.map Grid.ofRows
private theorem box13229_10_gram21_left_eq : splitChild? row13229Orientation.signs box13229_10_gram21_run0 0 0 3 10 (-102957609001370) false = box13229_10_gram21_left := by decide +kernel

private def box13229_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram21_run0 0 0 3 10 (-102957609001370) true).map Grid.toRows)
private def box13229_10_gram21_right : Option (Grid 12) := box13229_10_gram21_rightRows.map Grid.ofRows
private theorem box13229_10_gram21_right_eq : splitChild? row13229Orientation.signs box13229_10_gram21_run0 0 0 3 10 (-102957609001370) true = box13229_10_gram21_right := by decide +kernel

private def box13229_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram21_left.bind (run row13229Orientation.signs 32 0xb64363b2b63232412130b3a732b4ba644263b643b243b6323210b3a7ba64b632214021303210b3a74263ba43b243214021303210b3a74263ba43214021303210426332402140213042633240426332a042b5b263a263b64332a0b3a763a4ba43a043))).map Grid.toRows)
private def box13229_10_gram22_run0 : Option (Grid 12) := box13229_10_gram22_run0Rows.map Grid.ofRows
private theorem box13229_10_gram22_run0_eq : (box13229_10_gram21_left.bind (run row13229Orientation.signs 32 0xb64363b2b63232412130b3a732b4ba644263b643b243b6323210b3a7ba64b632214021303210b3a74263ba43b243214021303210b3a74263ba43214021303210426332402140213042633240426332a042b5b263a263b64332a0b3a763a4ba43a043)) = box13229_10_gram22_run0 := by decide +kernel

private def box13229_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram22_run0.bind (run row13229Orientation.signs 17 0xb64363b2b63232412130b3a732b4ba644263b643b243b6323210b3a7ba64b6322140))).map Grid.toRows)
private def box13229_10_gram22_run32 : Option (Grid 12) := box13229_10_gram22_run32Rows.map Grid.ofRows
private theorem box13229_10_gram22_run32_eq : (box13229_10_gram22_run0.bind (run row13229Orientation.signs 17 0xb64363b2b63232412130b3a732b4ba644263b643b243b6323210b3a7ba64b6322140)) = box13229_10_gram22_run32 := by decide +kernel

private theorem box13229_10_gram22_run : box13229_10_gram21_left.bind (run row13229Orientation.signs 49 0xb64363b2b63232412130b3a732b4ba644263b643b243b6323210b3a7ba64b632214021303210b3a74263ba43b243214021303210b3a74263ba43214021303210426332402140213042633240426332a042b5b263a263b64332a0b3a763a4ba43a043) = box13229_10_gram22_run32 :=
  run_from_eq row13229Orientation.signs 32 17 0xb64363b2b63232412130b3a732b4ba644263b643b243b6323210b3a7ba64b632214021303210b3a74263ba43b243214021303210b3a74263ba43214021303210426332402140213042633240426332a042b5b263a263b64332a0b3a763a4ba43a043 box13229_10_gram22_run0_eq (box13229_10_gram22_run32_eq)

def box13229_10_gram22 : Tree 12 := .close 49 0xb64363b2b63232412130b3a732b4ba644263b643b243b6323210b3a7ba64b632214021303210b3a74263ba43b243214021303210b3a74263ba43214021303210426332402140213042633240426332a042b5b263a263b64332a0b3a763a4ba43a043
private theorem box13229_10_gram22_checked : box13229_10_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box13229_10_gram22_run (by decide +kernel)

private def box13229_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram21_right.bind (run row13229Orientation.signs 32 0x21b7b1a7b297b285b9a4b8a4ba649264b16472a371a321a3a263ba43b342b6326132823163212130321081a321a3a2634263b643b243632121303210a194916442632163613221303210b3a72163ba43324021402130b3a784a3849372634263ba439143614332a0b3a742a693a463a4a263ba43a043a03132a0))).map Grid.toRows)
private def box13229_10_gram23_run0 : Option (Grid 12) := box13229_10_gram23_run0Rows.map Grid.ofRows
private theorem box13229_10_gram23_run0_eq : (box13229_10_gram21_right.bind (run row13229Orientation.signs 32 0x21b7b1a7b297b285b9a4b8a4ba649264b16472a371a321a3a263ba43b342b6326132823163212130321081a321a3a2634263b643b243632121303210a194916442632163613221303210b3a72163ba43324021402130b3a784a3849372634263ba439143614332a0b3a742a693a463a4a263ba43a043a03132a0)) = box13229_10_gram23_run0 := by decide +kernel

private def box13229_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram23_run0.bind (run row13229Orientation.signs 29 0x21b7b1a7b297b285b9a4b8a4ba649264b16472a371a321a3a263ba43b342b6326132823163212130321081a321a3a2634263b643b24363212130))).map Grid.toRows)
private def box13229_10_gram23_run32 : Option (Grid 12) := box13229_10_gram23_run32Rows.map Grid.ofRows
private theorem box13229_10_gram23_run32_eq : (box13229_10_gram23_run0.bind (run row13229Orientation.signs 29 0x21b7b1a7b297b285b9a4b8a4ba649264b16472a371a321a3a263ba43b342b6326132823163212130321081a321a3a2634263b643b24363212130)) = box13229_10_gram23_run32 := by decide +kernel

private theorem box13229_10_gram23_run : box13229_10_gram21_right.bind (run row13229Orientation.signs 61 0x21b7b1a7b297b285b9a4b8a4ba649264b16472a371a321a3a263ba43b342b6326132823163212130321081a321a3a2634263b643b243632121303210a194916442632163613221303210b3a72163ba43324021402130b3a784a3849372634263ba439143614332a0b3a742a693a463a4a263ba43a043a03132a0) = box13229_10_gram23_run32 :=
  run_from_eq row13229Orientation.signs 32 29 0x21b7b1a7b297b285b9a4b8a4ba649264b16472a371a321a3a263ba43b342b6326132823163212130321081a321a3a2634263b643b243632121303210a194916442632163613221303210b3a72163ba43324021402130b3a784a3849372634263ba439143614332a0b3a742a693a463a4a263ba43a043a03132a0 box13229_10_gram23_run0_eq (box13229_10_gram23_run32_eq)

def box13229_10_gram23 : Tree 12 := .close 61 0x21b7b1a7b297b285b9a4b8a4ba649264b16472a371a321a3a263ba43b342b6326132823163212130321081a321a3a2634263b643b243632121303210a194916442632163613221303210b3a72163ba43324021402130b3a784a3849372634263ba439143614332a0b3a742a693a463a4a263ba43a043a03132a0
private theorem box13229_10_gram23_checked : box13229_10_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram23_run (by decide +kernel)

def box13229_10_gram21 : Tree 12 := .split 4 0x76a363a4a0434031 3 10 (-102957609001370) box13229_10_gram22 box13229_10_gram23
private theorem box13229_10_gram21_checked : box13229_10_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram21_run box13229_10_gram21_left_eq box13229_10_gram21_right_eq box13229_10_gram22_checked box13229_10_gram23_checked

private def box13229_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram20_right.bind (run row13229Orientation.signs 13 0x2064426340636043603232a06340a230421063a4a04360434031))).map Grid.toRows)
private def box13229_10_gram24_run0 : Option (Grid 12) := box13229_10_gram24_run0Rows.map Grid.ofRows
private theorem box13229_10_gram24_run0_eq : (box13229_10_gram20_right.bind (run row13229Orientation.signs 13 0x2064426340636043603232a06340a230421063a4a04360434031)) = box13229_10_gram24_run0 := by decide +kernel

private theorem box13229_10_gram24_run : box13229_10_gram20_right.bind (run row13229Orientation.signs 13 0x2064426340636043603232a06340a230421063a4a04360434031) = box13229_10_gram24_run0 :=
  box13229_10_gram24_run0_eq

def box13229_10_gram24 : Tree 12 := .close 13 0x2064426340636043603232a06340a230421063a4a04360434031
private theorem box13229_10_gram24_checked : box13229_10_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram24_run (by decide +kernel)

def box13229_10_gram20 : Tree 12 := .split 5 0x213032a0a03163a4a083 3 4 (44918269715655) box13229_10_gram21 box13229_10_gram24
private theorem box13229_10_gram20_checked : box13229_10_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram20_run box13229_10_gram20_left_eq box13229_10_gram20_right_eq box13229_10_gram21_checked box13229_10_gram24_checked

private def box13229_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram19_right.bind (run row13229Orientation.signs 32 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a26121306120321021a3603221303210a29621a32130321092a6a29621a32130321092a6a29621a3324042a992a6a2964296213092a69143604332a0a23093a463a4a031))).map Grid.toRows)
private def box13229_10_gram25_run0 : Option (Grid 12) := box13229_10_gram25_run0Rows.map Grid.ofRows
private theorem box13229_10_gram25_run0_eq : (box13229_10_gram19_right.bind (run row13229Orientation.signs 32 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a26121306120321021a3603221303210a29621a32130321092a6a29621a32130321092a6a29621a3324042a992a6a2964296213092a69143604332a0a23093a463a4a031)) = box13229_10_gram25_run0 := by decide +kernel

private def box13229_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram25_run0.bind (run row13229Orientation.signs 32 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a2612130))).map Grid.toRows)
private def box13229_10_gram25_run32 : Option (Grid 12) := box13229_10_gram25_run32Rows.map Grid.ofRows
private theorem box13229_10_gram25_run32_eq : (box13229_10_gram25_run0.bind (run row13229Orientation.signs 32 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a2612130)) = box13229_10_gram25_run32 := by decide +kernel

private def box13229_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram25_run32.bind (run row13229Orientation.signs 4 0x32a621a3a261a231))).map Grid.toRows)
private def box13229_10_gram25_run64 : Option (Grid 12) := box13229_10_gram25_run64Rows.map Grid.ofRows
private theorem box13229_10_gram25_run64_eq : (box13229_10_gram25_run32.bind (run row13229Orientation.signs 4 0x32a621a3a261a231)) = box13229_10_gram25_run64 := by decide +kernel

private theorem box13229_10_gram25_run : box13229_10_gram19_right.bind (run row13229Orientation.signs 68 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a26121306120321021a3603221303210a29621a32130321092a6a29621a32130321092a6a29621a3324042a992a6a2964296213092a69143604332a0a23093a463a4a031) = box13229_10_gram25_run64 :=
  run_from_eq row13229Orientation.signs 32 36 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a26121306120321021a3603221303210a29621a32130321092a6a29621a32130321092a6a29621a3324042a992a6a2964296213092a69143604332a0a23093a463a4a031 box13229_10_gram25_run0_eq (run_from_eq row13229Orientation.signs 32 4 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a2612130 box13229_10_gram25_run32_eq (box13229_10_gram25_run64_eq))

private def box13229_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram25_run64 0 0 3 4 (44918269715655) false).map Grid.toRows)
private def box13229_10_gram25_left : Option (Grid 12) := box13229_10_gram25_leftRows.map Grid.ofRows
private theorem box13229_10_gram25_left_eq : splitChild? row13229Orientation.signs box13229_10_gram25_run64 0 0 3 4 (44918269715655) false = box13229_10_gram25_left := by decide +kernel

private def box13229_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram25_run64 0 0 3 4 (44918269715655) true).map Grid.toRows)
private def box13229_10_gram25_right : Option (Grid 12) := box13229_10_gram25_rightRows.map Grid.ofRows
private theorem box13229_10_gram25_right_eq : splitChild? row13229Orientation.signs box13229_10_gram25_run64 0 0 3 4 (44918269715655) true = box13229_10_gram25_right := by decide +kernel

private def box13229_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram25_left.bind (run row13229Orientation.signs 1 0x3120))).map Grid.toRows)
private def box13229_10_gram26_run0 : Option (Grid 12) := box13229_10_gram26_run0Rows.map Grid.ofRows
private theorem box13229_10_gram26_run0_eq : (box13229_10_gram25_left.bind (run row13229Orientation.signs 1 0x3120)) = box13229_10_gram26_run0 := by decide +kernel

private theorem box13229_10_gram26_run : box13229_10_gram25_left.bind (run row13229Orientation.signs 1 0x3120) = box13229_10_gram26_run0 :=
  box13229_10_gram26_run0_eq

def box13229_10_gram26 : Tree 12 := .close 1 0x3120
private theorem box13229_10_gram26_checked : box13229_10_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box13229_10_gram26_run (by decide +kernel)

private def box13229_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram25_right.bind (run row13229Orientation.signs 1 0x3120))).map Grid.toRows)
private def box13229_10_gram27_run0 : Option (Grid 12) := box13229_10_gram27_run0Rows.map Grid.ofRows
private theorem box13229_10_gram27_run0_eq : (box13229_10_gram25_right.bind (run row13229Orientation.signs 1 0x3120)) = box13229_10_gram27_run0 := by decide +kernel

private theorem box13229_10_gram27_run : box13229_10_gram25_right.bind (run row13229Orientation.signs 1 0x3120) = box13229_10_gram27_run0 :=
  box13229_10_gram27_run0_eq

def box13229_10_gram27 : Tree 12 := .close 1 0x3120
private theorem box13229_10_gram27_checked : box13229_10_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram27_run (by decide +kernel)

def box13229_10_gram25 : Tree 12 := .split 68 0x32a621a3a261a23163212130321021a36132a261a231213061203210a1946194916421a391326032a261603121306120321092a621a3a261a23121306120321021a36032a26121306120321021a3603221303210a29621a32130321092a6a29621a32130321092a6a29621a3324042a992a6a2964296213092a69143604332a0a23093a463a4a031 3 4 (44918269715655) box13229_10_gram26 box13229_10_gram27
private theorem box13229_10_gram25_checked : box13229_10_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box13229_10_gram25_run box13229_10_gram25_left_eq box13229_10_gram25_right_eq box13229_10_gram26_checked box13229_10_gram27_checked

def box13229_10_gram19 : Tree 12 := .split 2 0x63944031 3 10 (-91735910410353) box13229_10_gram20 box13229_10_gram25
private theorem box13229_10_gram19_checked : box13229_10_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram19_run box13229_10_gram19_left_eq box13229_10_gram19_right_eq box13229_10_gram20_checked box13229_10_gram25_checked

private def box13229_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram18_right.bind (run row13229Orientation.signs 3 0x63a4a0414031))).map Grid.toRows)
private def box13229_10_gram28_run0 : Option (Grid 12) := box13229_10_gram28_run0Rows.map Grid.ofRows
private theorem box13229_10_gram28_run0_eq : (box13229_10_gram18_right.bind (run row13229Orientation.signs 3 0x63a4a0414031)) = box13229_10_gram28_run0 := by decide +kernel

private theorem box13229_10_gram28_run : box13229_10_gram18_right.bind (run row13229Orientation.signs 3 0x63a4a0414031) = box13229_10_gram28_run0 :=
  box13229_10_gram28_run0_eq

private def box13229_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram28_run0 0 0 3 10 (-91735910410353) false).map Grid.toRows)
private def box13229_10_gram28_left : Option (Grid 12) := box13229_10_gram28_leftRows.map Grid.ofRows
private theorem box13229_10_gram28_left_eq : splitChild? row13229Orientation.signs box13229_10_gram28_run0 0 0 3 10 (-91735910410353) false = box13229_10_gram28_left := by decide +kernel

private def box13229_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram28_run0 0 0 3 10 (-91735910410353) true).map Grid.toRows)
private def box13229_10_gram28_right : Option (Grid 12) := box13229_10_gram28_rightRows.map Grid.ofRows
private theorem box13229_10_gram28_right_eq : splitChild? row13229Orientation.signs box13229_10_gram28_run0 0 0 3 10 (-91735910410353) true = box13229_10_gram28_right := by decide +kernel

private def box13229_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram28_left.bind (run row13229Orientation.signs 13 0x60a3a06460a3a06460a3a06460a363b9b3a793a463a4ba43a031))).map Grid.toRows)
private def box13229_10_gram29_run0 : Option (Grid 12) := box13229_10_gram29_run0Rows.map Grid.ofRows
private theorem box13229_10_gram29_run0_eq : (box13229_10_gram28_left.bind (run row13229Orientation.signs 13 0x60a3a06460a3a06460a3a06460a363b9b3a793a463a4ba43a031)) = box13229_10_gram29_run0 := by decide +kernel

private theorem box13229_10_gram29_run : box13229_10_gram28_left.bind (run row13229Orientation.signs 13 0x60a3a06460a3a06460a3a06460a363b9b3a793a463a4ba43a031) = box13229_10_gram29_run0 :=
  box13229_10_gram29_run0_eq

private def box13229_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram29_run0 0 0 3 4 (85943371418467) false).map Grid.toRows)
private def box13229_10_gram29_left : Option (Grid 12) := box13229_10_gram29_leftRows.map Grid.ofRows
private theorem box13229_10_gram29_left_eq : splitChild? row13229Orientation.signs box13229_10_gram29_run0 0 0 3 4 (85943371418467) false = box13229_10_gram29_left := by decide +kernel

private def box13229_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_10_gram29_run0 0 0 3 4 (85943371418467) true).map Grid.toRows)
private def box13229_10_gram29_right : Option (Grid 12) := box13229_10_gram29_rightRows.map Grid.ofRows
private theorem box13229_10_gram29_right_eq : splitChild? row13229Orientation.signs box13229_10_gram29_run0 0 0 3 4 (85943371418467) true = box13229_10_gram29_right := by decide +kernel

private def box13229_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram29_left.bind (run row13229Orientation.signs 4 0x6340639460434031))).map Grid.toRows)
private def box13229_10_gram30_run0 : Option (Grid 12) := box13229_10_gram30_run0Rows.map Grid.ofRows
private theorem box13229_10_gram30_run0_eq : (box13229_10_gram29_left.bind (run row13229Orientation.signs 4 0x6340639460434031)) = box13229_10_gram30_run0 := by decide +kernel

private theorem box13229_10_gram30_run : box13229_10_gram29_left.bind (run row13229Orientation.signs 4 0x6340639460434031) = box13229_10_gram30_run0 :=
  box13229_10_gram30_run0_eq

def box13229_10_gram30 : Tree 12 := .close 4 0x6340639460434031
private theorem box13229_10_gram30_checked : box13229_10_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box13229_10_gram30_run (by decide +kernel)

private def box13229_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram29_right.bind (run row13229Orientation.signs 5 0xa3606340a06460434031))).map Grid.toRows)
private def box13229_10_gram31_run0 : Option (Grid 12) := box13229_10_gram31_run0Rows.map Grid.ofRows
private theorem box13229_10_gram31_run0_eq : (box13229_10_gram29_right.bind (run row13229Orientation.signs 5 0xa3606340a06460434031)) = box13229_10_gram31_run0 := by decide +kernel

private theorem box13229_10_gram31_run : box13229_10_gram29_right.bind (run row13229Orientation.signs 5 0xa3606340a06460434031) = box13229_10_gram31_run0 :=
  box13229_10_gram31_run0_eq

def box13229_10_gram31 : Tree 12 := .close 5 0xa3606340a06460434031
private theorem box13229_10_gram31_checked : box13229_10_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram31_run (by decide +kernel)

def box13229_10_gram29 : Tree 12 := .split 13 0x60a3a06460a3a06460a3a06460a363b9b3a793a463a4ba43a031 3 4 (85943371418467) box13229_10_gram30 box13229_10_gram31
private theorem box13229_10_gram29_checked : box13229_10_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram29_run box13229_10_gram29_left_eq box13229_10_gram29_right_eq box13229_10_gram30_checked box13229_10_gram31_checked

private def box13229_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram28_right.bind (run row13229Orientation.signs 17 0x30626342604242314031324021404320421042a9a2964296213092a632a0a230a031))).map Grid.toRows)
private def box13229_10_gram32_run0 : Option (Grid 12) := box13229_10_gram32_run0Rows.map Grid.ofRows
private theorem box13229_10_gram32_run0_eq : (box13229_10_gram28_right.bind (run row13229Orientation.signs 17 0x30626342604242314031324021404320421042a9a2964296213092a632a0a230a031)) = box13229_10_gram32_run0 := by decide +kernel

private theorem box13229_10_gram32_run : box13229_10_gram28_right.bind (run row13229Orientation.signs 17 0x30626342604242314031324021404320421042a9a2964296213092a632a0a230a031) = box13229_10_gram32_run0 :=
  box13229_10_gram32_run0_eq

def box13229_10_gram32 : Tree 12 := .close 17 0x30626342604242314031324021404320421042a9a2964296213092a632a0a230a031
private theorem box13229_10_gram32_checked : box13229_10_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram32_run (by decide +kernel)

def box13229_10_gram28 : Tree 12 := .split 3 0x63a4a0414031 3 10 (-91735910410353) box13229_10_gram29 box13229_10_gram32
private theorem box13229_10_gram28_checked : box13229_10_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box13229_10_gram28_run box13229_10_gram28_left_eq box13229_10_gram28_right_eq box13229_10_gram29_checked box13229_10_gram32_checked

def box13229_10_gram18 : Tree 12 := .split 1 0xa083 3 4 (65430820567061) box13229_10_gram19 box13229_10_gram28
private theorem box13229_10_gram18_checked : box13229_10_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram18_run box13229_10_gram18_left_eq box13229_10_gram18_right_eq box13229_10_gram19_checked box13229_10_gram28_checked

private def box13229_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram17_right.bind (run row13229Orientation.signs 21 0x312021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3))).map Grid.toRows)
private def box13229_10_gram33_run0 : Option (Grid 12) := box13229_10_gram33_run0Rows.map Grid.ofRows
private theorem box13229_10_gram33_run0_eq : (box13229_10_gram17_right.bind (run row13229Orientation.signs 21 0x312021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3)) = box13229_10_gram33_run0 := by decide +kernel

private theorem box13229_10_gram33_run : box13229_10_gram17_right.bind (run row13229Orientation.signs 21 0x312021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3) = box13229_10_gram33_run0 :=
  box13229_10_gram33_run0_eq

def box13229_10_gram33 : Tree 12 := .close 21 0x312021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3
private theorem box13229_10_gram33_checked : box13229_10_gram33.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram33_run (by decide +kernel)

def box13229_10_gram17 : Tree 12 := .split 1 0x4031 3 10 (-69292513228319) box13229_10_gram18 box13229_10_gram33
private theorem box13229_10_gram17_checked : box13229_10_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_10_gram17_run box13229_10_gram17_left_eq box13229_10_gram17_right_eq box13229_10_gram18_checked box13229_10_gram33_checked

private def box13229_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_10_gram16_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_10_gram34_run0 : Option (Grid 12) := box13229_10_gram34_run0Rows.map Grid.ofRows
private theorem box13229_10_gram34_run0_eq : (box13229_10_gram16_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_10_gram34_run0 := by decide +kernel

private theorem box13229_10_gram34_run : box13229_10_gram16_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_10_gram34_run0 :=
  box13229_10_gram34_run0_eq

def box13229_10_gram34 : Tree 12 := .close 1 0x3041
private theorem box13229_10_gram34_checked : box13229_10_gram34.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_10_gram34_run (by decide +kernel)

def box13229_10_gram16 : Tree 12 := .split 0 0x0 3 4 (106455922269873) box13229_10_gram17 box13229_10_gram34
private theorem box13229_10_gram16_checked : box13229_10_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_10_gram16_run box13229_10_gram16_left_eq box13229_10_gram16_right_eq box13229_10_gram17_checked box13229_10_gram34_checked

def box13229_10_gram0 : Tree 12 := .split 11 0x42962130321092a6a29692a6a29661a4b694a0832130 3 10 (-114179307592387) box13229_10_gram1 box13229_10_gram16
private theorem box13229_10_gram0_checked : box13229_10_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_10_start = true :=
  Tree.checkToFrom_split_eq box13229_10_gram0_run box13229_10_gram0_left_eq box13229_10_gram0_right_eq box13229_10_gram1_checked box13229_10_gram16_checked

def box13229_10 : CoherenceTree 12 := .box box13229_10_gram0

theorem box13229_10_checked : box13229_10.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13229_10_gram0)
    box13229_10_start_eq box13229_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
