module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13229_9_start : Option (Grid 12) := box13229_9_startRows.map Grid.ofRows
private theorem box13229_9_start_eq : (some (angleStart row13229Pattern row13229Cuts (207112806300908, 207482242207841))) = box13229_9_start := by decide +kernel

private def box13229_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_start.bind (run row13229Orientation.signs 15 0xa296321092a6a2962130321092a6a2962130321061a4b694a08321303210))).map Grid.toRows)
private def box13229_9_gram0_run0 : Option (Grid 12) := box13229_9_gram0_run0Rows.map Grid.ofRows
private theorem box13229_9_gram0_run0_eq : (box13229_9_start.bind (run row13229Orientation.signs 15 0xa296321092a6a2962130321092a6a2962130321061a4b694a08321303210)) = box13229_9_gram0_run0 := by decide +kernel

private theorem box13229_9_gram0_run : box13229_9_start.bind (run row13229Orientation.signs 15 0xa296321092a6a2962130321092a6a2962130321061a4b694a08321303210) = box13229_9_gram0_run0 :=
  box13229_9_gram0_run0_eq

private def box13229_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram0_run0 0 0 3 10 (-114554523230125) false).map Grid.toRows)
private def box13229_9_gram0_left : Option (Grid 12) := box13229_9_gram0_leftRows.map Grid.ofRows
private theorem box13229_9_gram0_left_eq : splitChild? row13229Orientation.signs box13229_9_gram0_run0 0 0 3 10 (-114554523230125) false = box13229_9_gram0_left := by decide +kernel

private def box13229_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram0_run0 0 0 3 10 (-114554523230125) true).map Grid.toRows)
private def box13229_9_gram0_right : Option (Grid 12) := box13229_9_gram0_rightRows.map Grid.ofRows
private theorem box13229_9_gram0_right_eq : splitChild? row13229Orientation.signs box13229_9_gram0_run0 0 0 3 10 (-114554523230125) true = box13229_9_gram0_right := by decide +kernel

private def box13229_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram0_left.bind (run row13229Orientation.signs 2 0xa08343a1))).map Grid.toRows)
private def box13229_9_gram1_run0 : Option (Grid 12) := box13229_9_gram1_run0Rows.map Grid.ofRows
private theorem box13229_9_gram1_run0_eq : (box13229_9_gram0_left.bind (run row13229Orientation.signs 2 0xa08343a1)) = box13229_9_gram1_run0 := by decide +kernel

private theorem box13229_9_gram1_run : box13229_9_gram0_left.bind (run row13229Orientation.signs 2 0xa08343a1) = box13229_9_gram1_run0 :=
  box13229_9_gram1_run0_eq

private def box13229_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram1_run0 0 0 3 4 (78495600936381) false).map Grid.toRows)
private def box13229_9_gram1_left : Option (Grid 12) := box13229_9_gram1_leftRows.map Grid.ofRows
private theorem box13229_9_gram1_left_eq : splitChild? row13229Orientation.signs box13229_9_gram1_run0 0 0 3 4 (78495600936381) false = box13229_9_gram1_left := by decide +kernel

private def box13229_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram1_run0 0 0 3 4 (78495600936381) true).map Grid.toRows)
private def box13229_9_gram1_right : Option (Grid 12) := box13229_9_gram1_rightRows.map Grid.ofRows
private theorem box13229_9_gram1_right_eq : splitChild? row13229Orientation.signs box13229_9_gram1_run0 0 0 3 4 (78495600936381) true = box13229_9_gram1_right := by decide +kernel

private def box13229_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram1_left.bind (run row13229Orientation.signs 3 0x63a4a3946394))).map Grid.toRows)
private def box13229_9_gram2_run0 : Option (Grid 12) := box13229_9_gram2_run0Rows.map Grid.ofRows
private theorem box13229_9_gram2_run0_eq : (box13229_9_gram1_left.bind (run row13229Orientation.signs 3 0x63a4a3946394)) = box13229_9_gram2_run0 := by decide +kernel

private theorem box13229_9_gram2_run : box13229_9_gram1_left.bind (run row13229Orientation.signs 3 0x63a4a3946394) = box13229_9_gram2_run0 :=
  box13229_9_gram2_run0_eq

private def box13229_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram2_run0 0 0 3 10 (-142674250341683) false).map Grid.toRows)
private def box13229_9_gram2_left : Option (Grid 12) := box13229_9_gram2_leftRows.map Grid.ofRows
private theorem box13229_9_gram2_left_eq : splitChild? row13229Orientation.signs box13229_9_gram2_run0 0 0 3 10 (-142674250341683) false = box13229_9_gram2_left := by decide +kernel

private def box13229_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram2_run0 0 0 3 10 (-142674250341683) true).map Grid.toRows)
private def box13229_9_gram2_right : Option (Grid 12) := box13229_9_gram2_rightRows.map Grid.ofRows
private theorem box13229_9_gram2_right_eq : splitChild? row13229Orientation.signs box13229_9_gram2_run0 0 0 3 10 (-142674250341683) true = box13229_9_gram2_right := by decide +kernel

private def box13229_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram2_left.bind (run row13229Orientation.signs 26 0x53a89083a543a031a13042b59164a8b3b293ba73a03132a0a130613063a953a8b3a760a393a463a484a391a3a083ba43a543a031))).map Grid.toRows)
private def box13229_9_gram3_run0 : Option (Grid 12) := box13229_9_gram3_run0Rows.map Grid.ofRows
private theorem box13229_9_gram3_run0_eq : (box13229_9_gram2_left.bind (run row13229Orientation.signs 26 0x53a89083a543a031a13042b59164a8b3b293ba73a03132a0a130613063a953a8b3a760a393a463a484a391a3a083ba43a543a031)) = box13229_9_gram3_run0 := by decide +kernel

private theorem box13229_9_gram3_run : box13229_9_gram2_left.bind (run row13229Orientation.signs 26 0x53a89083a543a031a13042b59164a8b3b293ba73a03132a0a130613063a953a8b3a760a393a463a484a391a3a083ba43a543a031) = box13229_9_gram3_run0 :=
  box13229_9_gram3_run0_eq

private def box13229_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram3_run0 0 0 3 4 (50906503899147) false).map Grid.toRows)
private def box13229_9_gram3_left : Option (Grid 12) := box13229_9_gram3_leftRows.map Grid.ofRows
private theorem box13229_9_gram3_left_eq : splitChild? row13229Orientation.signs box13229_9_gram3_run0 0 0 3 4 (50906503899147) false = box13229_9_gram3_left := by decide +kernel

private def box13229_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram3_run0 0 0 3 4 (50906503899147) true).map Grid.toRows)
private def box13229_9_gram3_right : Option (Grid 12) := box13229_9_gram3_rightRows.map Grid.ofRows
private theorem box13229_9_gram3_right_eq : splitChild? row13229Orientation.signs box13229_9_gram3_run0 0 0 3 4 (50906503899147) true = box13229_9_gram3_right := by decide +kernel

private def box13229_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram3_left.bind (run row13229Orientation.signs 32 0x321032b921a892a6a29682a5a2649264a8b392b342b381a3b293429332902130a5b792a690a6a296a194ba64916475b392b360a3b943b643a54391439043a03132a0613053a860a853b7b3a793a463a48694a394639484b3a5434031))).map Grid.toRows)
private def box13229_9_gram4_run0 : Option (Grid 12) := box13229_9_gram4_run0Rows.map Grid.ofRows
private theorem box13229_9_gram4_run0_eq : (box13229_9_gram3_left.bind (run row13229Orientation.signs 32 0x321032b921a892a6a29682a5a2649264a8b392b342b381a3b293429332902130a5b792a690a6a296a194ba64916475b392b360a3b943b643a54391439043a03132a0613053a860a853b7b3a793a463a48694a394639484b3a5434031)) = box13229_9_gram4_run0 := by decide +kernel

private def box13229_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram4_run0.bind (run row13229Orientation.signs 14 0x321032b921a892a6a29682a5a2649264a8b392b342b381a3b2934293))).map Grid.toRows)
private def box13229_9_gram4_run32 : Option (Grid 12) := box13229_9_gram4_run32Rows.map Grid.ofRows
private theorem box13229_9_gram4_run32_eq : (box13229_9_gram4_run0.bind (run row13229Orientation.signs 14 0x321032b921a892a6a29682a5a2649264a8b392b342b381a3b2934293)) = box13229_9_gram4_run32 := by decide +kernel

private theorem box13229_9_gram4_run : box13229_9_gram3_left.bind (run row13229Orientation.signs 46 0x321032b921a892a6a29682a5a2649264a8b392b342b381a3b293429332902130a5b792a690a6a296a194ba64916475b392b360a3b943b643a54391439043a03132a0613053a860a853b7b3a793a463a48694a394639484b3a5434031) = box13229_9_gram4_run32 :=
  run_from_eq row13229Orientation.signs 32 14 0x321032b921a892a6a29682a5a2649264a8b392b342b381a3b293429332902130a5b792a690a6a296a194ba64916475b392b360a3b943b643a54391439043a03132a0613053a860a853b7b3a793a463a48694a394639484b3a5434031 box13229_9_gram4_run0_eq (box13229_9_gram4_run32_eq)

def box13229_9_gram4 : Tree 12 := .close 46 0x321032b921a892a6a29682a5a2649264a8b392b342b381a3b293429332902130a5b792a690a6a296a194ba64916475b392b360a3b943b643a54391439043a03132a0613053a860a853b7b3a793a463a48694a394639484b3a5434031
private theorem box13229_9_gram4_checked : box13229_9_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13229_9_gram4_run (by decide +kernel)

private def box13229_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341))).map Grid.toRows)
private def box13229_9_gram5_run0 : Option (Grid 12) := box13229_9_gram5_run0Rows.map Grid.ofRows
private theorem box13229_9_gram5_run0_eq : (box13229_9_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341)) = box13229_9_gram5_run0 := by decide +kernel

private theorem box13229_9_gram5_run : box13229_9_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341) = box13229_9_gram5_run0 :=
  box13229_9_gram5_run0_eq

def box13229_9_gram5 : Tree 12 := .close 2 0xa9439341
private theorem box13229_9_gram5_checked : box13229_9_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram5_run (by decide +kernel)

def box13229_9_gram3 : Tree 12 := .split 26 0x53a89083a543a031a13042b59164a8b3b293ba73a03132a0a130613063a953a8b3a760a393a463a484a391a3a083ba43a543a031 3 4 (50906503899147) box13229_9_gram4 box13229_9_gram5
private theorem box13229_9_gram3_checked : box13229_9_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram3_run box13229_9_gram3_left_eq box13229_9_gram3_right_eq box13229_9_gram4_checked box13229_9_gram5_checked

private def box13229_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram2_right.bind (run row13229Orientation.signs 2 0x60a3a031))).map Grid.toRows)
private def box13229_9_gram6_run0 : Option (Grid 12) := box13229_9_gram6_run0Rows.map Grid.ofRows
private theorem box13229_9_gram6_run0_eq : (box13229_9_gram2_right.bind (run row13229Orientation.signs 2 0x60a3a031)) = box13229_9_gram6_run0 := by decide +kernel

private theorem box13229_9_gram6_run : box13229_9_gram2_right.bind (run row13229Orientation.signs 2 0x60a3a031) = box13229_9_gram6_run0 :=
  box13229_9_gram6_run0_eq

private def box13229_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram6_run0 0 0 3 4 (50906503899147) false).map Grid.toRows)
private def box13229_9_gram6_left : Option (Grid 12) := box13229_9_gram6_leftRows.map Grid.ofRows
private theorem box13229_9_gram6_left_eq : splitChild? row13229Orientation.signs box13229_9_gram6_run0 0 0 3 4 (50906503899147) false = box13229_9_gram6_left := by decide +kernel

private def box13229_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram6_run0 0 0 3 4 (50906503899147) true).map Grid.toRows)
private def box13229_9_gram6_right : Option (Grid 12) := box13229_9_gram6_rightRows.map Grid.ofRows
private theorem box13229_9_gram6_right_eq : splitChild? row13229Orientation.signs box13229_9_gram6_run0 0 0 3 4 (50906503899147) true = box13229_9_gram6_right := by decide +kernel

private theorem box13229_9_gram7_run : box13229_9_gram6_left.bind (run row13229Orientation.signs 0 0x0) = box13229_9_gram6_left :=
  run_from_zero row13229Orientation.signs 0 box13229_9_gram6_left

private def box13229_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram6_left 0 0 3 10 (-128614386785904) false).map Grid.toRows)
private def box13229_9_gram7_left : Option (Grid 12) := box13229_9_gram7_leftRows.map Grid.ofRows
private theorem box13229_9_gram7_left_eq : splitChild? row13229Orientation.signs box13229_9_gram6_left 0 0 3 10 (-128614386785904) false = box13229_9_gram7_left := by decide +kernel

private def box13229_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram6_left 0 0 3 10 (-128614386785904) true).map Grid.toRows)
private def box13229_9_gram7_right : Option (Grid 12) := box13229_9_gram7_rightRows.map Grid.ofRows
private theorem box13229_9_gram7_right_eq : splitChild? row13229Orientation.signs box13229_9_gram6_left 0 0 3 10 (-128614386785904) true = box13229_9_gram7_right := by decide +kernel

private def box13229_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43))).map Grid.toRows)
private def box13229_9_gram8_run0 : Option (Grid 12) := box13229_9_gram8_run0Rows.map Grid.ofRows
private theorem box13229_9_gram8_run0_eq : (box13229_9_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43)) = box13229_9_gram8_run0 := by decide +kernel

private theorem box13229_9_gram8_run : box13229_9_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43) = box13229_9_gram8_run0 :=
  box13229_9_gram8_run0_eq

private def box13229_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram8_run0 0 0 3 4 (37111955380530) false).map Grid.toRows)
private def box13229_9_gram8_left : Option (Grid 12) := box13229_9_gram8_leftRows.map Grid.ofRows
private theorem box13229_9_gram8_left_eq : splitChild? row13229Orientation.signs box13229_9_gram8_run0 0 0 3 4 (37111955380530) false = box13229_9_gram8_left := by decide +kernel

private def box13229_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram8_run0 0 0 3 4 (37111955380530) true).map Grid.toRows)
private def box13229_9_gram8_right : Option (Grid 12) := box13229_9_gram8_rightRows.map Grid.ofRows
private theorem box13229_9_gram8_right_eq : splitChild? row13229Orientation.signs box13229_9_gram8_run0 0 0 3 4 (37111955380530) true = box13229_9_gram8_right := by decide +kernel

private def box13229_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram8_left.bind (run row13229Orientation.signs 11 0x432032b4b2634263b64332606340421063a460434031))).map Grid.toRows)
private def box13229_9_gram9_run0 : Option (Grid 12) := box13229_9_gram9_run0Rows.map Grid.ofRows
private theorem box13229_9_gram9_run0_eq : (box13229_9_gram8_left.bind (run row13229Orientation.signs 11 0x432032b4b2634263b64332606340421063a460434031)) = box13229_9_gram9_run0 := by decide +kernel

private theorem box13229_9_gram9_run : box13229_9_gram8_left.bind (run row13229Orientation.signs 11 0x432032b4b2634263b64332606340421063a460434031) = box13229_9_gram9_run0 :=
  box13229_9_gram9_run0_eq

def box13229_9_gram9 : Tree 12 := .close 11 0x432032b4b2634263b64332606340421063a460434031
private theorem box13229_9_gram9_checked : box13229_9_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_9_gram9_run (by decide +kernel)

private def box13229_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031))).map Grid.toRows)
private def box13229_9_gram10_run0 : Option (Grid 12) := box13229_9_gram10_run0Rows.map Grid.ofRows
private theorem box13229_9_gram10_run0_eq : (box13229_9_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031)) = box13229_9_gram10_run0 := by decide +kernel

private theorem box13229_9_gram10_run : box13229_9_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031) = box13229_9_gram10_run0 :=
  box13229_9_gram10_run0_eq

def box13229_9_gram10 : Tree 12 := .close 3 0x643060434031
private theorem box13229_9_gram10_checked : box13229_9_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram10_run (by decide +kernel)

def box13229_9_gram8 : Tree 12 := .split 3 0xb3a763a4ba43 3 4 (37111955380530) box13229_9_gram9 box13229_9_gram10
private theorem box13229_9_gram8_checked : box13229_9_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram8_run box13229_9_gram8_left_eq box13229_9_gram8_right_eq box13229_9_gram9_checked box13229_9_gram10_checked

private theorem box13229_9_gram11_run : box13229_9_gram7_right.bind (run row13229Orientation.signs 0 0x0) = box13229_9_gram7_right :=
  run_from_zero row13229Orientation.signs 0 box13229_9_gram7_right

private def box13229_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram7_right 0 0 3 4 (37111955380530) false).map Grid.toRows)
private def box13229_9_gram11_left : Option (Grid 12) := box13229_9_gram11_leftRows.map Grid.ofRows
private theorem box13229_9_gram11_left_eq : splitChild? row13229Orientation.signs box13229_9_gram7_right 0 0 3 4 (37111955380530) false = box13229_9_gram11_left := by decide +kernel

private def box13229_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram7_right 0 0 3 4 (37111955380530) true).map Grid.toRows)
private def box13229_9_gram11_right : Option (Grid 12) := box13229_9_gram11_rightRows.map Grid.ofRows
private theorem box13229_9_gram11_right_eq : splitChild? row13229Orientation.signs box13229_9_gram7_right 0 0 3 4 (37111955380530) true = box13229_9_gram11_right := by decide +kernel

private def box13229_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram11_left.bind (run row13229Orientation.signs 14 0x432032b442b34263b2433240426332a04210b3a763a4ba43a0434031))).map Grid.toRows)
private def box13229_9_gram12_run0 : Option (Grid 12) := box13229_9_gram12_run0Rows.map Grid.ofRows
private theorem box13229_9_gram12_run0_eq : (box13229_9_gram11_left.bind (run row13229Orientation.signs 14 0x432032b442b34263b2433240426332a04210b3a763a4ba43a0434031)) = box13229_9_gram12_run0 := by decide +kernel

private theorem box13229_9_gram12_run : box13229_9_gram11_left.bind (run row13229Orientation.signs 14 0x432032b442b34263b2433240426332a04210b3a763a4ba43a0434031) = box13229_9_gram12_run0 :=
  box13229_9_gram12_run0_eq

def box13229_9_gram12 : Tree 12 := .close 14 0x432032b442b34263b2433240426332a04210b3a763a4ba43a0434031
private theorem box13229_9_gram12_checked : box13229_9_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box13229_9_gram12_run (by decide +kernel)

private def box13229_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box13229_9_gram13_run0 : Option (Grid 12) := box13229_9_gram13_run0Rows.map Grid.ofRows
private theorem box13229_9_gram13_run0_eq : (box13229_9_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031)) = box13229_9_gram13_run0 := by decide +kernel

private theorem box13229_9_gram13_run : box13229_9_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031) = box13229_9_gram13_run0 :=
  box13229_9_gram13_run0_eq

def box13229_9_gram13 : Tree 12 := .close 4 0x643063a460434031
private theorem box13229_9_gram13_checked : box13229_9_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram13_run (by decide +kernel)

def box13229_9_gram11 : Tree 12 := .split 0 0x0 3 4 (37111955380530) box13229_9_gram12 box13229_9_gram13
private theorem box13229_9_gram11_checked : box13229_9_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box13229_9_gram11_run box13229_9_gram11_left_eq box13229_9_gram11_right_eq box13229_9_gram12_checked box13229_9_gram13_checked

def box13229_9_gram7 : Tree 12 := .split 0 0x0 3 10 (-128614386785904) box13229_9_gram8 box13229_9_gram11
private theorem box13229_9_gram7_checked : box13229_9_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram7_run box13229_9_gram7_left_eq box13229_9_gram7_right_eq box13229_9_gram8_checked box13229_9_gram11_checked

private def box13229_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram6_right.bind (run row13229Orientation.signs 5 0x6043634063a460434031))).map Grid.toRows)
private def box13229_9_gram14_run0 : Option (Grid 12) := box13229_9_gram14_run0Rows.map Grid.ofRows
private theorem box13229_9_gram14_run0_eq : (box13229_9_gram6_right.bind (run row13229Orientation.signs 5 0x6043634063a460434031)) = box13229_9_gram14_run0 := by decide +kernel

private theorem box13229_9_gram14_run : box13229_9_gram6_right.bind (run row13229Orientation.signs 5 0x6043634063a460434031) = box13229_9_gram14_run0 :=
  box13229_9_gram14_run0_eq

def box13229_9_gram14 : Tree 12 := .close 5 0x6043634063a460434031
private theorem box13229_9_gram14_checked : box13229_9_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram14_run (by decide +kernel)

def box13229_9_gram6 : Tree 12 := .split 2 0x60a3a031 3 4 (50906503899147) box13229_9_gram7 box13229_9_gram14
private theorem box13229_9_gram6_checked : box13229_9_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box13229_9_gram6_run box13229_9_gram6_left_eq box13229_9_gram6_right_eq box13229_9_gram7_checked box13229_9_gram14_checked

def box13229_9_gram2 : Tree 12 := .split 3 0x63a4a3946394 3 10 (-142674250341683) box13229_9_gram3 box13229_9_gram6
private theorem box13229_9_gram2_checked : box13229_9_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram2_run box13229_9_gram2_left_eq box13229_9_gram2_right_eq box13229_9_gram3_checked box13229_9_gram6_checked

private def box13229_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031))).map Grid.toRows)
private def box13229_9_gram15_run0 : Option (Grid 12) := box13229_9_gram15_run0Rows.map Grid.ofRows
private theorem box13229_9_gram15_run0_eq : (box13229_9_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031)) = box13229_9_gram15_run0 := by decide +kernel

private theorem box13229_9_gram15_run : box13229_9_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031) = box13229_9_gram15_run0 :=
  box13229_9_gram15_run0_eq

def box13229_9_gram15 : Tree 12 := .close 8 0x8063864084b9b9a463a484a3ba434031
private theorem box13229_9_gram15_checked : box13229_9_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram15_run (by decide +kernel)

def box13229_9_gram1 : Tree 12 := .split 2 0xa08343a1 3 4 (78495600936381) box13229_9_gram2 box13229_9_gram15
private theorem box13229_9_gram1_checked : box13229_9_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram1_run box13229_9_gram1_left_eq box13229_9_gram1_right_eq box13229_9_gram2_checked box13229_9_gram15_checked

private theorem box13229_9_gram16_run : box13229_9_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_9_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_9_gram0_right

private def box13229_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram0_right 0 0 3 4 (106298422839242) false).map Grid.toRows)
private def box13229_9_gram16_left : Option (Grid 12) := box13229_9_gram16_leftRows.map Grid.ofRows
private theorem box13229_9_gram16_left_eq : splitChild? row13229Orientation.signs box13229_9_gram0_right 0 0 3 4 (106298422839242) false = box13229_9_gram16_left := by decide +kernel

private def box13229_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram0_right 0 0 3 4 (106298422839242) true).map Grid.toRows)
private def box13229_9_gram16_right : Option (Grid 12) := box13229_9_gram16_rightRows.map Grid.ofRows
private theorem box13229_9_gram16_right_eq : splitChild? row13229Orientation.signs box13229_9_gram0_right 0 0 3 4 (106298422839242) true = box13229_9_gram16_right := by decide +kernel

private theorem box13229_9_gram17_run : box13229_9_gram16_left.bind (run row13229Orientation.signs 0 0x0) = box13229_9_gram16_left :=
  run_from_zero row13229Orientation.signs 0 box13229_9_gram16_left

private def box13229_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram16_left 0 0 3 10 (-68935965046020) false).map Grid.toRows)
private def box13229_9_gram17_left : Option (Grid 12) := box13229_9_gram17_leftRows.map Grid.ofRows
private theorem box13229_9_gram17_left_eq : splitChild? row13229Orientation.signs box13229_9_gram16_left 0 0 3 10 (-68935965046020) false = box13229_9_gram17_left := by decide +kernel

private def box13229_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram16_left 0 0 3 10 (-68935965046020) true).map Grid.toRows)
private def box13229_9_gram17_right : Option (Grid 12) := box13229_9_gram17_rightRows.map Grid.ofRows
private theorem box13229_9_gram17_right_eq : splitChild? row13229Orientation.signs box13229_9_gram16_left 0 0 3 10 (-68935965046020) true = box13229_9_gram17_right := by decide +kernel

private def box13229_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram17_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_9_gram18_run0 : Option (Grid 12) := box13229_9_gram18_run0Rows.map Grid.ofRows
private theorem box13229_9_gram18_run0_eq : (box13229_9_gram17_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_9_gram18_run0 := by decide +kernel

private theorem box13229_9_gram18_run : box13229_9_gram17_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_9_gram18_run0 :=
  box13229_9_gram18_run0_eq

private def box13229_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram18_run0 0 0 3 4 (64807914850578) false).map Grid.toRows)
private def box13229_9_gram18_left : Option (Grid 12) := box13229_9_gram18_leftRows.map Grid.ofRows
private theorem box13229_9_gram18_left_eq : splitChild? row13229Orientation.signs box13229_9_gram18_run0 0 0 3 4 (64807914850578) false = box13229_9_gram18_left := by decide +kernel

private def box13229_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram18_run0 0 0 3 4 (64807914850578) true).map Grid.toRows)
private def box13229_9_gram18_right : Option (Grid 12) := box13229_9_gram18_rightRows.map Grid.ofRows
private theorem box13229_9_gram18_right_eq : splitChild? row13229Orientation.signs box13229_9_gram18_run0 0 0 3 4 (64807914850578) true = box13229_9_gram18_right := by decide +kernel

private def box13229_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram18_left.bind (run row13229Orientation.signs 2 0x63944031))).map Grid.toRows)
private def box13229_9_gram19_run0 : Option (Grid 12) := box13229_9_gram19_run0Rows.map Grid.ofRows
private theorem box13229_9_gram19_run0_eq : (box13229_9_gram18_left.bind (run row13229Orientation.signs 2 0x63944031)) = box13229_9_gram19_run0 := by decide +kernel

private theorem box13229_9_gram19_run : box13229_9_gram18_left.bind (run row13229Orientation.signs 2 0x63944031) = box13229_9_gram19_run0 :=
  box13229_9_gram19_run0_eq

private def box13229_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram19_run0 0 0 3 10 (-91745244138073) false).map Grid.toRows)
private def box13229_9_gram19_left : Option (Grid 12) := box13229_9_gram19_leftRows.map Grid.ofRows
private theorem box13229_9_gram19_left_eq : splitChild? row13229Orientation.signs box13229_9_gram19_run0 0 0 3 10 (-91745244138073) false = box13229_9_gram19_left := by decide +kernel

private def box13229_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram19_run0 0 0 3 10 (-91745244138073) true).map Grid.toRows)
private def box13229_9_gram19_right : Option (Grid 12) := box13229_9_gram19_rightRows.map Grid.ofRows
private theorem box13229_9_gram19_right_eq : splitChild? row13229Orientation.signs box13229_9_gram19_run0 0 0 3 10 (-91745244138073) true = box13229_9_gram19_right := by decide +kernel

private def box13229_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram19_left.bind (run row13229Orientation.signs 3 0xa03163a4a083))).map Grid.toRows)
private def box13229_9_gram20_run0 : Option (Grid 12) := box13229_9_gram20_run0Rows.map Grid.ofRows
private theorem box13229_9_gram20_run0_eq : (box13229_9_gram19_left.bind (run row13229Orientation.signs 3 0xa03163a4a083)) = box13229_9_gram20_run0 := by decide +kernel

private theorem box13229_9_gram20_run : box13229_9_gram19_left.bind (run row13229Orientation.signs 3 0xa03163a4a083) = box13229_9_gram20_run0 :=
  box13229_9_gram20_run0_eq

private def box13229_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram20_run0 0 0 3 4 (44062660856246) false).map Grid.toRows)
private def box13229_9_gram20_left : Option (Grid 12) := box13229_9_gram20_leftRows.map Grid.ofRows
private theorem box13229_9_gram20_left_eq : splitChild? row13229Orientation.signs box13229_9_gram20_run0 0 0 3 4 (44062660856246) false = box13229_9_gram20_left := by decide +kernel

private def box13229_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram20_run0 0 0 3 4 (44062660856246) true).map Grid.toRows)
private def box13229_9_gram20_right : Option (Grid 12) := box13229_9_gram20_rightRows.map Grid.ofRows
private theorem box13229_9_gram20_right_eq : splitChild? row13229Orientation.signs box13229_9_gram20_run0 0 0 3 4 (44062660856246) true = box13229_9_gram20_right := by decide +kernel

private def box13229_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram20_left.bind (run row13229Orientation.signs 3 0x63a4a0434031))).map Grid.toRows)
private def box13229_9_gram21_run0 : Option (Grid 12) := box13229_9_gram21_run0Rows.map Grid.ofRows
private theorem box13229_9_gram21_run0_eq : (box13229_9_gram20_left.bind (run row13229Orientation.signs 3 0x63a4a0434031)) = box13229_9_gram21_run0 := by decide +kernel

private theorem box13229_9_gram21_run : box13229_9_gram20_left.bind (run row13229Orientation.signs 3 0x63a4a0434031) = box13229_9_gram21_run0 :=
  box13229_9_gram21_run0_eq

private def box13229_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram21_run0 0 0 3 10 (-103149883684099) false).map Grid.toRows)
private def box13229_9_gram21_left : Option (Grid 12) := box13229_9_gram21_leftRows.map Grid.ofRows
private theorem box13229_9_gram21_left_eq : splitChild? row13229Orientation.signs box13229_9_gram21_run0 0 0 3 10 (-103149883684099) false = box13229_9_gram21_left := by decide +kernel

private def box13229_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram21_run0 0 0 3 10 (-103149883684099) true).map Grid.toRows)
private def box13229_9_gram21_right : Option (Grid 12) := box13229_9_gram21_rightRows.map Grid.ofRows
private theorem box13229_9_gram21_right_eq : splitChild? row13229Orientation.signs box13229_9_gram21_run0 0 0 3 10 (-103149883684099) true = box13229_9_gram21_right := by decide +kernel

private def box13229_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram21_left.bind (run row13229Orientation.signs 32 0x326442b33210b3a7ba64b6322140213032104263b243214021303210b3a74263ba43214021303210b3a74263ba4332402140426332402130426342b3b263b64332a0b3a763a4ba43a043))).map Grid.toRows)
private def box13229_9_gram22_run0 : Option (Grid 12) := box13229_9_gram22_run0Rows.map Grid.ofRows
private theorem box13229_9_gram22_run0_eq : (box13229_9_gram21_left.bind (run row13229Orientation.signs 32 0x326442b33210b3a7ba64b6322140213032104263b243214021303210b3a74263ba43214021303210b3a74263ba4332402140426332402130426342b3b263b64332a0b3a763a4ba43a043)) = box13229_9_gram22_run0 := by decide +kernel

private def box13229_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram22_run0.bind (run row13229Orientation.signs 5 0x326442b33210b3a7ba64))).map Grid.toRows)
private def box13229_9_gram22_run32 : Option (Grid 12) := box13229_9_gram22_run32Rows.map Grid.ofRows
private theorem box13229_9_gram22_run32_eq : (box13229_9_gram22_run0.bind (run row13229Orientation.signs 5 0x326442b33210b3a7ba64)) = box13229_9_gram22_run32 := by decide +kernel

private theorem box13229_9_gram22_run : box13229_9_gram21_left.bind (run row13229Orientation.signs 37 0x326442b33210b3a7ba64b6322140213032104263b243214021303210b3a74263ba43214021303210b3a74263ba4332402140426332402130426342b3b263b64332a0b3a763a4ba43a043) = box13229_9_gram22_run32 :=
  run_from_eq row13229Orientation.signs 32 5 0x326442b33210b3a7ba64b6322140213032104263b243214021303210b3a74263ba43214021303210b3a74263ba4332402140426332402130426342b3b263b64332a0b3a763a4ba43a043 box13229_9_gram22_run0_eq (box13229_9_gram22_run32_eq)

def box13229_9_gram22 : Tree 12 := .close 37 0x326442b33210b3a7ba64b6322140213032104263b243214021303210b3a74263ba43214021303210b3a74263ba4332402140426332402130426342b3b263b64332a0b3a763a4ba43a043
private theorem box13229_9_gram22_checked : box13229_9_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box13229_9_gram22_run (by decide +kernel)

private def box13229_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram21_right.bind (run row13229Orientation.signs 32 0xb285b8a4ba64b243b63282312130321081a321a3a2634263b24363212130321021632130321021633240214021308493b2634263b643614332a0b3a742a693a463a4a263ba43a043a03132a0))).map Grid.toRows)
private def box13229_9_gram23_run0 : Option (Grid 12) := box13229_9_gram23_run0Rows.map Grid.ofRows
private theorem box13229_9_gram23_run0_eq : (box13229_9_gram21_right.bind (run row13229Orientation.signs 32 0xb285b8a4ba64b243b63282312130321081a321a3a2634263b24363212130321021632130321021633240214021308493b2634263b643614332a0b3a742a693a463a4a263ba43a043a03132a0)) = box13229_9_gram23_run0 := by decide +kernel

private def box13229_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram23_run0.bind (run row13229Orientation.signs 6 0xb285b8a4ba64b243b6328231))).map Grid.toRows)
private def box13229_9_gram23_run32 : Option (Grid 12) := box13229_9_gram23_run32Rows.map Grid.ofRows
private theorem box13229_9_gram23_run32_eq : (box13229_9_gram23_run0.bind (run row13229Orientation.signs 6 0xb285b8a4ba64b243b6328231)) = box13229_9_gram23_run32 := by decide +kernel

private theorem box13229_9_gram23_run : box13229_9_gram21_right.bind (run row13229Orientation.signs 38 0xb285b8a4ba64b243b63282312130321081a321a3a2634263b24363212130321021632130321021633240214021308493b2634263b643614332a0b3a742a693a463a4a263ba43a043a03132a0) = box13229_9_gram23_run32 :=
  run_from_eq row13229Orientation.signs 32 6 0xb285b8a4ba64b243b63282312130321081a321a3a2634263b24363212130321021632130321021633240214021308493b2634263b643614332a0b3a742a693a463a4a263ba43a043a03132a0 box13229_9_gram23_run0_eq (box13229_9_gram23_run32_eq)

def box13229_9_gram23 : Tree 12 := .close 38 0xb285b8a4ba64b243b63282312130321081a321a3a2634263b24363212130321021632130321021633240214021308493b2634263b643614332a0b3a742a693a463a4a263ba43a043a03132a0
private theorem box13229_9_gram23_checked : box13229_9_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram23_run (by decide +kernel)

def box13229_9_gram21 : Tree 12 := .split 3 0x63a4a0434031 3 10 (-103149883684099) box13229_9_gram22 box13229_9_gram23
private theorem box13229_9_gram21_checked : box13229_9_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram21_run box13229_9_gram21_left_eq box13229_9_gram21_right_eq box13229_9_gram22_checked box13229_9_gram23_checked

private def box13229_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram20_right.bind (run row13229Orientation.signs 9 0x4063603232a06340a23063a4a04360434031))).map Grid.toRows)
private def box13229_9_gram24_run0 : Option (Grid 12) := box13229_9_gram24_run0Rows.map Grid.ofRows
private theorem box13229_9_gram24_run0_eq : (box13229_9_gram20_right.bind (run row13229Orientation.signs 9 0x4063603232a06340a23063a4a04360434031)) = box13229_9_gram24_run0 := by decide +kernel

private theorem box13229_9_gram24_run : box13229_9_gram20_right.bind (run row13229Orientation.signs 9 0x4063603232a06340a23063a4a04360434031) = box13229_9_gram24_run0 :=
  box13229_9_gram24_run0_eq

def box13229_9_gram24 : Tree 12 := .close 9 0x4063603232a06340a23063a4a04360434031
private theorem box13229_9_gram24_checked : box13229_9_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram24_run (by decide +kernel)

def box13229_9_gram20 : Tree 12 := .split 3 0xa03163a4a083 3 4 (44062660856246) box13229_9_gram21 box13229_9_gram24
private theorem box13229_9_gram20_checked : box13229_9_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram20_run box13229_9_gram20_left_eq box13229_9_gram20_right_eq box13229_9_gram21_checked box13229_9_gram24_checked

private def box13229_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram19_right.bind (run row13229Orientation.signs 32 0xa63232a1a261a23163212130321021a6a19491646132a261a2312130321021a3a26121306120321021a3913260322130321021a321303210a29621a3324042a992a6a296429692a691436043a23093a463a4a031))).map Grid.toRows)
private def box13229_9_gram25_run0 : Option (Grid 12) := box13229_9_gram25_run0Rows.map Grid.ofRows
private theorem box13229_9_gram25_run0_eq : (box13229_9_gram19_right.bind (run row13229Orientation.signs 32 0xa63232a1a261a23163212130321021a6a19491646132a261a2312130321021a3a26121306120321021a3913260322130321021a321303210a29621a3324042a992a6a296429692a691436043a23093a463a4a031)) = box13229_9_gram25_run0 := by decide +kernel

private def box13229_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram25_run0.bind (run row13229Orientation.signs 10 0xa63232a1a261a23163212130321021a6a1949164))).map Grid.toRows)
private def box13229_9_gram25_run32 : Option (Grid 12) := box13229_9_gram25_run32Rows.map Grid.ofRows
private theorem box13229_9_gram25_run32_eq : (box13229_9_gram25_run0.bind (run row13229Orientation.signs 10 0xa63232a1a261a23163212130321021a6a1949164)) = box13229_9_gram25_run32 := by decide +kernel

private theorem box13229_9_gram25_run : box13229_9_gram19_right.bind (run row13229Orientation.signs 42 0xa63232a1a261a23163212130321021a6a19491646132a261a2312130321021a3a26121306120321021a3913260322130321021a321303210a29621a3324042a992a6a296429692a691436043a23093a463a4a031) = box13229_9_gram25_run32 :=
  run_from_eq row13229Orientation.signs 32 10 0xa63232a1a261a23163212130321021a6a19491646132a261a2312130321021a3a26121306120321021a3913260322130321021a321303210a29621a3324042a992a6a296429692a691436043a23093a463a4a031 box13229_9_gram25_run0_eq (box13229_9_gram25_run32_eq)

def box13229_9_gram25 : Tree 12 := .close 42 0xa63232a1a261a23163212130321021a6a19491646132a261a2312130321021a3a26121306120321021a3913260322130321021a321303210a29621a3324042a992a6a296429692a691436043a23093a463a4a031
private theorem box13229_9_gram25_checked : box13229_9_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram25_run (by decide +kernel)

def box13229_9_gram19 : Tree 12 := .split 2 0x63944031 3 10 (-91745244138073) box13229_9_gram20 box13229_9_gram25
private theorem box13229_9_gram19_checked : box13229_9_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram19_run box13229_9_gram19_left_eq box13229_9_gram19_right_eq box13229_9_gram20_checked box13229_9_gram25_checked

private def box13229_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box13229_9_gram26_run0 : Option (Grid 12) := box13229_9_gram26_run0Rows.map Grid.ofRows
private theorem box13229_9_gram26_run0_eq : (box13229_9_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031)) = box13229_9_gram26_run0 := by decide +kernel

private theorem box13229_9_gram26_run : box13229_9_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031) = box13229_9_gram26_run0 :=
  box13229_9_gram26_run0_eq

private def box13229_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram26_run0 0 0 3 10 (-91745244138073) false).map Grid.toRows)
private def box13229_9_gram26_left : Option (Grid 12) := box13229_9_gram26_leftRows.map Grid.ofRows
private theorem box13229_9_gram26_left_eq : splitChild? row13229Orientation.signs box13229_9_gram26_run0 0 0 3 10 (-91745244138073) false = box13229_9_gram26_left := by decide +kernel

private def box13229_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram26_run0 0 0 3 10 (-91745244138073) true).map Grid.toRows)
private def box13229_9_gram26_right : Option (Grid 12) := box13229_9_gram26_rightRows.map Grid.ofRows
private theorem box13229_9_gram26_right_eq : splitChild? row13229Orientation.signs box13229_9_gram26_run0 0 0 3 10 (-91745244138073) true = box13229_9_gram26_right := by decide +kernel

private def box13229_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram26_left.bind (run row13229Orientation.signs 8 0x60a3b07363b9b3a763a470a3ba43a031))).map Grid.toRows)
private def box13229_9_gram27_run0 : Option (Grid 12) := box13229_9_gram27_run0Rows.map Grid.ofRows
private theorem box13229_9_gram27_run0_eq : (box13229_9_gram26_left.bind (run row13229Orientation.signs 8 0x60a3b07363b9b3a763a470a3ba43a031)) = box13229_9_gram27_run0 := by decide +kernel

private theorem box13229_9_gram27_run : box13229_9_gram26_left.bind (run row13229Orientation.signs 8 0x60a3b07363b9b3a763a470a3ba43a031) = box13229_9_gram27_run0 :=
  box13229_9_gram27_run0_eq

private def box13229_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram27_run0 0 0 3 4 (85553168844910) false).map Grid.toRows)
private def box13229_9_gram27_left : Option (Grid 12) := box13229_9_gram27_leftRows.map Grid.ofRows
private theorem box13229_9_gram27_left_eq : splitChild? row13229Orientation.signs box13229_9_gram27_run0 0 0 3 4 (85553168844910) false = box13229_9_gram27_left := by decide +kernel

private def box13229_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_9_gram27_run0 0 0 3 4 (85553168844910) true).map Grid.toRows)
private def box13229_9_gram27_right : Option (Grid 12) := box13229_9_gram27_rightRows.map Grid.ofRows
private theorem box13229_9_gram27_right_eq : splitChild? row13229Orientation.signs box13229_9_gram27_run0 0 0 3 4 (85553168844910) true = box13229_9_gram27_right := by decide +kernel

private def box13229_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram27_left.bind (run row13229Orientation.signs 5 0xa3606340a06460434031))).map Grid.toRows)
private def box13229_9_gram28_run0 : Option (Grid 12) := box13229_9_gram28_run0Rows.map Grid.ofRows
private theorem box13229_9_gram28_run0_eq : (box13229_9_gram27_left.bind (run row13229Orientation.signs 5 0xa3606340a06460434031)) = box13229_9_gram28_run0 := by decide +kernel

private theorem box13229_9_gram28_run : box13229_9_gram27_left.bind (run row13229Orientation.signs 5 0xa3606340a06460434031) = box13229_9_gram28_run0 :=
  box13229_9_gram28_run0_eq

def box13229_9_gram28 : Tree 12 := .close 5 0xa3606340a06460434031
private theorem box13229_9_gram28_checked : box13229_9_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box13229_9_gram28_run (by decide +kernel)

private def box13229_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram27_right.bind (run row13229Orientation.signs 8 0xa3606340a0b460b4b6a4ba43b0434031))).map Grid.toRows)
private def box13229_9_gram29_run0 : Option (Grid 12) := box13229_9_gram29_run0Rows.map Grid.ofRows
private theorem box13229_9_gram29_run0_eq : (box13229_9_gram27_right.bind (run row13229Orientation.signs 8 0xa3606340a0b460b4b6a4ba43b0434031)) = box13229_9_gram29_run0 := by decide +kernel

private theorem box13229_9_gram29_run : box13229_9_gram27_right.bind (run row13229Orientation.signs 8 0xa3606340a0b460b4b6a4ba43b0434031) = box13229_9_gram29_run0 :=
  box13229_9_gram29_run0_eq

def box13229_9_gram29 : Tree 12 := .close 8 0xa3606340a0b460b4b6a4ba43b0434031
private theorem box13229_9_gram29_checked : box13229_9_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram29_run (by decide +kernel)

def box13229_9_gram27 : Tree 12 := .split 8 0x60a3b07363b9b3a763a470a3ba43a031 3 4 (85553168844910) box13229_9_gram28 box13229_9_gram29
private theorem box13229_9_gram27_checked : box13229_9_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram27_run box13229_9_gram27_left_eq box13229_9_gram27_right_eq box13229_9_gram28_checked box13229_9_gram29_checked

private def box13229_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram26_right.bind (run row13229Orientation.signs 8 0x432042a992a6a296429692a6a230a031))).map Grid.toRows)
private def box13229_9_gram30_run0 : Option (Grid 12) := box13229_9_gram30_run0Rows.map Grid.ofRows
private theorem box13229_9_gram30_run0_eq : (box13229_9_gram26_right.bind (run row13229Orientation.signs 8 0x432042a992a6a296429692a6a230a031)) = box13229_9_gram30_run0 := by decide +kernel

private theorem box13229_9_gram30_run : box13229_9_gram26_right.bind (run row13229Orientation.signs 8 0x432042a992a6a296429692a6a230a031) = box13229_9_gram30_run0 :=
  box13229_9_gram30_run0_eq

def box13229_9_gram30 : Tree 12 := .close 8 0x432042a992a6a296429692a6a230a031
private theorem box13229_9_gram30_checked : box13229_9_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram30_run (by decide +kernel)

def box13229_9_gram26 : Tree 12 := .split 2 0xa0414031 3 10 (-91745244138073) box13229_9_gram27 box13229_9_gram30
private theorem box13229_9_gram26_checked : box13229_9_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box13229_9_gram26_run box13229_9_gram26_left_eq box13229_9_gram26_right_eq box13229_9_gram27_checked box13229_9_gram30_checked

def box13229_9_gram18 : Tree 12 := .split 1 0xa083 3 4 (64807914850578) box13229_9_gram19 box13229_9_gram26
private theorem box13229_9_gram18_checked : box13229_9_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram18_run box13229_9_gram18_left_eq box13229_9_gram18_right_eq box13229_9_gram19_checked box13229_9_gram26_checked

private def box13229_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram17_right.bind (run row13229Orientation.signs 20 0x312021a661a4619491a2a13232a1a2312130321092a6a29621a3321092a621a3a230a031a08181a3))).map Grid.toRows)
private def box13229_9_gram31_run0 : Option (Grid 12) := box13229_9_gram31_run0Rows.map Grid.ofRows
private theorem box13229_9_gram31_run0_eq : (box13229_9_gram17_right.bind (run row13229Orientation.signs 20 0x312021a661a4619491a2a13232a1a2312130321092a6a29621a3321092a621a3a230a031a08181a3)) = box13229_9_gram31_run0 := by decide +kernel

private theorem box13229_9_gram31_run : box13229_9_gram17_right.bind (run row13229Orientation.signs 20 0x312021a661a4619491a2a13232a1a2312130321092a6a29621a3321092a621a3a230a031a08181a3) = box13229_9_gram31_run0 :=
  box13229_9_gram31_run0_eq

def box13229_9_gram31 : Tree 12 := .close 20 0x312021a661a4619491a2a13232a1a2312130321092a6a29621a3321092a621a3a230a031a08181a3
private theorem box13229_9_gram31_checked : box13229_9_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram31_run (by decide +kernel)

def box13229_9_gram17 : Tree 12 := .split 0 0x0 3 10 (-68935965046020) box13229_9_gram18 box13229_9_gram31
private theorem box13229_9_gram17_checked : box13229_9_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_9_gram17_run box13229_9_gram17_left_eq box13229_9_gram17_right_eq box13229_9_gram18_checked box13229_9_gram31_checked

private def box13229_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_9_gram16_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_9_gram32_run0 : Option (Grid 12) := box13229_9_gram32_run0Rows.map Grid.ofRows
private theorem box13229_9_gram32_run0_eq : (box13229_9_gram16_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_9_gram32_run0 := by decide +kernel

private theorem box13229_9_gram32_run : box13229_9_gram16_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_9_gram32_run0 :=
  box13229_9_gram32_run0_eq

def box13229_9_gram32 : Tree 12 := .close 1 0x3041
private theorem box13229_9_gram32_checked : box13229_9_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_9_gram32_run (by decide +kernel)

def box13229_9_gram16 : Tree 12 := .split 0 0x0 3 4 (106298422839242) box13229_9_gram17 box13229_9_gram32
private theorem box13229_9_gram16_checked : box13229_9_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_9_gram16_run box13229_9_gram16_left_eq box13229_9_gram16_right_eq box13229_9_gram17_checked box13229_9_gram32_checked

def box13229_9_gram0 : Tree 12 := .split 15 0xa296321092a6a2962130321092a6a2962130321061a4b694a08321303210 3 10 (-114554523230125) box13229_9_gram1 box13229_9_gram16
private theorem box13229_9_gram0_checked : box13229_9_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_9_start = true :=
  Tree.checkToFrom_split_eq box13229_9_gram0_run box13229_9_gram0_left_eq box13229_9_gram0_right_eq box13229_9_gram1_checked box13229_9_gram16_checked

def box13229_9 : CoherenceTree 12 := .box box13229_9_gram0

theorem box13229_9_checked : box13229_9.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13229_9_gram0)
    box13229_9_start_eq box13229_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
