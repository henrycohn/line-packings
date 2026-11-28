module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13229_8_start : Option (Grid 12) := box13229_8_startRows.map Grid.ofRows
private theorem box13229_8_start_eq : (some (angleStart row13229Pattern row13229Cuts (206743370393976, 207112806300908))) = box13229_8_start := by decide +kernel

private def box13229_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_start.bind (run row13229Orientation.signs 12 0x3210a2962130321092a6a2962130321092a661a4b694a083))).map Grid.toRows)
private def box13229_8_gram0_run0 : Option (Grid 12) := box13229_8_gram0_run0Rows.map Grid.ofRows
private theorem box13229_8_gram0_run0_eq : (box13229_8_start.bind (run row13229Orientation.signs 12 0x3210a2962130321092a6a2962130321092a661a4b694a083)) = box13229_8_gram0_run0 := by decide +kernel

private theorem box13229_8_gram0_run : box13229_8_start.bind (run row13229Orientation.signs 12 0x3210a2962130321092a6a2962130321092a661a4b694a083) = box13229_8_gram0_run0 :=
  box13229_8_gram0_run0_eq

private def box13229_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram0_run0 0 0 3 10 (-114671920349500) false).map Grid.toRows)
private def box13229_8_gram0_left : Option (Grid 12) := box13229_8_gram0_leftRows.map Grid.ofRows
private theorem box13229_8_gram0_left_eq : splitChild? row13229Orientation.signs box13229_8_gram0_run0 0 0 3 10 (-114671920349500) false = box13229_8_gram0_left := by decide +kernel

private def box13229_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram0_run0 0 0 3 10 (-114671920349500) true).map Grid.toRows)
private def box13229_8_gram0_right : Option (Grid 12) := box13229_8_gram0_rightRows.map Grid.ofRows
private theorem box13229_8_gram0_right_eq : splitChild? row13229Orientation.signs box13229_8_gram0_run0 0 0 3 10 (-114671920349500) true = box13229_8_gram0_right := by decide +kernel

private def box13229_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1))).map Grid.toRows)
private def box13229_8_gram1_run0 : Option (Grid 12) := box13229_8_gram1_run0Rows.map Grid.ofRows
private theorem box13229_8_gram1_run0_eq : (box13229_8_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1)) = box13229_8_gram1_run0 := by decide +kernel

private theorem box13229_8_gram1_run : box13229_8_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1) = box13229_8_gram1_run0 :=
  box13229_8_gram1_run0_eq

private def box13229_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram1_run0 0 0 3 4 (78075184483161) false).map Grid.toRows)
private def box13229_8_gram1_left : Option (Grid 12) := box13229_8_gram1_leftRows.map Grid.ofRows
private theorem box13229_8_gram1_left_eq : splitChild? row13229Orientation.signs box13229_8_gram1_run0 0 0 3 4 (78075184483161) false = box13229_8_gram1_left := by decide +kernel

private def box13229_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram1_run0 0 0 3 4 (78075184483161) true).map Grid.toRows)
private def box13229_8_gram1_right : Option (Grid 12) := box13229_8_gram1_rightRows.map Grid.ofRows
private theorem box13229_8_gram1_right_eq : splitChild? row13229Orientation.signs box13229_8_gram1_run0 0 0 3 4 (78075184483161) true = box13229_8_gram1_right := by decide +kernel

private def box13229_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394))).map Grid.toRows)
private def box13229_8_gram2_run0 : Option (Grid 12) := box13229_8_gram2_run0Rows.map Grid.ofRows
private theorem box13229_8_gram2_run0_eq : (box13229_8_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394)) = box13229_8_gram2_run0 := by decide +kernel

private theorem box13229_8_gram2_run : box13229_8_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394) = box13229_8_gram2_run0 :=
  box13229_8_gram2_run0_eq

private def box13229_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram2_run0 0 0 3 10 (-143508736783988) false).map Grid.toRows)
private def box13229_8_gram2_left : Option (Grid 12) := box13229_8_gram2_leftRows.map Grid.ofRows
private theorem box13229_8_gram2_left_eq : splitChild? row13229Orientation.signs box13229_8_gram2_run0 0 0 3 10 (-143508736783988) false = box13229_8_gram2_left := by decide +kernel

private def box13229_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram2_run0 0 0 3 10 (-143508736783988) true).map Grid.toRows)
private def box13229_8_gram2_right : Option (Grid 12) := box13229_8_gram2_rightRows.map Grid.ofRows
private theorem box13229_8_gram2_right_eq : splitChild? row13229Orientation.signs box13229_8_gram2_run0 0 0 3 10 (-143508736783988) true = box13229_8_gram2_right := by decide +kernel

private def box13229_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram2_left.bind (run row13229Orientation.signs 28 0x53a89164a8b3ba73a031a130613063b960a88694a8b384b360a3b3a790a7b9a4b6a486a463a484a391a381a370a3a083ba73ba43a543a031))).map Grid.toRows)
private def box13229_8_gram3_run0 : Option (Grid 12) := box13229_8_gram3_run0Rows.map Grid.ofRows
private theorem box13229_8_gram3_run0_eq : (box13229_8_gram2_left.bind (run row13229Orientation.signs 28 0x53a89164a8b3ba73a031a130613063b960a88694a8b384b360a3b3a790a7b9a4b6a486a463a484a391a381a370a3a083ba73ba43a543a031)) = box13229_8_gram3_run0 := by decide +kernel

private theorem box13229_8_gram3_run : box13229_8_gram2_left.bind (run row13229Orientation.signs 28 0x53a89164a8b3ba73a031a130613063b960a88694a8b384b360a3b3a790a7b9a4b6a486a463a484a391a381a370a3a083ba73ba43a543a031) = box13229_8_gram3_run0 :=
  box13229_8_gram3_run0_eq

private def box13229_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram3_run0 0 0 3 4 (50153109440626) false).map Grid.toRows)
private def box13229_8_gram3_left : Option (Grid 12) := box13229_8_gram3_leftRows.map Grid.ofRows
private theorem box13229_8_gram3_left_eq : splitChild? row13229Orientation.signs box13229_8_gram3_run0 0 0 3 4 (50153109440626) false = box13229_8_gram3_left := by decide +kernel

private def box13229_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram3_run0 0 0 3 4 (50153109440626) true).map Grid.toRows)
private def box13229_8_gram3_right : Option (Grid 12) := box13229_8_gram3_rightRows.map Grid.ofRows
private theorem box13229_8_gram3_right_eq : splitChild? row13229Orientation.signs box13229_8_gram3_run0 0 0 3 4 (50153109440626) true = box13229_8_gram3_right := by decide +kernel

private def box13229_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram3_left.bind (run row13229Orientation.signs 32 0x321032b921a792a6a29672b5a1949264916475b392b342b3b29342937183425132906130213053a851a8a5b792a690a6a296a8b387b375b392b387a360a3b943a54391439043a03132a053a853b7b3a793a463a4a3946394a5434031))).map Grid.toRows)
private def box13229_8_gram4_run0 : Option (Grid 12) := box13229_8_gram4_run0Rows.map Grid.ofRows
private theorem box13229_8_gram4_run0_eq : (box13229_8_gram3_left.bind (run row13229Orientation.signs 32 0x321032b921a792a6a29672b5a1949264916475b392b342b3b29342937183425132906130213053a851a8a5b792a690a6a296a8b387b375b392b387a360a3b943a54391439043a03132a053a853b7b3a793a463a4a3946394a5434031)) = box13229_8_gram4_run0 := by decide +kernel

private def box13229_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram4_run0.bind (run row13229Orientation.signs 14 0x321032b921a792a6a29672b5a1949264916475b392b342b3b2934293))).map Grid.toRows)
private def box13229_8_gram4_run32 : Option (Grid 12) := box13229_8_gram4_run32Rows.map Grid.ofRows
private theorem box13229_8_gram4_run32_eq : (box13229_8_gram4_run0.bind (run row13229Orientation.signs 14 0x321032b921a792a6a29672b5a1949264916475b392b342b3b2934293)) = box13229_8_gram4_run32 := by decide +kernel

private theorem box13229_8_gram4_run : box13229_8_gram3_left.bind (run row13229Orientation.signs 46 0x321032b921a792a6a29672b5a1949264916475b392b342b3b29342937183425132906130213053a851a8a5b792a690a6a296a8b387b375b392b387a360a3b943a54391439043a03132a053a853b7b3a793a463a4a3946394a5434031) = box13229_8_gram4_run32 :=
  run_from_eq row13229Orientation.signs 32 14 0x321032b921a792a6a29672b5a1949264916475b392b342b3b29342937183425132906130213053a851a8a5b792a690a6a296a8b387b375b392b387a360a3b943a54391439043a03132a053a853b7b3a793a463a4a3946394a5434031 box13229_8_gram4_run0_eq (box13229_8_gram4_run32_eq)

def box13229_8_gram4 : Tree 12 := .close 46 0x321032b921a792a6a29672b5a1949264916475b392b342b3b29342937183425132906130213053a851a8a5b792a690a6a296a8b387b375b392b387a360a3b943a54391439043a03132a053a853b7b3a793a463a4a3946394a5434031
private theorem box13229_8_gram4_checked : box13229_8_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13229_8_gram4_run (by decide +kernel)

private def box13229_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341))).map Grid.toRows)
private def box13229_8_gram5_run0 : Option (Grid 12) := box13229_8_gram5_run0Rows.map Grid.ofRows
private theorem box13229_8_gram5_run0_eq : (box13229_8_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341)) = box13229_8_gram5_run0 := by decide +kernel

private theorem box13229_8_gram5_run : box13229_8_gram3_right.bind (run row13229Orientation.signs 2 0xa9439341) = box13229_8_gram5_run0 :=
  box13229_8_gram5_run0_eq

def box13229_8_gram5 : Tree 12 := .close 2 0xa9439341
private theorem box13229_8_gram5_checked : box13229_8_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram5_run (by decide +kernel)

def box13229_8_gram3 : Tree 12 := .split 28 0x53a89164a8b3ba73a031a130613063b960a88694a8b384b360a3b3a790a7b9a4b6a486a463a484a391a381a370a3a083ba73ba43a543a031 3 4 (50153109440626) box13229_8_gram4 box13229_8_gram5
private theorem box13229_8_gram3_checked : box13229_8_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram3_run box13229_8_gram3_left_eq box13229_8_gram3_right_eq box13229_8_gram4_checked box13229_8_gram5_checked

private def box13229_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3))).map Grid.toRows)
private def box13229_8_gram6_run0 : Option (Grid 12) := box13229_8_gram6_run0Rows.map Grid.ofRows
private theorem box13229_8_gram6_run0_eq : (box13229_8_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3)) = box13229_8_gram6_run0 := by decide +kernel

private theorem box13229_8_gram6_run : box13229_8_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3) = box13229_8_gram6_run0 :=
  box13229_8_gram6_run0_eq

private def box13229_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram6_run0 0 0 3 4 (50153109440626) false).map Grid.toRows)
private def box13229_8_gram6_left : Option (Grid 12) := box13229_8_gram6_leftRows.map Grid.ofRows
private theorem box13229_8_gram6_left_eq : splitChild? row13229Orientation.signs box13229_8_gram6_run0 0 0 3 4 (50153109440626) false = box13229_8_gram6_left := by decide +kernel

private def box13229_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram6_run0 0 0 3 4 (50153109440626) true).map Grid.toRows)
private def box13229_8_gram6_right : Option (Grid 12) := box13229_8_gram6_rightRows.map Grid.ofRows
private theorem box13229_8_gram6_right_eq : splitChild? row13229Orientation.signs box13229_8_gram6_run0 0 0 3 4 (50153109440626) true = box13229_8_gram6_right := by decide +kernel

private def box13229_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram6_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_8_gram7_run0 : Option (Grid 12) := box13229_8_gram7_run0Rows.map Grid.ofRows
private theorem box13229_8_gram7_run0_eq : (box13229_8_gram6_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_8_gram7_run0 := by decide +kernel

private theorem box13229_8_gram7_run : box13229_8_gram6_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_8_gram7_run0 :=
  box13229_8_gram7_run0_eq

private def box13229_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram7_run0 0 0 3 10 (-129090328566744) false).map Grid.toRows)
private def box13229_8_gram7_left : Option (Grid 12) := box13229_8_gram7_leftRows.map Grid.ofRows
private theorem box13229_8_gram7_left_eq : splitChild? row13229Orientation.signs box13229_8_gram7_run0 0 0 3 10 (-129090328566744) false = box13229_8_gram7_left := by decide +kernel

private def box13229_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram7_run0 0 0 3 10 (-129090328566744) true).map Grid.toRows)
private def box13229_8_gram7_right : Option (Grid 12) := box13229_8_gram7_rightRows.map Grid.ofRows
private theorem box13229_8_gram7_right_eq : splitChild? row13229Orientation.signs box13229_8_gram7_run0 0 0 3 10 (-129090328566744) true = box13229_8_gram7_right := by decide +kernel

private def box13229_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43))).map Grid.toRows)
private def box13229_8_gram8_run0 : Option (Grid 12) := box13229_8_gram8_run0Rows.map Grid.ofRows
private theorem box13229_8_gram8_run0_eq : (box13229_8_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43)) = box13229_8_gram8_run0 := by decide +kernel

private theorem box13229_8_gram8_run : box13229_8_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43) = box13229_8_gram8_run0 :=
  box13229_8_gram8_run0_eq

private def box13229_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram8_run0 0 0 3 4 (36192071919359) false).map Grid.toRows)
private def box13229_8_gram8_left : Option (Grid 12) := box13229_8_gram8_leftRows.map Grid.ofRows
private theorem box13229_8_gram8_left_eq : splitChild? row13229Orientation.signs box13229_8_gram8_run0 0 0 3 4 (36192071919359) false = box13229_8_gram8_left := by decide +kernel

private def box13229_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram8_run0 0 0 3 4 (36192071919359) true).map Grid.toRows)
private def box13229_8_gram8_right : Option (Grid 12) := box13229_8_gram8_rightRows.map Grid.ofRows
private theorem box13229_8_gram8_right_eq : splitChild? row13229Orientation.signs box13229_8_gram8_run0 0 0 3 4 (36192071919359) true = box13229_8_gram8_right := by decide +kernel

private def box13229_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram8_left.bind (run row13229Orientation.signs 10 0x432032b4b2634263b64332606340421060434031))).map Grid.toRows)
private def box13229_8_gram9_run0 : Option (Grid 12) := box13229_8_gram9_run0Rows.map Grid.ofRows
private theorem box13229_8_gram9_run0_eq : (box13229_8_gram8_left.bind (run row13229Orientation.signs 10 0x432032b4b2634263b64332606340421060434031)) = box13229_8_gram9_run0 := by decide +kernel

private theorem box13229_8_gram9_run : box13229_8_gram8_left.bind (run row13229Orientation.signs 10 0x432032b4b2634263b64332606340421060434031) = box13229_8_gram9_run0 :=
  box13229_8_gram9_run0_eq

def box13229_8_gram9 : Tree 12 := .close 10 0x432032b4b2634263b64332606340421060434031
private theorem box13229_8_gram9_checked : box13229_8_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_8_gram9_run (by decide +kernel)

private def box13229_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031))).map Grid.toRows)
private def box13229_8_gram10_run0 : Option (Grid 12) := box13229_8_gram10_run0Rows.map Grid.ofRows
private theorem box13229_8_gram10_run0_eq : (box13229_8_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031)) = box13229_8_gram10_run0 := by decide +kernel

private theorem box13229_8_gram10_run : box13229_8_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031) = box13229_8_gram10_run0 :=
  box13229_8_gram10_run0_eq

def box13229_8_gram10 : Tree 12 := .close 3 0x643060434031
private theorem box13229_8_gram10_checked : box13229_8_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram10_run (by decide +kernel)

def box13229_8_gram8 : Tree 12 := .split 3 0xb3a763a4ba43 3 4 (36192071919359) box13229_8_gram9 box13229_8_gram10
private theorem box13229_8_gram8_checked : box13229_8_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram8_run box13229_8_gram8_left_eq box13229_8_gram8_right_eq box13229_8_gram9_checked box13229_8_gram10_checked

private def box13229_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram7_right.bind (run row13229Orientation.signs 1 0x63a4))).map Grid.toRows)
private def box13229_8_gram11_run0 : Option (Grid 12) := box13229_8_gram11_run0Rows.map Grid.ofRows
private theorem box13229_8_gram11_run0_eq : (box13229_8_gram7_right.bind (run row13229Orientation.signs 1 0x63a4)) = box13229_8_gram11_run0 := by decide +kernel

private theorem box13229_8_gram11_run : box13229_8_gram7_right.bind (run row13229Orientation.signs 1 0x63a4) = box13229_8_gram11_run0 :=
  box13229_8_gram11_run0_eq

private def box13229_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram11_run0 0 0 3 4 (36192071919359) false).map Grid.toRows)
private def box13229_8_gram11_left : Option (Grid 12) := box13229_8_gram11_leftRows.map Grid.ofRows
private theorem box13229_8_gram11_left_eq : splitChild? row13229Orientation.signs box13229_8_gram11_run0 0 0 3 4 (36192071919359) false = box13229_8_gram11_left := by decide +kernel

private def box13229_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram11_run0 0 0 3 4 (36192071919359) true).map Grid.toRows)
private def box13229_8_gram11_right : Option (Grid 12) := box13229_8_gram11_rightRows.map Grid.ofRows
private theorem box13229_8_gram11_right_eq : splitChild? row13229Orientation.signs box13229_8_gram11_run0 0 0 3 4 (36192071919359) true = box13229_8_gram11_right := by decide +kernel

private def box13229_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram11_left.bind (run row13229Orientation.signs 14 0x4320321032b44263b243324021402130426332a0421063a4a0434031))).map Grid.toRows)
private def box13229_8_gram12_run0 : Option (Grid 12) := box13229_8_gram12_run0Rows.map Grid.ofRows
private theorem box13229_8_gram12_run0_eq : (box13229_8_gram11_left.bind (run row13229Orientation.signs 14 0x4320321032b44263b243324021402130426332a0421063a4a0434031)) = box13229_8_gram12_run0 := by decide +kernel

private theorem box13229_8_gram12_run : box13229_8_gram11_left.bind (run row13229Orientation.signs 14 0x4320321032b44263b243324021402130426332a0421063a4a0434031) = box13229_8_gram12_run0 :=
  box13229_8_gram12_run0_eq

def box13229_8_gram12 : Tree 12 := .close 14 0x4320321032b44263b243324021402130426332a0421063a4a0434031
private theorem box13229_8_gram12_checked : box13229_8_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box13229_8_gram12_run (by decide +kernel)

private def box13229_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box13229_8_gram13_run0 : Option (Grid 12) := box13229_8_gram13_run0Rows.map Grid.ofRows
private theorem box13229_8_gram13_run0_eq : (box13229_8_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031)) = box13229_8_gram13_run0 := by decide +kernel

private theorem box13229_8_gram13_run : box13229_8_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031) = box13229_8_gram13_run0 :=
  box13229_8_gram13_run0_eq

def box13229_8_gram13 : Tree 12 := .close 4 0x643063a460434031
private theorem box13229_8_gram13_checked : box13229_8_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram13_run (by decide +kernel)

def box13229_8_gram11 : Tree 12 := .split 1 0x63a4 3 4 (36192071919359) box13229_8_gram12 box13229_8_gram13
private theorem box13229_8_gram11_checked : box13229_8_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box13229_8_gram11_run box13229_8_gram11_left_eq box13229_8_gram11_right_eq box13229_8_gram12_checked box13229_8_gram13_checked

def box13229_8_gram7 : Tree 12 := .split 1 0x6394 3 10 (-129090328566744) box13229_8_gram8 box13229_8_gram11
private theorem box13229_8_gram7_checked : box13229_8_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram7_run box13229_8_gram7_left_eq box13229_8_gram7_right_eq box13229_8_gram8_checked box13229_8_gram11_checked

private def box13229_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram6_right.bind (run row13229Orientation.signs 9 0x4063634060b4b6a463a46394ba43b0434031))).map Grid.toRows)
private def box13229_8_gram14_run0 : Option (Grid 12) := box13229_8_gram14_run0Rows.map Grid.ofRows
private theorem box13229_8_gram14_run0_eq : (box13229_8_gram6_right.bind (run row13229Orientation.signs 9 0x4063634060b4b6a463a46394ba43b0434031)) = box13229_8_gram14_run0 := by decide +kernel

private theorem box13229_8_gram14_run : box13229_8_gram6_right.bind (run row13229Orientation.signs 9 0x4063634060b4b6a463a46394ba43b0434031) = box13229_8_gram14_run0 :=
  box13229_8_gram14_run0_eq

def box13229_8_gram14 : Tree 12 := .close 9 0x4063634060b4b6a463a46394ba43b0434031
private theorem box13229_8_gram14_checked : box13229_8_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram14_run (by decide +kernel)

def box13229_8_gram6 : Tree 12 := .split 2 0xb07370a3 3 4 (50153109440626) box13229_8_gram7 box13229_8_gram14
private theorem box13229_8_gram6_checked : box13229_8_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box13229_8_gram6_run box13229_8_gram6_left_eq box13229_8_gram6_right_eq box13229_8_gram7_checked box13229_8_gram14_checked

def box13229_8_gram2 : Tree 12 := .split 2 0xb3a7a394 3 10 (-143508736783988) box13229_8_gram3 box13229_8_gram6
private theorem box13229_8_gram2_checked : box13229_8_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram2_run box13229_8_gram2_left_eq box13229_8_gram2_right_eq box13229_8_gram3_checked box13229_8_gram6_checked

private def box13229_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031))).map Grid.toRows)
private def box13229_8_gram15_run0 : Option (Grid 12) := box13229_8_gram15_run0Rows.map Grid.ofRows
private theorem box13229_8_gram15_run0_eq : (box13229_8_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031)) = box13229_8_gram15_run0 := by decide +kernel

private theorem box13229_8_gram15_run : box13229_8_gram1_right.bind (run row13229Orientation.signs 8 0x8063864084b9b9a463a484a3ba434031) = box13229_8_gram15_run0 :=
  box13229_8_gram15_run0_eq

def box13229_8_gram15 : Tree 12 := .close 8 0x8063864084b9b9a463a484a3ba434031
private theorem box13229_8_gram15_checked : box13229_8_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram15_run (by decide +kernel)

def box13229_8_gram1 : Tree 12 := .split 3 0xa083ba4343a1 3 4 (78075184483161) box13229_8_gram2 box13229_8_gram15
private theorem box13229_8_gram1_checked : box13229_8_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram1_run box13229_8_gram1_left_eq box13229_8_gram1_right_eq box13229_8_gram2_checked box13229_8_gram15_checked

private theorem box13229_8_gram16_run : box13229_8_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_8_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_8_gram0_right

private def box13229_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram0_right 0 0 3 4 (106135562616473) false).map Grid.toRows)
private def box13229_8_gram16_left : Option (Grid 12) := box13229_8_gram16_leftRows.map Grid.ofRows
private theorem box13229_8_gram16_left_eq : splitChild? row13229Orientation.signs box13229_8_gram0_right 0 0 3 4 (106135562616473) false = box13229_8_gram16_left := by decide +kernel

private def box13229_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram0_right 0 0 3 4 (106135562616473) true).map Grid.toRows)
private def box13229_8_gram16_right : Option (Grid 12) := box13229_8_gram16_rightRows.map Grid.ofRows
private theorem box13229_8_gram16_right_eq : splitChild? row13229Orientation.signs box13229_8_gram0_right 0 0 3 4 (106135562616473) true = box13229_8_gram16_right := by decide +kernel

private theorem box13229_8_gram17_run : box13229_8_gram16_left.bind (run row13229Orientation.signs 0 0x0) = box13229_8_gram16_left :=
  run_from_zero row13229Orientation.signs 0 box13229_8_gram16_left

private def box13229_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram16_left 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box13229_8_gram17_left : Option (Grid 12) := box13229_8_gram17_leftRows.map Grid.ofRows
private theorem box13229_8_gram17_left_eq : splitChild? row13229Orientation.signs box13229_8_gram16_left 0 0 3 10 (-68451477373796) false = box13229_8_gram17_left := by decide +kernel

private def box13229_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram16_left 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box13229_8_gram17_right : Option (Grid 12) := box13229_8_gram17_rightRows.map Grid.ofRows
private theorem box13229_8_gram17_right_eq : splitChild? row13229Orientation.signs box13229_8_gram16_left 0 0 3 10 (-68451477373796) true = box13229_8_gram17_right := by decide +kernel

private def box13229_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram17_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_8_gram18_run0 : Option (Grid 12) := box13229_8_gram18_run0Rows.map Grid.ofRows
private theorem box13229_8_gram18_run0_eq : (box13229_8_gram17_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_8_gram18_run0 := by decide +kernel

private theorem box13229_8_gram18_run : box13229_8_gram17_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_8_gram18_run0 :=
  box13229_8_gram18_run0_eq

private def box13229_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram18_run0 0 0 3 4 (64183298507282) false).map Grid.toRows)
private def box13229_8_gram18_left : Option (Grid 12) := box13229_8_gram18_leftRows.map Grid.ofRows
private theorem box13229_8_gram18_left_eq : splitChild? row13229Orientation.signs box13229_8_gram18_run0 0 0 3 4 (64183298507282) false = box13229_8_gram18_left := by decide +kernel

private def box13229_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram18_run0 0 0 3 4 (64183298507282) true).map Grid.toRows)
private def box13229_8_gram18_right : Option (Grid 12) := box13229_8_gram18_rightRows.map Grid.ofRows
private theorem box13229_8_gram18_right_eq : splitChild? row13229Orientation.signs box13229_8_gram18_run0 0 0 3 4 (64183298507282) true = box13229_8_gram18_right := by decide +kernel

private def box13229_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram18_left.bind (run row13229Orientation.signs 2 0x63944031))).map Grid.toRows)
private def box13229_8_gram19_run0 : Option (Grid 12) := box13229_8_gram19_run0Rows.map Grid.ofRows
private theorem box13229_8_gram19_run0_eq : (box13229_8_gram18_left.bind (run row13229Orientation.signs 2 0x63944031)) = box13229_8_gram19_run0 := by decide +kernel

private theorem box13229_8_gram19_run : box13229_8_gram18_left.bind (run row13229Orientation.signs 2 0x63944031) = box13229_8_gram19_run0 :=
  box13229_8_gram19_run0_eq

private def box13229_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram19_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box13229_8_gram19_left : Option (Grid 12) := box13229_8_gram19_leftRows.map Grid.ofRows
private theorem box13229_8_gram19_left_eq : splitChild? row13229Orientation.signs box13229_8_gram19_run0 0 0 3 10 (-91561698861648) false = box13229_8_gram19_left := by decide +kernel

private def box13229_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram19_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box13229_8_gram19_right : Option (Grid 12) := box13229_8_gram19_rightRows.map Grid.ofRows
private theorem box13229_8_gram19_right_eq : splitChild? row13229Orientation.signs box13229_8_gram19_run0 0 0 3 10 (-91561698861648) true = box13229_8_gram19_right := by decide +kernel

private def box13229_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram19_left.bind (run row13229Orientation.signs 2 0x63a4a083))).map Grid.toRows)
private def box13229_8_gram20_run0 : Option (Grid 12) := box13229_8_gram20_run0Rows.map Grid.ofRows
private theorem box13229_8_gram20_run0_eq : (box13229_8_gram19_left.bind (run row13229Orientation.signs 2 0x63a4a083)) = box13229_8_gram20_run0 := by decide +kernel

private theorem box13229_8_gram20_run : box13229_8_gram19_left.bind (run row13229Orientation.signs 2 0x63a4a083) = box13229_8_gram20_run0 :=
  box13229_8_gram20_run0_eq

private def box13229_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram20_run0 0 0 3 4 (43207166452687) false).map Grid.toRows)
private def box13229_8_gram20_left : Option (Grid 12) := box13229_8_gram20_leftRows.map Grid.ofRows
private theorem box13229_8_gram20_left_eq : splitChild? row13229Orientation.signs box13229_8_gram20_run0 0 0 3 4 (43207166452687) false = box13229_8_gram20_left := by decide +kernel

private def box13229_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram20_run0 0 0 3 4 (43207166452687) true).map Grid.toRows)
private def box13229_8_gram20_right : Option (Grid 12) := box13229_8_gram20_rightRows.map Grid.ofRows
private theorem box13229_8_gram20_right_eq : splitChild? row13229Orientation.signs box13229_8_gram20_run0 0 0 3 4 (43207166452687) true = box13229_8_gram20_right := by decide +kernel

private def box13229_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram20_left.bind (run row13229Orientation.signs 7 0x7463619476a3914393a463a44031))).map Grid.toRows)
private def box13229_8_gram21_run0 : Option (Grid 12) := box13229_8_gram21_run0Rows.map Grid.ofRows
private theorem box13229_8_gram21_run0_eq : (box13229_8_gram20_left.bind (run row13229Orientation.signs 7 0x7463619476a3914393a463a44031)) = box13229_8_gram21_run0 := by decide +kernel

private theorem box13229_8_gram21_run : box13229_8_gram20_left.bind (run row13229Orientation.signs 7 0x7463619476a3914393a463a44031) = box13229_8_gram21_run0 :=
  box13229_8_gram21_run0_eq

private def box13229_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram21_run0 0 0 3 10 (-103116809605574) false).map Grid.toRows)
private def box13229_8_gram21_left : Option (Grid 12) := box13229_8_gram21_leftRows.map Grid.ofRows
private theorem box13229_8_gram21_left_eq : splitChild? row13229Orientation.signs box13229_8_gram21_run0 0 0 3 10 (-103116809605574) false = box13229_8_gram21_left := by decide +kernel

private def box13229_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram21_run0 0 0 3 10 (-103116809605574) true).map Grid.toRows)
private def box13229_8_gram21_right : Option (Grid 12) := box13229_8_gram21_rightRows.map Grid.ofRows
private theorem box13229_8_gram21_right_eq : splitChild? row13229Orientation.signs box13229_8_gram21_run0 0 0 3 10 (-103116809605574) true = box13229_8_gram21_right := by decide +kernel

private def box13229_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram21_left.bind (run row13229Orientation.signs 32 0x326442b33210b3a7ba64b632213032102163b24321303210b3a74263ba43324021402130b3a742633240426342b3b263ba43b64332a0b3a763a4ba43a043a031))).map Grid.toRows)
private def box13229_8_gram22_run0 : Option (Grid 12) := box13229_8_gram22_run0Rows.map Grid.ofRows
private theorem box13229_8_gram22_run0_eq : (box13229_8_gram21_left.bind (run row13229Orientation.signs 32 0x326442b33210b3a7ba64b632213032102163b24321303210b3a74263ba43324021402130b3a742633240426342b3b263ba43b64332a0b3a763a4ba43a043a031)) = box13229_8_gram22_run0 := by decide +kernel

private theorem box13229_8_gram22_run : box13229_8_gram21_left.bind (run row13229Orientation.signs 32 0x326442b33210b3a7ba64b632213032102163b24321303210b3a74263ba43324021402130b3a742633240426342b3b263ba43b64332a0b3a763a4ba43a043a031) = box13229_8_gram22_run0 :=
  box13229_8_gram22_run0_eq

def box13229_8_gram22 : Tree 12 := .close 32 0x326442b33210b3a7ba64b632213032102163b24321303210b3a74263ba43324021402130b3a742633240426342b3b263ba43b64332a0b3a763a4ba43a043a031
private theorem box13229_8_gram22_checked : box13229_8_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box13229_8_gram22_run (by decide +kernel)

private def box13229_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram21_right.bind (run row13229Orientation.signs 32 0xb7a4ba64746363a2b63276a132a14361a261a2317621632121306120321072b9b3a792a6a194916472a321a3a2637163ba43b24361326032a231632121303210b3a72163ba4321306120321021a3a26332404263213042b5b263b6436043603232a0b3a776a463a474a3ba43a043a031))).map Grid.toRows)
private def box13229_8_gram23_run0 : Option (Grid 12) := box13229_8_gram23_run0Rows.map Grid.ofRows
private theorem box13229_8_gram23_run0_eq : (box13229_8_gram21_right.bind (run row13229Orientation.signs 32 0xb7a4ba64746363a2b63276a132a14361a261a2317621632121306120321072b9b3a792a6a194916472a321a3a2637163ba43b24361326032a231632121303210b3a72163ba4321306120321021a3a26332404263213042b5b263b6436043603232a0b3a776a463a474a3ba43a043a031)) = box13229_8_gram23_run0 := by decide +kernel

private def box13229_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram23_run0.bind (run row13229Orientation.signs 24 0xb7a4ba64746363a2b63276a132a14361a261a2317621632121306120321072b9b3a792a6a194916472a321a3a2637163))).map Grid.toRows)
private def box13229_8_gram23_run32 : Option (Grid 12) := box13229_8_gram23_run32Rows.map Grid.ofRows
private theorem box13229_8_gram23_run32_eq : (box13229_8_gram23_run0.bind (run row13229Orientation.signs 24 0xb7a4ba64746363a2b63276a132a14361a261a2317621632121306120321072b9b3a792a6a194916472a321a3a2637163)) = box13229_8_gram23_run32 := by decide +kernel

private theorem box13229_8_gram23_run : box13229_8_gram21_right.bind (run row13229Orientation.signs 56 0xb7a4ba64746363a2b63276a132a14361a261a2317621632121306120321072b9b3a792a6a194916472a321a3a2637163ba43b24361326032a231632121303210b3a72163ba4321306120321021a3a26332404263213042b5b263b6436043603232a0b3a776a463a474a3ba43a043a031) = box13229_8_gram23_run32 :=
  run_from_eq row13229Orientation.signs 32 24 0xb7a4ba64746363a2b63276a132a14361a261a2317621632121306120321072b9b3a792a6a194916472a321a3a2637163ba43b24361326032a231632121303210b3a72163ba4321306120321021a3a26332404263213042b5b263b6436043603232a0b3a776a463a474a3ba43a043a031 box13229_8_gram23_run0_eq (box13229_8_gram23_run32_eq)

def box13229_8_gram23 : Tree 12 := .close 56 0xb7a4ba64746363a2b63276a132a14361a261a2317621632121306120321072b9b3a792a6a194916472a321a3a2637163ba43b24361326032a231632121303210b3a72163ba4321306120321021a3a26332404263213042b5b263b6436043603232a0b3a776a463a474a3ba43a043a031
private theorem box13229_8_gram23_checked : box13229_8_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram23_run (by decide +kernel)

def box13229_8_gram21 : Tree 12 := .split 7 0x7463619476a3914393a463a44031 3 10 (-103116809605574) box13229_8_gram22 box13229_8_gram23
private theorem box13229_8_gram21_checked : box13229_8_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram21_run box13229_8_gram21_left_eq box13229_8_gram21_right_eq box13229_8_gram22_checked box13229_8_gram23_checked

private def box13229_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram20_right.bind (run row13229Orientation.signs 7 0x406360323260634063a460434031))).map Grid.toRows)
private def box13229_8_gram24_run0 : Option (Grid 12) := box13229_8_gram24_run0Rows.map Grid.ofRows
private theorem box13229_8_gram24_run0_eq : (box13229_8_gram20_right.bind (run row13229Orientation.signs 7 0x406360323260634063a460434031)) = box13229_8_gram24_run0 := by decide +kernel

private theorem box13229_8_gram24_run : box13229_8_gram20_right.bind (run row13229Orientation.signs 7 0x406360323260634063a460434031) = box13229_8_gram24_run0 :=
  box13229_8_gram24_run0_eq

def box13229_8_gram24 : Tree 12 := .close 7 0x406360323260634063a460434031
private theorem box13229_8_gram24_checked : box13229_8_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram24_run (by decide +kernel)

def box13229_8_gram20 : Tree 12 := .split 2 0x63a4a083 3 4 (43207166452687) box13229_8_gram21 box13229_8_gram24
private theorem box13229_8_gram20_checked : box13229_8_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram20_run box13229_8_gram20_left_eq box13229_8_gram20_right_eq box13229_8_gram21_checked box13229_8_gram24_checked

private def box13229_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram19_right.bind (run row13229Orientation.signs 29 0xa162a1326132a261a23121306120321021a3a26121306120321021a3603221303210a29621a3324042a992a6a296429692a66043a23063a4a031))).map Grid.toRows)
private def box13229_8_gram25_run0 : Option (Grid 12) := box13229_8_gram25_run0Rows.map Grid.ofRows
private theorem box13229_8_gram25_run0_eq : (box13229_8_gram19_right.bind (run row13229Orientation.signs 29 0xa162a1326132a261a23121306120321021a3a26121306120321021a3603221303210a29621a3324042a992a6a296429692a66043a23063a4a031)) = box13229_8_gram25_run0 := by decide +kernel

private theorem box13229_8_gram25_run : box13229_8_gram19_right.bind (run row13229Orientation.signs 29 0xa162a1326132a261a23121306120321021a3a26121306120321021a3603221303210a29621a3324042a992a6a296429692a66043a23063a4a031) = box13229_8_gram25_run0 :=
  box13229_8_gram25_run0_eq

def box13229_8_gram25 : Tree 12 := .close 29 0xa162a1326132a261a23121306120321021a3a26121306120321021a3603221303210a29621a3324042a992a6a296429692a66043a23063a4a031
private theorem box13229_8_gram25_checked : box13229_8_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram25_run (by decide +kernel)

def box13229_8_gram19 : Tree 12 := .split 2 0x63944031 3 10 (-91561698861648) box13229_8_gram20 box13229_8_gram25
private theorem box13229_8_gram19_checked : box13229_8_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram19_run box13229_8_gram19_left_eq box13229_8_gram19_right_eq box13229_8_gram20_checked box13229_8_gram25_checked

private def box13229_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box13229_8_gram26_run0 : Option (Grid 12) := box13229_8_gram26_run0Rows.map Grid.ofRows
private theorem box13229_8_gram26_run0_eq : (box13229_8_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031)) = box13229_8_gram26_run0 := by decide +kernel

private theorem box13229_8_gram26_run : box13229_8_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031) = box13229_8_gram26_run0 :=
  box13229_8_gram26_run0_eq

private def box13229_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram26_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box13229_8_gram26_left : Option (Grid 12) := box13229_8_gram26_leftRows.map Grid.ofRows
private theorem box13229_8_gram26_left_eq : splitChild? row13229Orientation.signs box13229_8_gram26_run0 0 0 3 10 (-91561698861648) false = box13229_8_gram26_left := by decide +kernel

private def box13229_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram26_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box13229_8_gram26_right : Option (Grid 12) := box13229_8_gram26_rightRows.map Grid.ofRows
private theorem box13229_8_gram26_right_eq : splitChild? row13229Orientation.signs box13229_8_gram26_run0 0 0 3 10 (-91561698861648) true = box13229_8_gram26_right := by decide +kernel

private def box13229_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram26_left.bind (run row13229Orientation.signs 8 0x60a3b07363b9b3a763a470a3ba43a031))).map Grid.toRows)
private def box13229_8_gram27_run0 : Option (Grid 12) := box13229_8_gram27_run0Rows.map Grid.ofRows
private theorem box13229_8_gram27_run0_eq : (box13229_8_gram26_left.bind (run row13229Orientation.signs 8 0x60a3b07363b9b3a763a470a3ba43a031)) = box13229_8_gram27_run0 := by decide +kernel

private theorem box13229_8_gram27_run : box13229_8_gram26_left.bind (run row13229Orientation.signs 8 0x60a3b07363b9b3a763a470a3ba43a031) = box13229_8_gram27_run0 :=
  box13229_8_gram27_run0_eq

private def box13229_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram27_run0 0 0 3 4 (85159430561877) false).map Grid.toRows)
private def box13229_8_gram27_left : Option (Grid 12) := box13229_8_gram27_leftRows.map Grid.ofRows
private theorem box13229_8_gram27_left_eq : splitChild? row13229Orientation.signs box13229_8_gram27_run0 0 0 3 4 (85159430561877) false = box13229_8_gram27_left := by decide +kernel

private def box13229_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_8_gram27_run0 0 0 3 4 (85159430561877) true).map Grid.toRows)
private def box13229_8_gram27_right : Option (Grid 12) := box13229_8_gram27_rightRows.map Grid.ofRows
private theorem box13229_8_gram27_right_eq : splitChild? row13229Orientation.signs box13229_8_gram27_run0 0 0 3 4 (85159430561877) true = box13229_8_gram27_right := by decide +kernel

private def box13229_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram27_left.bind (run row13229Orientation.signs 5 0xa3606340a06460434031))).map Grid.toRows)
private def box13229_8_gram28_run0 : Option (Grid 12) := box13229_8_gram28_run0Rows.map Grid.ofRows
private theorem box13229_8_gram28_run0_eq : (box13229_8_gram27_left.bind (run row13229Orientation.signs 5 0xa3606340a06460434031)) = box13229_8_gram28_run0 := by decide +kernel

private theorem box13229_8_gram28_run : box13229_8_gram27_left.bind (run row13229Orientation.signs 5 0xa3606340a06460434031) = box13229_8_gram28_run0 :=
  box13229_8_gram28_run0_eq

def box13229_8_gram28 : Tree 12 := .close 5 0xa3606340a06460434031
private theorem box13229_8_gram28_checked : box13229_8_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box13229_8_gram28_run (by decide +kernel)

private def box13229_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram27_right.bind (run row13229Orientation.signs 10 0xa360634063b9b3a7a0b460b4b6a4ba43b0434031))).map Grid.toRows)
private def box13229_8_gram29_run0 : Option (Grid 12) := box13229_8_gram29_run0Rows.map Grid.ofRows
private theorem box13229_8_gram29_run0_eq : (box13229_8_gram27_right.bind (run row13229Orientation.signs 10 0xa360634063b9b3a7a0b460b4b6a4ba43b0434031)) = box13229_8_gram29_run0 := by decide +kernel

private theorem box13229_8_gram29_run : box13229_8_gram27_right.bind (run row13229Orientation.signs 10 0xa360634063b9b3a7a0b460b4b6a4ba43b0434031) = box13229_8_gram29_run0 :=
  box13229_8_gram29_run0_eq

def box13229_8_gram29 : Tree 12 := .close 10 0xa360634063b9b3a7a0b460b4b6a4ba43b0434031
private theorem box13229_8_gram29_checked : box13229_8_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram29_run (by decide +kernel)

def box13229_8_gram27 : Tree 12 := .split 8 0x60a3b07363b9b3a763a470a3ba43a031 3 4 (85159430561877) box13229_8_gram28 box13229_8_gram29
private theorem box13229_8_gram27_checked : box13229_8_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram27_run box13229_8_gram27_left_eq box13229_8_gram27_right_eq box13229_8_gram28_checked box13229_8_gram29_checked

private def box13229_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram26_right.bind (run row13229Orientation.signs 7 0x432042a9a296429692a6a230a031))).map Grid.toRows)
private def box13229_8_gram30_run0 : Option (Grid 12) := box13229_8_gram30_run0Rows.map Grid.ofRows
private theorem box13229_8_gram30_run0_eq : (box13229_8_gram26_right.bind (run row13229Orientation.signs 7 0x432042a9a296429692a6a230a031)) = box13229_8_gram30_run0 := by decide +kernel

private theorem box13229_8_gram30_run : box13229_8_gram26_right.bind (run row13229Orientation.signs 7 0x432042a9a296429692a6a230a031) = box13229_8_gram30_run0 :=
  box13229_8_gram30_run0_eq

def box13229_8_gram30 : Tree 12 := .close 7 0x432042a9a296429692a6a230a031
private theorem box13229_8_gram30_checked : box13229_8_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram30_run (by decide +kernel)

def box13229_8_gram26 : Tree 12 := .split 2 0xa0414031 3 10 (-91561698861648) box13229_8_gram27 box13229_8_gram30
private theorem box13229_8_gram26_checked : box13229_8_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box13229_8_gram26_run box13229_8_gram26_left_eq box13229_8_gram26_right_eq box13229_8_gram27_checked box13229_8_gram30_checked

def box13229_8_gram18 : Tree 12 := .split 1 0xa083 3 4 (64183298507282) box13229_8_gram19 box13229_8_gram26
private theorem box13229_8_gram18_checked : box13229_8_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram18_run box13229_8_gram18_left_eq box13229_8_gram18_right_eq box13229_8_gram19_checked box13229_8_gram26_checked

private def box13229_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram17_right.bind (run row13229Orientation.signs 18 0x21a661a4619491a2a132a23121303210a29621a32130321092a621a3a230a031a08181a3))).map Grid.toRows)
private def box13229_8_gram31_run0 : Option (Grid 12) := box13229_8_gram31_run0Rows.map Grid.ofRows
private theorem box13229_8_gram31_run0_eq : (box13229_8_gram17_right.bind (run row13229Orientation.signs 18 0x21a661a4619491a2a132a23121303210a29621a32130321092a621a3a230a031a08181a3)) = box13229_8_gram31_run0 := by decide +kernel

private theorem box13229_8_gram31_run : box13229_8_gram17_right.bind (run row13229Orientation.signs 18 0x21a661a4619491a2a132a23121303210a29621a32130321092a621a3a230a031a08181a3) = box13229_8_gram31_run0 :=
  box13229_8_gram31_run0_eq

def box13229_8_gram31 : Tree 12 := .close 18 0x21a661a4619491a2a132a23121303210a29621a32130321092a621a3a230a031a08181a3
private theorem box13229_8_gram31_checked : box13229_8_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram31_run (by decide +kernel)

def box13229_8_gram17 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box13229_8_gram18 box13229_8_gram31
private theorem box13229_8_gram17_checked : box13229_8_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_8_gram17_run box13229_8_gram17_left_eq box13229_8_gram17_right_eq box13229_8_gram18_checked box13229_8_gram31_checked

private def box13229_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_8_gram16_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_8_gram32_run0 : Option (Grid 12) := box13229_8_gram32_run0Rows.map Grid.ofRows
private theorem box13229_8_gram32_run0_eq : (box13229_8_gram16_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_8_gram32_run0 := by decide +kernel

private theorem box13229_8_gram32_run : box13229_8_gram16_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_8_gram32_run0 :=
  box13229_8_gram32_run0_eq

def box13229_8_gram32 : Tree 12 := .close 1 0x3041
private theorem box13229_8_gram32_checked : box13229_8_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_8_gram32_run (by decide +kernel)

def box13229_8_gram16 : Tree 12 := .split 0 0x0 3 4 (106135562616473) box13229_8_gram17 box13229_8_gram32
private theorem box13229_8_gram16_checked : box13229_8_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_8_gram16_run box13229_8_gram16_left_eq box13229_8_gram16_right_eq box13229_8_gram17_checked box13229_8_gram32_checked

def box13229_8_gram0 : Tree 12 := .split 12 0x3210a2962130321092a6a2962130321092a661a4b694a083 3 10 (-114671920349500) box13229_8_gram1 box13229_8_gram16
private theorem box13229_8_gram0_checked : box13229_8_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_8_start = true :=
  Tree.checkToFrom_split_eq box13229_8_gram0_run box13229_8_gram0_left_eq box13229_8_gram0_right_eq box13229_8_gram1_checked box13229_8_gram16_checked

def box13229_8 : CoherenceTree 12 := .box box13229_8_gram0

theorem box13229_8_checked : box13229_8.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13229_8_gram0)
    box13229_8_start_eq box13229_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
