module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11968_10_start : Option (Grid 12) := box11968_10_startRows.map Grid.ofRows
private theorem box11968_10_start_eq : (some (angleStart row11968Pattern row11968Cuts (207482242207841, 207851678114774))) = box11968_10_start := by decide +kernel

private def box11968_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_start.bind (run row11968Orientation.signs 26 0xb592b372b263b372b263b3726170213032767632703260323276b263b3726172763232766173b263659260729762763221303210))).map Grid.toRows)
private def box11968_10_gram0_run0 : Option (Grid 12) := box11968_10_gram0_run0Rows.map Grid.ofRows
private theorem box11968_10_gram0_run0_eq : (box11968_10_start.bind (run row11968Orientation.signs 26 0xb592b372b263b372b263b3726170213032767632703260323276b263b3726172763232766173b263659260729762763221303210)) = box11968_10_gram0_run0 := by decide +kernel

private theorem box11968_10_gram0_run : box11968_10_start.bind (run row11968Orientation.signs 26 0xb592b372b263b372b263b3726170213032767632703260323276b263b3726172763232766173b263659260729762763221303210) = box11968_10_gram0_run0 :=
  box11968_10_gram0_run0_eq

private def box11968_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram0_run0 0 0 5 11 (-106741121913764) false).map Grid.toRows)
private def box11968_10_gram0_left : Option (Grid 12) := box11968_10_gram0_leftRows.map Grid.ofRows
private theorem box11968_10_gram0_left_eq : splitChild? row11968Orientation.signs box11968_10_gram0_run0 0 0 5 11 (-106741121913764) false = box11968_10_gram0_left := by decide +kernel

private def box11968_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram0_run0 0 0 5 11 (-106741121913764) true).map Grid.toRows)
private def box11968_10_gram0_right : Option (Grid 12) := box11968_10_gram0_rightRows.map Grid.ofRows
private theorem box11968_10_gram0_right_eq : splitChild? row11968Orientation.signs box11968_10_gram0_run0 0 0 5 11 (-106741121913764) true = box11968_10_gram0_right := by decide +kernel

private def box11968_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram0_left.bind (run row11968Orientation.signs 10 0xb130b063a7b8b085b37551738753653253b853b7))).map Grid.toRows)
private def box11968_10_gram1_run0 : Option (Grid 12) := box11968_10_gram1_run0Rows.map Grid.ofRows
private theorem box11968_10_gram1_run0_eq : (box11968_10_gram0_left.bind (run row11968Orientation.signs 10 0xb130b063a7b8b085b37551738753653253b853b7)) = box11968_10_gram1_run0 := by decide +kernel

private theorem box11968_10_gram1_run : box11968_10_gram0_left.bind (run row11968Orientation.signs 10 0xb130b063a7b8b085b37551738753653253b853b7) = box11968_10_gram1_run0 :=
  box11968_10_gram1_run0_eq

private def box11968_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram1_run0 0 0 5 6 (98513649186156) false).map Grid.toRows)
private def box11968_10_gram1_left : Option (Grid 12) := box11968_10_gram1_leftRows.map Grid.ofRows
private theorem box11968_10_gram1_left_eq : splitChild? row11968Orientation.signs box11968_10_gram1_run0 0 0 5 6 (98513649186156) false = box11968_10_gram1_left := by decide +kernel

private def box11968_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram1_run0 0 0 5 6 (98513649186156) true).map Grid.toRows)
private def box11968_10_gram1_right : Option (Grid 12) := box11968_10_gram1_rightRows.map Grid.ofRows
private theorem box11968_10_gram1_right_eq : splitChild? row11968Orientation.signs box11968_10_gram1_run0 0 0 5 6 (98513649186156) true = box11968_10_gram1_right := by decide +kernel

private def box11968_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram1_left.bind (run row11968Orientation.signs 32 0x51baa1b751b7a7b5b1a5a1945163917261725362b132713251322130a7b853b863982197b596b986b27672953285a975b875b375b9659765936582659783876353628732763265326398b5969586328593658265))).map Grid.toRows)
private def box11968_10_gram2_run0 : Option (Grid 12) := box11968_10_gram2_run0Rows.map Grid.ofRows
private theorem box11968_10_gram2_run0_eq : (box11968_10_gram1_left.bind (run row11968Orientation.signs 32 0x51baa1b751b7a7b5b1a5a1945163917261725362b132713251322130a7b853b863982197b596b986b27672953285a975b875b375b9659765936582659783876353628732763265326398b5969586328593658265)) = box11968_10_gram2_run0 := by decide +kernel

private def box11968_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram2_run0.bind (run row11968Orientation.signs 10 0x51baa1b751b7a7b5b1a5a1945163917261725362))).map Grid.toRows)
private def box11968_10_gram2_run32 : Option (Grid 12) := box11968_10_gram2_run32Rows.map Grid.ofRows
private theorem box11968_10_gram2_run32_eq : (box11968_10_gram2_run0.bind (run row11968Orientation.signs 10 0x51baa1b751b7a7b5b1a5a1945163917261725362)) = box11968_10_gram2_run32 := by decide +kernel

private theorem box11968_10_gram2_run : box11968_10_gram1_left.bind (run row11968Orientation.signs 42 0x51baa1b751b7a7b5b1a5a1945163917261725362b132713251322130a7b853b863982197b596b986b27672953285a975b875b375b9659765936582659783876353628732763265326398b5969586328593658265) = box11968_10_gram2_run32 :=
  run_from_eq row11968Orientation.signs 32 10 0x51baa1b751b7a7b5b1a5a1945163917261725362b132713251322130a7b853b863982197b596b986b27672953285a975b875b375b9659765936582659783876353628732763265326398b5969586328593658265 box11968_10_gram2_run0_eq (box11968_10_gram2_run32_eq)

def box11968_10_gram2 : Tree 12 := .close 42 0x51baa1b751b7a7b5b1a5a1945163917261725362b132713251322130a7b853b863982197b596b986b27672953285a975b875b375b9659765936582659783876353628732763265326398b5969586328593658265
private theorem box11968_10_gram2_checked : box11968_10_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11968_10_gram2_run (by decide +kernel)

private def box11968_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram1_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_10_gram3_run0 : Option (Grid 12) := box11968_10_gram3_run0Rows.map Grid.ofRows
private theorem box11968_10_gram3_run0_eq : (box11968_10_gram1_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_10_gram3_run0 := by decide +kernel

private theorem box11968_10_gram3_run : box11968_10_gram1_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_10_gram3_run0 :=
  box11968_10_gram3_run0_eq

def box11968_10_gram3 : Tree 12 := .close 1 0xb065
private theorem box11968_10_gram3_checked : box11968_10_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11968_10_gram3_run (by decide +kernel)

def box11968_10_gram1 : Tree 12 := .split 10 0xb130b063a7b8b085b37551738753653253b853b7 5 6 (98513649186156) box11968_10_gram2 box11968_10_gram3
private theorem box11968_10_gram1_checked : box11968_10_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_10_gram1_run box11968_10_gram1_left_eq box11968_10_gram1_right_eq box11968_10_gram2_checked box11968_10_gram3_checked

private theorem box11968_10_gram4_run : box11968_10_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_10_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_10_gram0_right

private def box11968_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram0_right 0 0 5 6 (129477731668083) false).map Grid.toRows)
private def box11968_10_gram4_left : Option (Grid 12) := box11968_10_gram4_leftRows.map Grid.ofRows
private theorem box11968_10_gram4_left_eq : splitChild? row11968Orientation.signs box11968_10_gram0_right 0 0 5 6 (129477731668083) false = box11968_10_gram4_left := by decide +kernel

private def box11968_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram0_right 0 0 5 6 (129477731668083) true).map Grid.toRows)
private def box11968_10_gram4_right : Option (Grid 12) := box11968_10_gram4_rightRows.map Grid.ofRows
private theorem box11968_10_gram4_right_eq : splitChild? row11968Orientation.signs box11968_10_gram0_right 0 0 5 6 (129477731668083) true = box11968_10_gram4_right := by decide +kernel

private def box11968_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram4_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_10_gram5_run0 : Option (Grid 12) := box11968_10_gram5_run0Rows.map Grid.ofRows
private theorem box11968_10_gram5_run0_eq : (box11968_10_gram4_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_10_gram5_run0 := by decide +kernel

private theorem box11968_10_gram5_run : box11968_10_gram4_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_10_gram5_run0 :=
  box11968_10_gram5_run0_eq

private def box11968_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram5_run0 0 0 5 11 (-65573420389007) false).map Grid.toRows)
private def box11968_10_gram5_left : Option (Grid 12) := box11968_10_gram5_leftRows.map Grid.ofRows
private theorem box11968_10_gram5_left_eq : splitChild? row11968Orientation.signs box11968_10_gram5_run0 0 0 5 11 (-65573420389007) false = box11968_10_gram5_left := by decide +kernel

private def box11968_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram5_run0 0 0 5 11 (-65573420389007) true).map Grid.toRows)
private def box11968_10_gram5_right : Option (Grid 12) := box11968_10_gram5_rightRows.map Grid.ofRows
private theorem box11968_10_gram5_right_eq : splitChild? row11968Orientation.signs box11968_10_gram5_run0 0 0 5 11 (-65573420389007) true = box11968_10_gram5_right := by decide +kernel

private def box11968_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram5_left.bind (run row11968Orientation.signs 3 0x917297329365))).map Grid.toRows)
private def box11968_10_gram6_run0 : Option (Grid 12) := box11968_10_gram6_run0Rows.map Grid.ofRows
private theorem box11968_10_gram6_run0_eq : (box11968_10_gram5_left.bind (run row11968Orientation.signs 3 0x917297329365)) = box11968_10_gram6_run0 := by decide +kernel

private theorem box11968_10_gram6_run : box11968_10_gram5_left.bind (run row11968Orientation.signs 3 0x917297329365) = box11968_10_gram6_run0 :=
  box11968_10_gram6_run0_eq

private def box11968_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram6_run0 0 0 5 6 (91454273992237) false).map Grid.toRows)
private def box11968_10_gram6_left : Option (Grid 12) := box11968_10_gram6_leftRows.map Grid.ofRows
private theorem box11968_10_gram6_left_eq : splitChild? row11968Orientation.signs box11968_10_gram6_run0 0 0 5 6 (91454273992237) false = box11968_10_gram6_left := by decide +kernel

private def box11968_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram6_run0 0 0 5 6 (91454273992237) true).map Grid.toRows)
private def box11968_10_gram6_right : Option (Grid 12) := box11968_10_gram6_rightRows.map Grid.ofRows
private theorem box11968_10_gram6_right_eq : splitChild? row11968Orientation.signs box11968_10_gram6_run0 0 0 5 6 (91454273992237) true = box11968_10_gram6_right := by decide +kernel

private def box11968_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram6_left.bind (run row11968Orientation.signs 30 0x107371927132703270919071903197212130219772957285328597658265978376838763908287326532913263985386928632869365826595625362))).map Grid.toRows)
private def box11968_10_gram7_run0 : Option (Grid 12) := box11968_10_gram7_run0Rows.map Grid.ofRows
private theorem box11968_10_gram7_run0_eq : (box11968_10_gram6_left.bind (run row11968Orientation.signs 30 0x107371927132703270919071903197212130219772957285328597658265978376838763908287326532913263985386928632869365826595625362)) = box11968_10_gram7_run0 := by decide +kernel

private theorem box11968_10_gram7_run : box11968_10_gram6_left.bind (run row11968Orientation.signs 30 0x107371927132703270919071903197212130219772957285328597658265978376838763908287326532913263985386928632869365826595625362) = box11968_10_gram7_run0 :=
  box11968_10_gram7_run0_eq

def box11968_10_gram7 : Tree 12 := .close 30 0x107371927132703270919071903197212130219772957285328597658265978376838763908287326532913263985386928632869365826595625362
private theorem box11968_10_gram7_checked : box11968_10_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box11968_10_gram7_run (by decide +kernel)

private def box11968_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265))).map Grid.toRows)
private def box11968_10_gram8_run0 : Option (Grid 12) := box11968_10_gram8_run0Rows.map Grid.ofRows
private theorem box11968_10_gram8_run0_eq : (box11968_10_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265)) = box11968_10_gram8_run0 := by decide +kernel

private theorem box11968_10_gram8_run : box11968_10_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265) = box11968_10_gram8_run0 :=
  box11968_10_gram8_run0_eq

private def box11968_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram8_run0 0 0 5 11 (-86157271151386) false).map Grid.toRows)
private def box11968_10_gram8_left : Option (Grid 12) := box11968_10_gram8_leftRows.map Grid.ofRows
private theorem box11968_10_gram8_left_eq : splitChild? row11968Orientation.signs box11968_10_gram8_run0 0 0 5 11 (-86157271151386) false = box11968_10_gram8_left := by decide +kernel

private def box11968_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram8_run0 0 0 5 11 (-86157271151386) true).map Grid.toRows)
private def box11968_10_gram8_right : Option (Grid 12) := box11968_10_gram8_rightRows.map Grid.ofRows
private theorem box11968_10_gram8_right_eq : splitChild? row11968Orientation.signs box11968_10_gram8_run0 0 0 5 11 (-86157271151386) true = box11968_10_gram8_right := by decide +kernel

private def box11968_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5))).map Grid.toRows)
private def box11968_10_gram9_run0 : Option (Grid 12) := box11968_10_gram9_run0Rows.map Grid.ofRows
private theorem box11968_10_gram9_run0_eq : (box11968_10_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5)) = box11968_10_gram9_run0 := by decide +kernel

private theorem box11968_10_gram9_run : box11968_10_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5) = box11968_10_gram9_run0 :=
  box11968_10_gram9_run0_eq

private def box11968_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram9_run0 0 0 5 6 (110466002830160) false).map Grid.toRows)
private def box11968_10_gram9_left : Option (Grid 12) := box11968_10_gram9_leftRows.map Grid.ofRows
private theorem box11968_10_gram9_left_eq : splitChild? row11968Orientation.signs box11968_10_gram9_run0 0 0 5 6 (110466002830160) false = box11968_10_gram9_left := by decide +kernel

private def box11968_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram9_run0 0 0 5 6 (110466002830160) true).map Grid.toRows)
private def box11968_10_gram9_right : Option (Grid 12) := box11968_10_gram9_rightRows.map Grid.ofRows
private theorem box11968_10_gram9_right_eq : splitChild? row11968Orientation.signs box11968_10_gram9_run0 0 0 5 6 (110466002830160) true = box11968_10_gram9_right := by decide +kernel

private def box11968_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram9_left.bind (run row11968Orientation.signs 13 0x91a4a172917221977285a9759765973287329586928693658265))).map Grid.toRows)
private def box11968_10_gram10_run0 : Option (Grid 12) := box11968_10_gram10_run0Rows.map Grid.ofRows
private theorem box11968_10_gram10_run0_eq : (box11968_10_gram9_left.bind (run row11968Orientation.signs 13 0x91a4a172917221977285a9759765973287329586928693658265)) = box11968_10_gram10_run0 := by decide +kernel

private theorem box11968_10_gram10_run : box11968_10_gram9_left.bind (run row11968Orientation.signs 13 0x91a4a172917221977285a9759765973287329586928693658265) = box11968_10_gram10_run0 :=
  box11968_10_gram10_run0_eq

def box11968_10_gram10 : Tree 12 := .close 13 0x91a4a172917221977285a9759765973287329586928693658265
private theorem box11968_10_gram10_checked : box11968_10_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box11968_10_gram10_run (by decide +kernel)

private def box11968_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram9_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265))).map Grid.toRows)
private def box11968_10_gram11_run0 : Option (Grid 12) := box11968_10_gram11_run0Rows.map Grid.ofRows
private theorem box11968_10_gram11_run0_eq : (box11968_10_gram9_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265)) = box11968_10_gram11_run0 := by decide +kernel

private theorem box11968_10_gram11_run : box11968_10_gram9_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265) = box11968_10_gram11_run0 :=
  box11968_10_gram11_run0_eq

def box11968_10_gram11 : Tree 12 := .close 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265
private theorem box11968_10_gram11_checked : box11968_10_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_10_gram11_run (by decide +kernel)

def box11968_10_gram9 : Tree 12 := .split 3 0xa7b587b5a2b5 5 6 (110466002830160) box11968_10_gram10 box11968_10_gram11
private theorem box11968_10_gram9_checked : box11968_10_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_10_gram9_run box11968_10_gram9_left_eq box11968_10_gram9_right_eq box11968_10_gram10_checked box11968_10_gram11_checked

private def box11968_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram8_right.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5))).map Grid.toRows)
private def box11968_10_gram12_run0 : Option (Grid 12) := box11968_10_gram12_run0Rows.map Grid.ofRows
private theorem box11968_10_gram12_run0_eq : (box11968_10_gram8_right.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5)) = box11968_10_gram12_run0 := by decide +kernel

private theorem box11968_10_gram12_run : box11968_10_gram8_right.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5) = box11968_10_gram12_run0 :=
  box11968_10_gram12_run0_eq

private def box11968_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram12_run0 0 0 5 6 (110466002830160) false).map Grid.toRows)
private def box11968_10_gram12_left : Option (Grid 12) := box11968_10_gram12_leftRows.map Grid.ofRows
private theorem box11968_10_gram12_left_eq : splitChild? row11968Orientation.signs box11968_10_gram12_run0 0 0 5 6 (110466002830160) false = box11968_10_gram12_left := by decide +kernel

private def box11968_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram12_run0 0 0 5 6 (110466002830160) true).map Grid.toRows)
private def box11968_10_gram12_right : Option (Grid 12) := box11968_10_gram12_rightRows.map Grid.ofRows
private theorem box11968_10_gram12_right_eq : splitChild? row11968Orientation.signs box11968_10_gram12_run0 0 0 5 6 (110466002830160) true = box11968_10_gram12_right := by decide +kernel

private def box11968_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram12_left.bind (run row11968Orientation.signs 27 0x61a76197976591a4a194a17291727632713297212130321021977285a97597659783873295869286a6b5a2b5b2858765936582655362))).map Grid.toRows)
private def box11968_10_gram13_run0 : Option (Grid 12) := box11968_10_gram13_run0Rows.map Grid.ofRows
private theorem box11968_10_gram13_run0_eq : (box11968_10_gram12_left.bind (run row11968Orientation.signs 27 0x61a76197976591a4a194a17291727632713297212130321021977285a97597659783873295869286a6b5a2b5b2858765936582655362)) = box11968_10_gram13_run0 := by decide +kernel

private theorem box11968_10_gram13_run : box11968_10_gram12_left.bind (run row11968Orientation.signs 27 0x61a76197976591a4a194a17291727632713297212130321021977285a97597659783873295869286a6b5a2b5b2858765936582655362) = box11968_10_gram13_run0 :=
  box11968_10_gram13_run0_eq

def box11968_10_gram13 : Tree 12 := .close 27 0x61a76197976591a4a194a17291727632713297212130321021977285a97597659783873295869286a6b5a2b5b2858765936582655362
private theorem box11968_10_gram13_checked : box11968_10_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box11968_10_gram13_run (by decide +kernel)

private def box11968_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram12_right.bind (run row11968Orientation.signs 28 0x91a4a1838163a321639861a7a975a3759365a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265))).map Grid.toRows)
private def box11968_10_gram14_run0 : Option (Grid 12) := box11968_10_gram14_run0Rows.map Grid.ofRows
private theorem box11968_10_gram14_run0_eq : (box11968_10_gram12_right.bind (run row11968Orientation.signs 28 0x91a4a1838163a321639861a7a975a3759365a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265)) = box11968_10_gram14_run0 := by decide +kernel

private theorem box11968_10_gram14_run : box11968_10_gram12_right.bind (run row11968Orientation.signs 28 0x91a4a1838163a321639861a7a975a3759365a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265) = box11968_10_gram14_run0 :=
  box11968_10_gram14_run0_eq

def box11968_10_gram14 : Tree 12 := .close 28 0x91a4a1838163a321639861a7a975a3759365a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265
private theorem box11968_10_gram14_checked : box11968_10_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11968_10_gram14_run (by decide +kernel)

def box11968_10_gram12 : Tree 12 := .split 3 0xa7b587b5a2b5 5 6 (110466002830160) box11968_10_gram13 box11968_10_gram14
private theorem box11968_10_gram12_checked : box11968_10_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_10_gram12_run box11968_10_gram12_left_eq box11968_10_gram12_right_eq box11968_10_gram13_checked box11968_10_gram14_checked

def box11968_10_gram8 : Tree 12 := .split 3 0x873253768265 5 11 (-86157271151386) box11968_10_gram9 box11968_10_gram12
private theorem box11968_10_gram8_checked : box11968_10_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11968_10_gram8_run box11968_10_gram8_left_eq box11968_10_gram8_right_eq box11968_10_gram9_checked box11968_10_gram12_checked

def box11968_10_gram6 : Tree 12 := .split 3 0x917297329365 5 6 (91454273992237) box11968_10_gram7 box11968_10_gram8
private theorem box11968_10_gram6_checked : box11968_10_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11968_10_gram6_run box11968_10_gram6_left_eq box11968_10_gram6_right_eq box11968_10_gram7_checked box11968_10_gram8_checked

private def box11968_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram5_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5))).map Grid.toRows)
private def box11968_10_gram15_run0 : Option (Grid 12) := box11968_10_gram15_run0Rows.map Grid.ofRows
private theorem box11968_10_gram15_run0_eq : (box11968_10_gram5_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5)) = box11968_10_gram15_run0 := by decide +kernel

private theorem box11968_10_gram15_run : box11968_10_gram5_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5) = box11968_10_gram15_run0 :=
  box11968_10_gram15_run0_eq

def box11968_10_gram15 : Tree 12 := .close 2 0xb5a7a7b5
private theorem box11968_10_gram15_checked : box11968_10_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_10_gram15_run (by decide +kernel)

def box11968_10_gram5 : Tree 12 := .split 1 0x5362 5 11 (-65573420389007) box11968_10_gram6 box11968_10_gram15
private theorem box11968_10_gram5_checked : box11968_10_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11968_10_gram5_run box11968_10_gram5_left_eq box11968_10_gram5_right_eq box11968_10_gram6_checked box11968_10_gram15_checked

private def box11968_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram4_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_10_gram16_run0 : Option (Grid 12) := box11968_10_gram16_run0Rows.map Grid.ofRows
private theorem box11968_10_gram16_run0_eq : (box11968_10_gram4_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_10_gram16_run0 := by decide +kernel

private theorem box11968_10_gram16_run : box11968_10_gram4_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_10_gram16_run0 :=
  box11968_10_gram16_run0_eq

private def box11968_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram16_run0 0 0 5 11 (-65573420389007) false).map Grid.toRows)
private def box11968_10_gram16_left : Option (Grid 12) := box11968_10_gram16_leftRows.map Grid.ofRows
private theorem box11968_10_gram16_left_eq : splitChild? row11968Orientation.signs box11968_10_gram16_run0 0 0 5 11 (-65573420389007) false = box11968_10_gram16_left := by decide +kernel

private def box11968_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram16_run0 0 0 5 11 (-65573420389007) true).map Grid.toRows)
private def box11968_10_gram16_right : Option (Grid 12) := box11968_10_gram16_rightRows.map Grid.ofRows
private theorem box11968_10_gram16_right_eq : splitChild? row11968Orientation.signs box11968_10_gram16_run0 0 0 5 11 (-65573420389007) true = box11968_10_gram16_right := by decide +kernel

private theorem box11968_10_gram17_run : box11968_10_gram16_left.bind (run row11968Orientation.signs 0 0x0) = box11968_10_gram16_left :=
  run_from_zero row11968Orientation.signs 0 box11968_10_gram16_left

private def box11968_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram16_left 0 0 5 6 (152371098395951) false).map Grid.toRows)
private def box11968_10_gram17_left : Option (Grid 12) := box11968_10_gram17_leftRows.map Grid.ofRows
private theorem box11968_10_gram17_left_eq : splitChild? row11968Orientation.signs box11968_10_gram16_left 0 0 5 6 (152371098395951) false = box11968_10_gram17_left := by decide +kernel

private def box11968_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram16_left 0 0 5 6 (152371098395951) true).map Grid.toRows)
private def box11968_10_gram17_right : Option (Grid 12) := box11968_10_gram17_rightRows.map Grid.ofRows
private theorem box11968_10_gram17_right_eq : splitChild? row11968Orientation.signs box11968_10_gram16_left 0 0 5 6 (152371098395951) true = box11968_10_gram17_right := by decide +kernel

private def box11968_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram17_left.bind (run row11968Orientation.signs 7 0xb896b96587329586928682655362))).map Grid.toRows)
private def box11968_10_gram18_run0 : Option (Grid 12) := box11968_10_gram18_run0Rows.map Grid.ofRows
private theorem box11968_10_gram18_run0_eq : (box11968_10_gram17_left.bind (run row11968Orientation.signs 7 0xb896b96587329586928682655362)) = box11968_10_gram18_run0 := by decide +kernel

private theorem box11968_10_gram18_run : box11968_10_gram17_left.bind (run row11968Orientation.signs 7 0xb896b96587329586928682655362) = box11968_10_gram18_run0 :=
  box11968_10_gram18_run0_eq

private def box11968_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram18_run0 0 0 5 11 (-85277699560482) false).map Grid.toRows)
private def box11968_10_gram18_left : Option (Grid 12) := box11968_10_gram18_leftRows.map Grid.ofRows
private theorem box11968_10_gram18_left_eq : splitChild? row11968Orientation.signs box11968_10_gram18_run0 0 0 5 11 (-85277699560482) false = box11968_10_gram18_left := by decide +kernel

private def box11968_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_10_gram18_run0 0 0 5 11 (-85277699560482) true).map Grid.toRows)
private def box11968_10_gram18_right : Option (Grid 12) := box11968_10_gram18_rightRows.map Grid.ofRows
private theorem box11968_10_gram18_right_eq : splitChild? row11968Orientation.signs box11968_10_gram18_run0 0 0 5 11 (-85277699560482) true = box11968_10_gram18_right := by decide +kernel

private def box11968_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram18_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_10_gram19_run0 : Option (Grid 12) := box11968_10_gram19_run0Rows.map Grid.ofRows
private theorem box11968_10_gram19_run0_eq : (box11968_10_gram18_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_10_gram19_run0 := by decide +kernel

private theorem box11968_10_gram19_run : box11968_10_gram18_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_10_gram19_run0 :=
  box11968_10_gram19_run0_eq

def box11968_10_gram19 : Tree 12 := .close 1 0xb065
private theorem box11968_10_gram19_checked : box11968_10_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box11968_10_gram19_run (by decide +kernel)

private def box11968_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram18_right.bind (run row11968Orientation.signs 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5))).map Grid.toRows)
private def box11968_10_gram20_run0 : Option (Grid 12) := box11968_10_gram20_run0Rows.map Grid.ofRows
private theorem box11968_10_gram20_run0_eq : (box11968_10_gram18_right.bind (run row11968Orientation.signs 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5)) = box11968_10_gram20_run0 := by decide +kernel

private theorem box11968_10_gram20_run : box11968_10_gram18_right.bind (run row11968Orientation.signs 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5) = box11968_10_gram20_run0 :=
  box11968_10_gram20_run0_eq

def box11968_10_gram20 : Tree 12 := .close 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5
private theorem box11968_10_gram20_checked : box11968_10_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box11968_10_gram20_run (by decide +kernel)

def box11968_10_gram18 : Tree 12 := .split 7 0xb896b96587329586928682655362 5 11 (-85277699560482) box11968_10_gram19 box11968_10_gram20
private theorem box11968_10_gram18_checked : box11968_10_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box11968_10_gram18_run box11968_10_gram18_left_eq box11968_10_gram18_right_eq box11968_10_gram19_checked box11968_10_gram20_checked

private def box11968_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram17_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_10_gram21_run0 : Option (Grid 12) := box11968_10_gram21_run0Rows.map Grid.ofRows
private theorem box11968_10_gram21_run0_eq : (box11968_10_gram17_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_10_gram21_run0 := by decide +kernel

private theorem box11968_10_gram21_run : box11968_10_gram17_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_10_gram21_run0 :=
  box11968_10_gram21_run0_eq

def box11968_10_gram21 : Tree 12 := .close 1 0xb065
private theorem box11968_10_gram21_checked : box11968_10_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box11968_10_gram21_run (by decide +kernel)

def box11968_10_gram17 : Tree 12 := .split 0 0x0 5 6 (152371098395951) box11968_10_gram18 box11968_10_gram21
private theorem box11968_10_gram17_checked : box11968_10_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box11968_10_gram17_run box11968_10_gram17_left_eq box11968_10_gram17_right_eq box11968_10_gram18_checked box11968_10_gram21_checked

private def box11968_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_10_gram16_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5))).map Grid.toRows)
private def box11968_10_gram22_run0 : Option (Grid 12) := box11968_10_gram22_run0Rows.map Grid.ofRows
private theorem box11968_10_gram22_run0_eq : (box11968_10_gram16_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5)) = box11968_10_gram22_run0 := by decide +kernel

private theorem box11968_10_gram22_run : box11968_10_gram16_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5) = box11968_10_gram22_run0 :=
  box11968_10_gram22_run0_eq

def box11968_10_gram22 : Tree 12 := .close 2 0xb5a7a7b5
private theorem box11968_10_gram22_checked : box11968_10_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_10_gram22_run (by decide +kernel)

def box11968_10_gram16 : Tree 12 := .split 1 0x5376 5 11 (-65573420389007) box11968_10_gram17 box11968_10_gram22
private theorem box11968_10_gram16_checked : box11968_10_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11968_10_gram16_run box11968_10_gram16_left_eq box11968_10_gram16_right_eq box11968_10_gram17_checked box11968_10_gram22_checked

def box11968_10_gram4 : Tree 12 := .split 0 0x0 5 6 (129477731668083) box11968_10_gram5 box11968_10_gram16
private theorem box11968_10_gram4_checked : box11968_10_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_10_gram4_run box11968_10_gram4_left_eq box11968_10_gram4_right_eq box11968_10_gram5_checked box11968_10_gram16_checked

def box11968_10_gram0 : Tree 12 := .split 26 0xb592b372b263b372b263b3726170213032767632703260323276b263b3726172763232766173b263659260729762763221303210 5 11 (-106741121913764) box11968_10_gram1 box11968_10_gram4
private theorem box11968_10_gram0_checked : box11968_10_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_10_start = true :=
  Tree.checkToFrom_split_eq box11968_10_gram0_run box11968_10_gram0_left_eq box11968_10_gram0_right_eq box11968_10_gram1_checked box11968_10_gram4_checked

def box11968_10 : CoherenceTree 12 := .box box11968_10_gram0

theorem box11968_10_checked : box11968_10.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11968_10_gram0)
    box11968_10_start_eq box11968_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
