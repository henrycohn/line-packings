module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12138_7_start : Option (Grid 12) := box12138_7_startRows.map Grid.ofRows
private theorem box12138_7_start_eq : (some (angleStart row12138Pattern row12138Cuts (207851678114774, 208221114021707))) = box12138_7_start := by decide +kernel

private def box12138_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_start.bind (run row12138Orientation.signs 28 0x927140314310649772b6b276967140316120431072b69031403121303210439193712130321064a761a786b592b5b194a9749174b083b173))).map Grid.toRows)
private def box12138_7_gram0_run0 : Option (Grid 12) := box12138_7_gram0_run0Rows.map Grid.ofRows
private theorem box12138_7_gram0_run0_eq : (box12138_7_start.bind (run row12138Orientation.signs 28 0x927140314310649772b6b276967140316120431072b69031403121303210439193712130321064a761a786b592b5b194a9749174b083b173)) = box12138_7_gram0_run0 := by decide +kernel

private theorem box12138_7_gram0_run : box12138_7_start.bind (run row12138Orientation.signs 28 0x927140314310649772b6b276967140316120431072b69031403121303210439193712130321064a761a786b592b5b194a9749174b083b173) = box12138_7_gram0_run0 :=
  box12138_7_gram0_run0_eq

private def box12138_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram0_run0 0 0 8 10 (-115052523533645) false).map Grid.toRows)
private def box12138_7_gram0_left : Option (Grid 12) := box12138_7_gram0_leftRows.map Grid.ofRows
private theorem box12138_7_gram0_left_eq : splitChild? row12138Orientation.signs box12138_7_gram0_run0 0 0 8 10 (-115052523533645) false = box12138_7_gram0_left := by decide +kernel

private def box12138_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram0_run0 0 0 8 10 (-115052523533645) true).map Grid.toRows)
private def box12138_7_gram0_right : Option (Grid 12) := box12138_7_gram0_rightRows.map Grid.ofRows
private theorem box12138_7_gram0_right_eq : splitChild? row12138Orientation.signs box12138_7_gram0_run0 0 0 8 10 (-115052523533645) true = box12138_7_gram0_right := by decide +kernel

private def box12138_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram0_left.bind (run row12138Orientation.signs 32 0x436063406430431040b864a860b7b8a763a7a387638787b670b684a6b076b08460848674a86480738491708140818741864064bab4a8b8a787b684a6819460848674849140818741864084a686a481946084917440318640431086ba74ba64bab4a884a686a440314310))).map Grid.toRows)
private def box12138_7_gram1_run0 : Option (Grid 12) := box12138_7_gram1_run0Rows.map Grid.ofRows
private theorem box12138_7_gram1_run0_eq : (box12138_7_gram0_left.bind (run row12138Orientation.signs 32 0x436063406430431040b864a860b7b8a763a7a387638787b670b684a6b076b08460848674a86480738491708140818741864064bab4a8b8a787b684a6819460848674849140818741864084a686a481946084917440318640431086ba74ba64bab4a884a686a440314310)) = box12138_7_gram1_run0 := by decide +kernel

private def box12138_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram1_run0.bind (run row12138Orientation.signs 21 0x436063406430431040b864a860b7b8a763a7a387638787b670b684a6b076b08460848674a86480738491))).map Grid.toRows)
private def box12138_7_gram1_run32 : Option (Grid 12) := box12138_7_gram1_run32Rows.map Grid.ofRows
private theorem box12138_7_gram1_run32_eq : (box12138_7_gram1_run0.bind (run row12138Orientation.signs 21 0x436063406430431040b864a860b7b8a763a7a387638787b670b684a6b076b08460848674a86480738491)) = box12138_7_gram1_run32 := by decide +kernel

private theorem box12138_7_gram1_run : box12138_7_gram0_left.bind (run row12138Orientation.signs 53 0x436063406430431040b864a860b7b8a763a7a387638787b670b684a6b076b08460848674a86480738491708140818741864064bab4a8b8a787b684a6819460848674849140818741864084a686a481946084917440318640431086ba74ba64bab4a884a686a440314310) = box12138_7_gram1_run32 :=
  run_from_eq row12138Orientation.signs 32 21 0x436063406430431040b864a860b7b8a763a7a387638787b670b684a6b076b08460848674a86480738491708140818741864064bab4a8b8a787b684a6819460848674849140818741864084a686a481946084917440318640431086ba74ba64bab4a884a686a440314310 box12138_7_gram1_run0_eq (box12138_7_gram1_run32_eq)

def box12138_7_gram1 : Tree 12 := .close 53 0x436063406430431040b864a860b7b8a763a7a387638787b670b684a6b076b08460848674a86480738491708140818741864064bab4a8b8a787b684a6819460848674849140818741864084a686a481946084917440318640431086ba74ba64bab4a884a686a440314310
private theorem box12138_7_gram1_checked : box12138_7_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box12138_7_gram1_run (by decide +kernel)

private def box12138_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram0_right.bind (run row12138Orientation.signs 4 0x4031431040314310))).map Grid.toRows)
private def box12138_7_gram2_run0 : Option (Grid 12) := box12138_7_gram2_run0Rows.map Grid.ofRows
private theorem box12138_7_gram2_run0_eq : (box12138_7_gram0_right.bind (run row12138Orientation.signs 4 0x4031431040314310)) = box12138_7_gram2_run0 := by decide +kernel

private theorem box12138_7_gram2_run : box12138_7_gram0_right.bind (run row12138Orientation.signs 4 0x4031431040314310) = box12138_7_gram2_run0 :=
  box12138_7_gram2_run0_eq

private def box12138_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram2_run0 0 0 8 11 (-114831520443999) false).map Grid.toRows)
private def box12138_7_gram2_left : Option (Grid 12) := box12138_7_gram2_leftRows.map Grid.ofRows
private theorem box12138_7_gram2_left_eq : splitChild? row12138Orientation.signs box12138_7_gram2_run0 0 0 8 11 (-114831520443999) false = box12138_7_gram2_left := by decide +kernel

private def box12138_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram2_run0 0 0 8 11 (-114831520443999) true).map Grid.toRows)
private def box12138_7_gram2_right : Option (Grid 12) := box12138_7_gram2_rightRows.map Grid.ofRows
private theorem box12138_7_gram2_right_eq : splitChild? row12138Orientation.signs box12138_7_gram2_run0 0 0 8 11 (-114831520443999) true = box12138_7_gram2_right := by decide +kernel

private def box12138_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram2_left.bind (run row12138Orientation.signs 5 0x984184b981b9b4a8b8a7))).map Grid.toRows)
private def box12138_7_gram3_run0 : Option (Grid 12) := box12138_7_gram3_run0Rows.map Grid.ofRows
private theorem box12138_7_gram3_run0_eq : (box12138_7_gram2_left.bind (run row12138Orientation.signs 5 0x984184b981b9b4a8b8a7)) = box12138_7_gram3_run0 := by decide +kernel

private theorem box12138_7_gram3_run : box12138_7_gram2_left.bind (run row12138Orientation.signs 5 0x984184b981b9b4a8b8a7) = box12138_7_gram3_run0 :=
  box12138_7_gram3_run0_eq

def box12138_7_gram3 : Tree 12 := .close 5 0x984184b981b9b4a8b8a7
private theorem box12138_7_gram3_checked : box12138_7_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box12138_7_gram3_run (by decide +kernel)

private theorem box12138_7_gram4_run : box12138_7_gram2_right.bind (run row12138Orientation.signs 0 0x0) = box12138_7_gram2_right :=
  run_from_zero row12138Orientation.signs 0 box12138_7_gram2_right

private def box12138_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram2_right 0 0 8 10 (-70274246969372) false).map Grid.toRows)
private def box12138_7_gram4_left : Option (Grid 12) := box12138_7_gram4_leftRows.map Grid.ofRows
private theorem box12138_7_gram4_left_eq : splitChild? row12138Orientation.signs box12138_7_gram2_right 0 0 8 10 (-70274246969372) false = box12138_7_gram4_left := by decide +kernel

private def box12138_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram2_right 0 0 8 10 (-70274246969372) true).map Grid.toRows)
private def box12138_7_gram4_right : Option (Grid 12) := box12138_7_gram4_rightRows.map Grid.ofRows
private theorem box12138_7_gram4_right_eq : splitChild? row12138Orientation.signs box12138_7_gram2_right 0 0 8 10 (-70274246969372) true = box12138_7_gram4_right := by decide +kernel

private def box12138_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba))).map Grid.toRows)
private def box12138_7_gram5_run0 : Option (Grid 12) := box12138_7_gram5_run0Rows.map Grid.ofRows
private theorem box12138_7_gram5_run0_eq : (box12138_7_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba)) = box12138_7_gram5_run0 := by decide +kernel

private theorem box12138_7_gram5_run : box12138_7_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba) = box12138_7_gram5_run0 :=
  box12138_7_gram5_run0_eq

private def box12138_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram5_run0 0 0 8 11 (-70163745424549) false).map Grid.toRows)
private def box12138_7_gram5_left : Option (Grid 12) := box12138_7_gram5_leftRows.map Grid.ofRows
private theorem box12138_7_gram5_left_eq : splitChild? row12138Orientation.signs box12138_7_gram5_run0 0 0 8 11 (-70163745424549) false = box12138_7_gram5_left := by decide +kernel

private def box12138_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram5_run0 0 0 8 11 (-70163745424549) true).map Grid.toRows)
private def box12138_7_gram5_right : Option (Grid 12) := box12138_7_gram5_rightRows.map Grid.ofRows
private theorem box12138_7_gram5_right_eq : splitChild? row12138Orientation.signs box12138_7_gram5_run0 0 0 8 11 (-70163745424549) true = box12138_7_gram5_right := by decide +kernel

private def box12138_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198))).map Grid.toRows)
private def box12138_7_gram6_run0 : Option (Grid 12) := box12138_7_gram6_run0Rows.map Grid.ofRows
private theorem box12138_7_gram6_run0_eq : (box12138_7_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198)) = box12138_7_gram6_run0 := by decide +kernel

private theorem box12138_7_gram6_run : box12138_7_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198) = box12138_7_gram6_run0 :=
  box12138_7_gram6_run0_eq

def box12138_7_gram6 : Tree 12 := .close 8 0x91848174849187ba84b981b9b4a8b198
private theorem box12138_7_gram6_checked : box12138_7_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_7_gram6_run (by decide +kernel)

private def box12138_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram5_right.bind (run row12138Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12138_7_gram7_run0 : Option (Grid 12) := box12138_7_gram7_run0Rows.map Grid.ofRows
private theorem box12138_7_gram7_run0_eq : (box12138_7_gram5_right.bind (run row12138Orientation.signs 1 0x87ba)) = box12138_7_gram7_run0 := by decide +kernel

private theorem box12138_7_gram7_run : box12138_7_gram5_right.bind (run row12138Orientation.signs 1 0x87ba) = box12138_7_gram7_run0 :=
  box12138_7_gram7_run0_eq

private def box12138_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram7_run0 0 0 8 10 (-92663385251509) false).map Grid.toRows)
private def box12138_7_gram7_left : Option (Grid 12) := box12138_7_gram7_leftRows.map Grid.ofRows
private theorem box12138_7_gram7_left_eq : splitChild? row12138Orientation.signs box12138_7_gram7_run0 0 0 8 10 (-92663385251509) false = box12138_7_gram7_left := by decide +kernel

private def box12138_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram7_run0 0 0 8 10 (-92663385251509) true).map Grid.toRows)
private def box12138_7_gram7_right : Option (Grid 12) := box12138_7_gram7_rightRows.map Grid.ofRows
private theorem box12138_7_gram7_right_eq : splitChild? row12138Orientation.signs box12138_7_gram7_run0 0 0 8 10 (-92663385251509) true = box12138_7_gram7_right := by decide +kernel

private def box12138_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram7_left.bind (run row12138Orientation.signs 32 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b18460848173849140818640b4a864a8b19887a684a681946084849140818640649784a6819460849671864086ba86a761a7a19784a6864087ba86baa9b886a784a6))).map Grid.toRows)
private def box12138_7_gram8_run0 : Option (Grid 12) := box12138_7_gram8_run0Rows.map Grid.ofRows
private theorem box12138_7_gram8_run0_eq : (box12138_7_gram7_left.bind (run row12138Orientation.signs 32 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b18460848173849140818640b4a864a8b19887a684a681946084849140818640649784a6819460849671864086ba86a761a7a19784a6864087ba86baa9b886a784a6)) = box12138_7_gram8_run0 := by decide +kernel

private def box12138_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram8_run0.bind (run row12138Orientation.signs 32 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b184))).map Grid.toRows)
private def box12138_7_gram8_run32 : Option (Grid 12) := box12138_7_gram8_run32Rows.map Grid.ofRows
private theorem box12138_7_gram8_run32_eq : (box12138_7_gram8_run0.bind (run row12138Orientation.signs 32 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b184)) = box12138_7_gram8_run32 := by decide +kernel

private def box12138_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram8_run32.bind (run row12138Orientation.signs 2 0x631061b7))).map Grid.toRows)
private def box12138_7_gram8_run64 : Option (Grid 12) := box12138_7_gram8_run64Rows.map Grid.ofRows
private theorem box12138_7_gram8_run64_eq : (box12138_7_gram8_run32.bind (run row12138Orientation.signs 2 0x631061b7)) = box12138_7_gram8_run64 := by decide +kernel

private theorem box12138_7_gram8_run : box12138_7_gram7_left.bind (run row12138Orientation.signs 66 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b18460848173849140818640b4a864a8b19887a684a681946084849140818640649784a6819460849671864086ba86a761a7a19784a6864087ba86baa9b886a784a6) = box12138_7_gram8_run64 :=
  run_from_eq row12138Orientation.signs 32 34 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b18460848173849140818640b4a864a8b19887a684a681946084849140818640649784a6819460849671864086ba86a761a7a19784a6864087ba86baa9b886a784a6 box12138_7_gram8_run0_eq (run_from_eq row12138Orientation.signs 32 2 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b184 box12138_7_gram8_run32_eq (box12138_7_gram8_run64_eq))

def box12138_7_gram8 : Tree 12 := .close 66 0x631061b760b770b6b076b1847184b0847084608481748173408184716371b4a864a861b787a684a68194b184817384718640612064ba61b8b4a864a887a684a68194b18460848173849140818640b4a864a8b19887a684a681946084849140818640649784a6819460849671864086ba86a761a7a19784a6864087ba86baa9b886a784a6
private theorem box12138_7_gram8_checked : box12138_7_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box12138_7_gram8_run (by decide +kernel)

private def box12138_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram7_right.bind (run row12138Orientation.signs 15 0x819484a664979671b4a961a7a197a980a387a086608487ba86ba86a7a085))).map Grid.toRows)
private def box12138_7_gram9_run0 : Option (Grid 12) := box12138_7_gram9_run0Rows.map Grid.ofRows
private theorem box12138_7_gram9_run0_eq : (box12138_7_gram7_right.bind (run row12138Orientation.signs 15 0x819484a664979671b4a961a7a197a980a387a086608487ba86ba86a7a085)) = box12138_7_gram9_run0 := by decide +kernel

private theorem box12138_7_gram9_run : box12138_7_gram7_right.bind (run row12138Orientation.signs 15 0x819484a664979671b4a961a7a197a980a387a086608487ba86ba86a7a085) = box12138_7_gram9_run0 :=
  box12138_7_gram9_run0_eq

private def box12138_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram9_run0 0 0 8 11 (-47829857914824) false).map Grid.toRows)
private def box12138_7_gram9_left : Option (Grid 12) := box12138_7_gram9_leftRows.map Grid.ofRows
private theorem box12138_7_gram9_left_eq : splitChild? row12138Orientation.signs box12138_7_gram9_run0 0 0 8 11 (-47829857914824) false = box12138_7_gram9_left := by decide +kernel

private def box12138_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram9_run0 0 0 8 11 (-47829857914824) true).map Grid.toRows)
private def box12138_7_gram9_right : Option (Grid 12) := box12138_7_gram9_rightRows.map Grid.ofRows
private theorem box12138_7_gram9_right_eq : splitChild? row12138Orientation.signs box12138_7_gram9_run0 0 0 8 11 (-47829857914824) true = box12138_7_gram9_right := by decide +kernel

private def box12138_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram9_left.bind (run row12138Orientation.signs 17 0xb310b0a8b19880b681b38173b0318640b13087ba86b984b960b8b0a8b198b084b083))).map Grid.toRows)
private def box12138_7_gram10_run0 : Option (Grid 12) := box12138_7_gram10_run0Rows.map Grid.ofRows
private theorem box12138_7_gram10_run0_eq : (box12138_7_gram9_left.bind (run row12138Orientation.signs 17 0xb310b0a8b19880b681b38173b0318640b13087ba86b984b960b8b0a8b198b084b083)) = box12138_7_gram10_run0 := by decide +kernel

private theorem box12138_7_gram10_run : box12138_7_gram9_left.bind (run row12138Orientation.signs 17 0xb310b0a8b19880b681b38173b0318640b13087ba86b984b960b8b0a8b198b084b083) = box12138_7_gram10_run0 :=
  box12138_7_gram10_run0_eq

def box12138_7_gram10 : Tree 12 := .close 17 0xb310b0a8b19880b681b38173b0318640b13087ba86b984b960b8b0a8b198b084b083
private theorem box12138_7_gram10_checked : box12138_7_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12138_7_gram10_run (by decide +kernel)

private def box12138_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram9_right.bind (run row12138Orientation.signs 7 0x408680644031846086ba43baa3b8))).map Grid.toRows)
private def box12138_7_gram11_run0 : Option (Grid 12) := box12138_7_gram11_run0Rows.map Grid.ofRows
private theorem box12138_7_gram11_run0_eq : (box12138_7_gram9_right.bind (run row12138Orientation.signs 7 0x408680644031846086ba43baa3b8)) = box12138_7_gram11_run0 := by decide +kernel

private theorem box12138_7_gram11_run : box12138_7_gram9_right.bind (run row12138Orientation.signs 7 0x408680644031846086ba43baa3b8) = box12138_7_gram11_run0 :=
  box12138_7_gram11_run0_eq

def box12138_7_gram11 : Tree 12 := .close 7 0x408680644031846086ba43baa3b8
private theorem box12138_7_gram11_checked : box12138_7_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box12138_7_gram11_run (by decide +kernel)

def box12138_7_gram9 : Tree 12 := .split 15 0x819484a664979671b4a961a7a197a980a387a086608487ba86ba86a7a085 8 11 (-47829857914824) box12138_7_gram10 box12138_7_gram11
private theorem box12138_7_gram9_checked : box12138_7_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box12138_7_gram9_run box12138_7_gram9_left_eq box12138_7_gram9_right_eq box12138_7_gram10_checked box12138_7_gram11_checked

def box12138_7_gram7 : Tree 12 := .split 1 0x87ba 8 10 (-92663385251509) box12138_7_gram8 box12138_7_gram9
private theorem box12138_7_gram7_checked : box12138_7_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_7_gram7_run box12138_7_gram7_left_eq box12138_7_gram7_right_eq box12138_7_gram8_checked box12138_7_gram9_checked

def box12138_7_gram5 : Tree 12 := .split 3 0x819484a686ba 8 11 (-70163745424549) box12138_7_gram6 box12138_7_gram7
private theorem box12138_7_gram5_checked : box12138_7_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12138_7_gram5_run box12138_7_gram5_left_eq box12138_7_gram5_right_eq box12138_7_gram6_checked box12138_7_gram7_checked

private def box12138_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085))).map Grid.toRows)
private def box12138_7_gram12_run0 : Option (Grid 12) := box12138_7_gram12_run0Rows.map Grid.ofRows
private theorem box12138_7_gram12_run0_eq : (box12138_7_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085)) = box12138_7_gram12_run0 := by decide +kernel

private theorem box12138_7_gram12_run : box12138_7_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085) = box12138_7_gram12_run0 :=
  box12138_7_gram12_run0_eq

private def box12138_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram12_run0 0 0 8 11 (-70163745424549) false).map Grid.toRows)
private def box12138_7_gram12_left : Option (Grid 12) := box12138_7_gram12_leftRows.map Grid.ofRows
private theorem box12138_7_gram12_left_eq : splitChild? row12138Orientation.signs box12138_7_gram12_run0 0 0 8 11 (-70163745424549) false = box12138_7_gram12_left := by decide +kernel

private def box12138_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram12_run0 0 0 8 11 (-70163745424549) true).map Grid.toRows)
private def box12138_7_gram12_right : Option (Grid 12) := box12138_7_gram12_rightRows.map Grid.ofRows
private theorem box12138_7_gram12_right_eq : splitChild? row12138Orientation.signs box12138_7_gram12_run0 0 0 8 11 (-70163745424549) true = box12138_7_gram12_right := by decide +kernel

private def box12138_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram12_left.bind (run row12138Orientation.signs 11 0xb198819484b981b9b4a8b1988194849184b981b9b4a8))).map Grid.toRows)
private def box12138_7_gram13_run0 : Option (Grid 12) := box12138_7_gram13_run0Rows.map Grid.ofRows
private theorem box12138_7_gram13_run0_eq : (box12138_7_gram12_left.bind (run row12138Orientation.signs 11 0xb198819484b981b9b4a8b1988194849184b981b9b4a8)) = box12138_7_gram13_run0 := by decide +kernel

private theorem box12138_7_gram13_run : box12138_7_gram12_left.bind (run row12138Orientation.signs 11 0xb198819484b981b9b4a8b1988194849184b981b9b4a8) = box12138_7_gram13_run0 :=
  box12138_7_gram13_run0_eq

def box12138_7_gram13 : Tree 12 := .close 11 0xb198819484b981b9b4a8b1988194849184b981b9b4a8
private theorem box12138_7_gram13_checked : box12138_7_gram13.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box12138_7_gram13_run (by decide +kernel)

private def box12138_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram12_right.bind (run row12138Orientation.signs 24 0x63a8a37663a86497a376967163a861a7a197a376a98063a8a376907163a8a37670a463a8a08686ba86a7a38587ba53b8))).map Grid.toRows)
private def box12138_7_gram14_run0 : Option (Grid 12) := box12138_7_gram14_run0Rows.map Grid.ofRows
private theorem box12138_7_gram14_run0_eq : (box12138_7_gram12_right.bind (run row12138Orientation.signs 24 0x63a8a37663a86497a376967163a861a7a197a376a98063a8a376907163a8a37670a463a8a08686ba86a7a38587ba53b8)) = box12138_7_gram14_run0 := by decide +kernel

private theorem box12138_7_gram14_run : box12138_7_gram12_right.bind (run row12138Orientation.signs 24 0x63a8a37663a86497a376967163a861a7a197a376a98063a8a376907163a8a37670a463a8a08686ba86a7a38587ba53b8) = box12138_7_gram14_run0 :=
  box12138_7_gram14_run0_eq

private def box12138_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram14_run0 0 0 8 10 (-47885108687235) false).map Grid.toRows)
private def box12138_7_gram14_left : Option (Grid 12) := box12138_7_gram14_leftRows.map Grid.ofRows
private theorem box12138_7_gram14_left_eq : splitChild? row12138Orientation.signs box12138_7_gram14_run0 0 0 8 10 (-47885108687235) false = box12138_7_gram14_left := by decide +kernel

private def box12138_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_7_gram14_run0 0 0 8 10 (-47885108687235) true).map Grid.toRows)
private def box12138_7_gram14_right : Option (Grid 12) := box12138_7_gram14_rightRows.map Grid.ofRows
private theorem box12138_7_gram14_right_eq : splitChild? row12138Orientation.signs box12138_7_gram14_run0 0 0 8 10 (-47885108687235) true = box12138_7_gram14_right := by decide +kernel

private def box12138_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram14_left.bind (run row12138Orientation.signs 32 0x80646043403184b0648086406420431043ba63a8b0a860a8429772a642a6b086a2858265a0744031b48086ba43bab4a9a3b865a8b0a860a884a6a376a083a980))).map Grid.toRows)
private def box12138_7_gram15_run0 : Option (Grid 12) := box12138_7_gram15_run0Rows.map Grid.ofRows
private theorem box12138_7_gram15_run0_eq : (box12138_7_gram14_left.bind (run row12138Orientation.signs 32 0x80646043403184b0648086406420431043ba63a8b0a860a8429772a642a6b086a2858265a0744031b48086ba43bab4a9a3b865a8b0a860a884a6a376a083a980)) = box12138_7_gram15_run0 := by decide +kernel

private theorem box12138_7_gram15_run : box12138_7_gram14_left.bind (run row12138Orientation.signs 32 0x80646043403184b0648086406420431043ba63a8b0a860a8429772a642a6b086a2858265a0744031b48086ba43bab4a9a3b865a8b0a860a884a6a376a083a980) = box12138_7_gram15_run0 :=
  box12138_7_gram15_run0_eq

def box12138_7_gram15 : Tree 12 := .close 32 0x80646043403184b0648086406420431043ba63a8b0a860a8429772a642a6b086a2858265a0744031b48086ba43bab4a9a3b865a8b0a860a884a6a376a083a980
private theorem box12138_7_gram15_checked : box12138_7_gram15.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box12138_7_gram15_run (by decide +kernel)

private def box12138_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_7_gram14_right.bind (run row12138Orientation.signs 2 0xa6b886a5))).map Grid.toRows)
private def box12138_7_gram16_run0 : Option (Grid 12) := box12138_7_gram16_run0Rows.map Grid.ofRows
private theorem box12138_7_gram16_run0_eq : (box12138_7_gram14_right.bind (run row12138Orientation.signs 2 0xa6b886a5)) = box12138_7_gram16_run0 := by decide +kernel

private theorem box12138_7_gram16_run : box12138_7_gram14_right.bind (run row12138Orientation.signs 2 0xa6b886a5) = box12138_7_gram16_run0 :=
  box12138_7_gram16_run0_eq

def box12138_7_gram16 : Tree 12 := .close 2 0xa6b886a5
private theorem box12138_7_gram16_checked : box12138_7_gram16.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box12138_7_gram16_run (by decide +kernel)

def box12138_7_gram14 : Tree 12 := .split 24 0x63a8a37663a86497a376967163a861a7a197a376a98063a8a376907163a8a37670a463a8a08686ba86a7a38587ba53b8 8 10 (-47885108687235) box12138_7_gram15 box12138_7_gram16
private theorem box12138_7_gram14_checked : box12138_7_gram14.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box12138_7_gram14_run box12138_7_gram14_left_eq box12138_7_gram14_right_eq box12138_7_gram15_checked box12138_7_gram16_checked

def box12138_7_gram12 : Tree 12 := .split 2 0x86a5a085 8 11 (-70163745424549) box12138_7_gram13 box12138_7_gram14
private theorem box12138_7_gram12_checked : box12138_7_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12138_7_gram12_run box12138_7_gram12_left_eq box12138_7_gram12_right_eq box12138_7_gram13_checked box12138_7_gram14_checked

def box12138_7_gram4 : Tree 12 := .split 0 0x0 8 10 (-70274246969372) box12138_7_gram5 box12138_7_gram12
private theorem box12138_7_gram4_checked : box12138_7_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12138_7_gram4_run box12138_7_gram4_left_eq box12138_7_gram4_right_eq box12138_7_gram5_checked box12138_7_gram12_checked

def box12138_7_gram2 : Tree 12 := .split 4 0x4031431040314310 8 11 (-114831520443999) box12138_7_gram3 box12138_7_gram4
private theorem box12138_7_gram2_checked : box12138_7_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_7_gram2_run box12138_7_gram2_left_eq box12138_7_gram2_right_eq box12138_7_gram3_checked box12138_7_gram4_checked

def box12138_7_gram0 : Tree 12 := .split 28 0x927140314310649772b6b276967140316120431072b69031403121303210439193712130321064a761a786b592b5b194a9749174b083b173 8 10 (-115052523533645) box12138_7_gram1 box12138_7_gram2
private theorem box12138_7_gram0_checked : box12138_7_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_7_start = true :=
  Tree.checkToFrom_split_eq box12138_7_gram0_run box12138_7_gram0_left_eq box12138_7_gram0_right_eq box12138_7_gram1_checked box12138_7_gram2_checked

def box12138_7 : CoherenceTree 12 := .box box12138_7_gram0

theorem box12138_7_checked : box12138_7.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12138_7_gram0)
    box12138_7_start_eq box12138_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
